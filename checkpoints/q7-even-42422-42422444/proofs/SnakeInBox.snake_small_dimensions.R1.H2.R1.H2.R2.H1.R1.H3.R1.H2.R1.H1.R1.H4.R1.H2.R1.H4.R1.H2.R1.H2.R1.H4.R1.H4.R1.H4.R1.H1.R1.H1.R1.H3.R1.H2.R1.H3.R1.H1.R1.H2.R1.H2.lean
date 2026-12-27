import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s40199 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178833) (lf 828743704692031500) (lf 57349)) (node (lf 12416491657) (lf 117660629778496) (lf 12416491657) (lf 12416491657)) (node (lf 126458200121538) (lf 8412580091001303466042) (lf 126458200121538) (lf 126458200121538)) (node (lf 61029808136231) (lf 1103496267310956556) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 81000834017446539126980612) (lf 14227767307) (lf 8191210140623480274976) (lf 81000834017446539126980612)) (node (lf 3691421747) (lf 6863008545114027376684) (lf 3691421747) (lf 3691421747)) (node (lf 990906280989769924) (lf 8265105220901695832128) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 2056437) (lf 1130534358689366042) (lf 2056437) (lf 2056437))) (node (node (lf 100615582834835) (lf 7379508360984463310872) (lf 1071978764487688286) (lf 100615582834835)) (node (lf 16711622809) (lf 1035922479409578028) (lf 16711622809) (lf 16711622809)) (node (lf 103367511432038389123694614) (lf 9150548943038434689100) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1720444884563640414) (lf 1130514568553513002) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 10625756967207516176400) (lf 8412724187497681911832) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 9445602263833815416992) (lf 8486340043499488362550) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 52232909938767) (lf 9371972933313251541088) (lf 52232909938767) (lf 52232909938767)) (node (lf 3244315) (lf 1130534361910591562) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1597573) (lf 3211615) (lf 7010510422517748121612) (lf 1597573)) (node (lf 102815948431523) (lf 116561923440716) (lf 102815948431523) (lf 102815948431523)) (node (lf 4899512329) (lf 9371864826031473524794) (lf 4899512329) (lf 4899512329)) (node (lf 1108016365720617126) (lf 134702523645972) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 3288473613) (lf 1026920777309929483) (lf 828759099599880230) (lf 3288473613)) (node (lf 29140480991253) (lf 7527136367765052981292) (lf 29140480991253) (lf 29140480991253)) (node (lf 53331750412361) (lf 1116998268758081600) (lf 53331750412361) (lf 53331750412361)) (node (lf 2007269) (lf 1130514567882424352) (lf 2007269) (lf 2007269))) (node (node (lf 1677910025) (lf 8486322012608304431128) (lf 1677910025) (lf 1677910025)) (node (lf 9224227824150619963546) (lf 8043645206227906461748) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8120885321) (lf 8486466160781729382484) (lf 8120885321) (lf 8120885321)) (node (lf 17249018049) (lf 1130525564072607792) (lf 17249018049) (lf 17249018049))) (node (node (lf 15235080355) (lf 109962706092076) (lf 15235080355) (lf 15235080355)) (node (lf 8338874188302428700867) (lf 7896107283534492270646) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 17114587355) (lf 1130484879457419272) (lf 17114587355) (lf 17114587355)) (node (lf 3195179) (lf 7010429355525432049672) (lf 3195179) (lf 3195179)))) (node (node (node (lf 9463472261) (lf 3211631) (lf 855785094202769428) (lf 9463472261)) (node (lf 95119232770189) (lf 123159664394326) (lf 95119232770189) (lf 95119232770189)) (node (lf 1663051) (lf 981886980462428218) (lf 1663051) (lf 1663051)) (node (lf 876621) (lf 1103478675795738646) (lf 876621) (lf 876621))) (node (node (lf 14161191059) (lf 1026938369496236043) (lf 1071957877793341482) (lf 14161191059)) (node (lf 34638307581975) (lf 9150485875051465343020) (lf 34638307581975) (lf 34638307581975)) (node (lf 6107619411) (lf 9150539933640156676168) (lf 6107619411) (lf 6107619411)) (node (lf 16712130775) (lf 1130512369127571492) (lf 16712130775) (lf 16712130775))) (node (node (lf 720660063086346376) (lf 7822320290746845429784) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 69823216705591) (lf 8265096207105371308084) (lf 69823216705591) (lf 69823216705591)) (node (lf 12691900401952093700120) (lf 9371981933915436531796) (lf 12691900401952093700120) (lf 12691900401952093700120)) (node (lf 3383707) (lf 134706147819630) (lf 3383707) (lf 3383707))) (node (node (lf 12148121765) (lf 123157382692916) (lf 12148121765) (lf 12148121765)) (node (lf 125908377182403) (lf 954863183674900534) (lf 125908377182403) (lf 125908377182403)) (node (lf 1013431976714698912) (lf 1103486371437723656) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3408183) (lf 6494001586253917896712) (lf 3408183) (lf 3408183)))) (node (node (node (lf 79791760533807327459983364) (lf 3187075) (lf 855766399552307222) (lf 79791760533807327459983364)) (node (lf 7449468967) (lf 126459138850916) (lf 7449468967) (lf 7449468967)) (node (lf 1679437) (lf 8265042170506912530496) (lf 1679437) (lf 1679437)) (node (lf 17248936145) (lf 1130493676758532122) (lf 17248936145) (lf 17248936145))) (node (node (lf 117110136283269) (lf 10201415704) (lf 7453376422963449479230) (lf 117110136283269)) (node (lf 9076653869361651826838) (lf 9371900847131911159852) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 117112149942421) (lf 9371954905720602493000) (lf 117112149942421) (lf 117112149942421)) (node (lf 140754200461496) (lf 1103490771497566246) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 1319067) (lf 8265096191712208519192) (lf 1319067) (lf 1319067)) (node (lf 1144019871287689398) (lf 1008905279691817012) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 9224371956933029675162) (lf 9371972927815693402198) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3260687) (lf 1130517868833275972) (lf 3260687) (lf 3260687))) (node (node (lf 10847144912192639614982) (lf 136351656640566) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8412670172896167501956) (lf 9150593966940080570422) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 6778806309) (lf 1103463281961631756) (lf 6778806309) (lf 6778806309)) (node (lf 3506497) (lf 855758702970912776) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 548869) (lf 3342673) (lf 7453151215494289850380) (lf 548869)) (node (lf 96768164659336) (lf 126456722931776) (lf 96768164659336) (lf 96768164659336)) (node (lf 57729259987013) (lf 7527172404258653405242) (lf 57729259987013) (lf 57729259987013)) (node (lf 108203214782563297027211302) (lf 137998105378828) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 112161729912964) (lf 15033171979) (lf 8191237162221244547104) (lf 112161729912964)) (node (lf 3959840787) (lf 8043600165833586163756) (lf 3959840787) (lf 3959840787)) (node (lf 990906280989720716) (lf 8265123235300205346880) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 2056439) (lf 1130494776672829472) (lf 2056439) (lf 2056439))) (node (node (lf 118209782161559) (lf 8264952076524132401176) (lf 118209782161559) (lf 118209782161559)) (node (lf 32439015923739) (lf 8264961099116549947444) (lf 32439015923739) (lf 32439015923739)) (node (lf 999917328870719638) (lf 1008918473831350348) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 140204310388959) (lf 138000118644778) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 123708011454617) (lf 9371954879332323426328) (lf 123708011454617) (lf 123708011454617)) (node (lf 5033746499) (lf 7379562420672666271798) (lf 5033746499) (lf 5033746499)) (node (lf 12913153249393756520526) (lf 9372063005305799114848) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3211553) (lf 1130534362313244752) (lf 3211553) (lf 3211553)))) (node (node (node (lf 106663500726404) (lf 3490145) (lf 101164465848332) (lf 106663500726404)) (node (lf 102266125508770) (lf 13691076684) (lf 102266125508770) (lf 102266125508770)) (node (lf 57729796874249) (lf 8412670162993851039802) (lf 57729796874249) (lf 57729796874249)) (node (lf 66527500755017) (lf 1103489670777962516) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 5435957257) (lf 102261695397899) (lf 882806693175001126) (lf 5435957257)) (node (lf 99517816152213) (lf 8412580083304722071596) (lf 99517816152213) (lf 99517816152213)) (node (lf 12396644407632502292496) (lf 7896125307828606435400) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 8523817079) (lf 134700912672800) (lf 8523817079) (lf 8523817079))) (node (node (lf 2214797321) (lf 7084387477402337886232) (lf 2214797321) (lf 2214797321)) (node (lf 12685107381) (lf 7527172400960118521908) (lf 12685107381) (lf 12685107381)) (node (lf 8120967253) (lf 9150566961834990714964) (lf 8120967253) (lf 8120967253)) (node (lf 3162371) (lf 134702926594110) (lf 3162371) (lf 3162371))) (node (node (lf 1351717) (lf 119858310889516) (lf 1351717) (lf 1351717)) (node (lf 55531042054213) (lf 9150485880549023481910) (lf 55531042054213) (lf 55531042054213)) (node (lf 6510338129) (lf 1103469878763061256) (lf 6510338129) (lf 6510338129)) (node (lf 3326251) (lf 7010438362724686807048) (lf 3326251) (lf 3326251)))) (node (node (node (lf 10000375941) (lf 3482023) (lf 8191291198819703324692) (lf 10000375941)) (node (lf 792728653582860428) (lf 136353804124246) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 58829979639883) (lf 9371954898024021098554) (lf 58829979639883) (lf 58829979639883)) (node (lf 630829) (lf 1103486372377247766) (lf 630829) (lf 630829))) (node (node (lf 7748434236364146507923) (lf 139646433312779) (lf 891817192172601406) (lf 7748434236364146507923)) (node (lf 11437512784544503578646) (lf 8043699245025388494892) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14698586323) (lf 8412679177889687191624) (lf 14698586323) (lf 14698586323)) (node (lf 17114783927) (lf 1130525563267301412) (lf 17114783927) (lf 17114783927))) (node (node (lf 828750302635262088) (lf 900803495471939608) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 11732696719620923932718) (lf 9371900851529957670964) (lf 11732696719620923932718) (lf 11732696719620923932718)) (node (lf 52232909905947) (lf 8412697199984778100822) (lf 52232909905947) (lf 52232909905947)) (node (lf 3260681) (lf 1130512370872401982) (lf 3260681) (lf 3260681))) (node (node (lf 15369412773) (lf 139650057355316) (lf 15369412773) (lf 15369412773)) (node (lf 125908377215173) (lf 8265105215404137693238) (lf 125908377215173) (lf 125908377215173)) (node (lf 1153045214430625952) (lf 1103490769484300296) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3359035) (lf 7231916385199915925512) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10268778629) (lf 3383707) (lf 747682207518474266) (lf 10268778629)) (node (lf 35737416605713) (lf 15435907174) (lf 35737416605713) (lf 35737416605713)) (node (lf 5167996941) (lf 9371846814931498893376) (lf 5167996941) (lf 5167996941)) (node (lf 17181819088) (lf 1130500273828397082) (lf 17181819088) (lf 17181819088))) (node (node (lf 7822230218758660702340) (lf 6862963498122637312024) (lf 8191291221909447508030) (lf 7822230218758660702340)) (node (lf 101717107974297) (lf 963864885371519020) (lf 101717107974297) (lf 101717107974297)) (node (lf 1098995421161226388) (lf 9150620998433449492552) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2105595) (lf 1130525563401519142) (lf 2105595) (lf 2105595))) (node (node (lf 1269911) (lf 9150539907251877609496) (lf 1269911) (lf 1269911)) (node (lf 175926223028272) (lf 1026919678201331764) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101305051) (lf 8412724223781565628506) (lf 15101305051) (lf 15101305051)) (node (lf 3195157) (lf 1130534361507938372) (lf 3195157) (lf 3195157))) (node (node (lf 15503515811) (lf 112162668904506) (lf 15503515811) (lf 15503515811)) (node (lf 98531217785703672605851654) (lf 9371972910223507357750) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13134550210374361710628) (lf 1130491476795719692) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3195205) (lf 7674737322161552801800) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 286731) (lf 3178841) (lf 8781316788803793485836) (lf 286731)) (node (lf 1400875) (lf 116561655005256) (lf 1400875) (lf 1400875)) (node (lf 44535120453641) (lf 8265042167208377647162) (lf 44535120453641) (lf 44535120453641)) (node (lf 135805726941383) (lf 1103469879568367636) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 385041) (lf 16643981323) (lf 909815092638990368) (lf 385041)) (node (lf 12148170899) (lf 9371765739143089799212) (lf 12148170899) (lf 12148170899)) (node (lf 7449747535) (lf 8486511185782886891584) (lf 7449747535) (lf 7449747535)) (node (lf 2056419) (lf 134702523744288) (lf 2056419) (lf 2056419))) (node (node (lf 14429905047) (lf 6863008534118911098904) (lf 14429905047) (lf 14429905047)) (node (lf 1414162721943142426) (lf 7084387492795500675124) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 9076798001593970114710) (lf 9150611993433217990732) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445881521099733975230) (lf 1103486374122078256) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 2885984291) (lf 9371972893730832941080) (lf 2885984291) (lf 2885984291)) (node (lf 13624713411) (lf 8043645207327418089526) (lf 13624713411) (lf 13624713411)) (node (lf 123710025195735) (lf 1117018059967381604) (lf 123710025195735) (lf 123710025195735)) (node (lf 3227941) (lf 138004682096744) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2483101701) (lf 3457383) (lf 828744804740546580) (lf 2483101701)) (node (lf 26941055131661) (lf 119860995244116) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912455614601) (lf 8043744288718243676218) (lf 114912455614601) (lf 114912455614601)) (node (lf 1621361843598295112) (lf 137998642249748) (lf 1621361843598295112) (lf 1621361843598295112))) (node (node (lf 1204243) (lf 954873077803057159) (lf 999900283486847014) (lf 1204243)) (node (lf 103915996881045) (lf 7527172396562072010796) (lf 103915996881045) (lf 103915996881045)) (node (lf 14027432137) (lf 918844282260521032) (lf 14027432137) (lf 14027432137)) (node (lf 8523800679) (lf 1130496975964553252) (lf 8523800679) (lf 8523800679))) (node (node (lf 88520954929289) (lf 9371783742546483036184) (lf 88520954929289) (lf 88520954929289)) (node (lf 12685058221) (lf 8412616116499787612212) (lf 12685058221) (lf 12685058221)) (node (lf 8120868889) (lf 9150593983432754987092) (lf 8120868889) (lf 8120868889)) (node (lf 3227907) (lf 138001998348358) (lf 3227907) (lf 3227907))) (node (node (lf 55528894275589) (lf 11543593004) (lf 55528894275589) (lf 55528894275589)) (node (lf 97926681079912863791333380) (lf 8043699250522946633782) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1585320401457250336) (lf 1103473177297993736) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3260721) (lf 6493974564656153624584) (lf 3260721) (lf 3260721)))) (node (node (node (lf 13221666949) (lf 3539315) (lf 720658410730946582) (lf 13221666949)) (node (lf 3288719403) (lf 14630600794) (lf 3288719403) (lf 3288719403)) (node (lf 99740291233317385855918090) (lf 1035930175990972474) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 69826438324303) (lf 1130512368188047382) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 46732801122309) (lf 109961363914776) (lf 936857586492899398) (lf 46732801122309)) (node (lf 105015777091751) (lf 9150503889449974857772) (lf 105015777091751) (lf 105015777091751)) (node (lf 14430134467) (lf 9371909869724328706120) (lf 14430134467) (lf 14430134467)) (node (lf 9372063017957162926262) (lf 1103478676869480486) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1270064574753816586) (lf 7896125281440327368728) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 140200686117051) (lf 9371909858729212428340) (lf 140200686117051) (lf 140200686117051)) (node (lf 1558297154224209946) (lf 8412724221582542372950) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3195149) (lf 1130525565012131902) (lf 3195149) (lf 3195149))) (node (node (lf 125905692565637) (lf 112162400469046) (lf 125905692565637) (lf 125905692565637)) (node (lf 117111747289221) (lf 9371909859828724056118) (lf 117111747289221) (lf 117111747289221)) (node (lf 15504023779) (lf 1103496267042521096) (lf 15504023779) (lf 15504023779)) (node (lf 3522875) (lf 891813890416492552) (lf 3522875) (lf 3522875)))) (node (node (node (lf 109961364447364) (lf 3539327) (lf 891797395594592282) (lf 109961364447364)) (node (lf 11215908654132681342992) (lf 17046683754) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 114912724082829) (lf 7896161332227578953792) (lf 114912724082829) (lf 114912724082829)) (node (lf 17181573296) (lf 1130507970409906202) (lf 17181573296) (lf 17181573296))) (node (node (lf 47832447000599) (lf 7822194189957278826520) (lf 891820485338775620) (lf 47832447000599)) (node (lf 12416639129) (lf 9150566939844758159404) (lf 12416639129) (lf 12416639129)) (node (lf 5839151175) (lf 7896161338824648720460) (lf 5839151175) (lf 5839151175)) (node (lf 2105565) (lf 1130500274902138922) (lf 2105565) (lf 2105565))) (node (node (lf 1826967) (lf 8412679151501408124952) (lf 1826967) (lf 1826967)) (node (lf 106115557171377) (lf 7084387493895012302902) (lf 106115557171377) (lf 106115557171377)) (node (lf 15101305037) (lf 9371972930014716657754) (lf 15101305037) (lf 15101305037)) (node (lf 3162391) (lf 1130525565549002822) (lf 3162391) (lf 3162391))) (node (node (lf 11879637157) (lf 123157785346106) (lf 11879637157) (lf 11879637157)) (node (lf 118210990497987) (lf 1144014369366818870) (lf 118210990497987) (lf 118210990497987)) (node (lf 1099004218327990436) (lf 1130500272888872972) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3162439) (lf 999873891047030792) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 548899) (lf 3342681) (lf 6493974566855176880140) (lf 548899)) (node (lf 90067113590792198824411146) (lf 126457259802696) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5436416069) (lf 7822338323837052616762) (lf 5436416069) (lf 5436416069)) (node (lf 1108016365720846534) (lf 1103475377126588436) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 647215) (lf 1026915279751708683) (lf 765702103586127908) (lf 647215)) (node (lf 12550824099) (lf 8043618180232095678508) (lf 12550824099) (lf 12550824099)) (node (lf 6375989319) (lf 1026926275271098432) (lf 6375989319) (lf 6375989319)) (node (lf 1859763) (lf 1103489671583268896) (lf 1859763) (lf 1859763))) (node (node (lf 13745439023113) (lf 7822239225953552613400) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015911276715) (lf 837768493851426868) (lf 105015911276715) (lf 105015911276715)) (node (lf 5839167513) (lf 1144026463994724428) (lf 5839167513) (lf 5839167513)) (node (lf 17249067233) (lf 1130512369932877872) (lf 17249067233) (lf 17249067233))) (node (node (lf 12013838499) (lf 9372062965723380514840) (lf 12013838499) (lf 12013838499)) (node (lf 14161600707) (lf 864791191127326774) (lf 14161600707) (lf 14161600707)) (node (lf 15101321431) (lf 1144050653250650218) (lf 15101321431) (lf 15101321431)) (node (lf 3260711) (lf 7010393326728413020168) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4630618117) (lf 3309929) (lf 8191075026037589147668) (lf 4630618117)) (node (lf 97318390292645) (lf 14227947604) (lf 97318390292645) (lf 97318390292645)) (node (lf 936859236700815496) (lf 9371909862027747311674) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 61030076801067) (lf 1103472078725873686) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 5570224147) (lf 1026937269984591879) (lf 909818391173873702) (lf 5570224147)) (node (lf 9002857884217955877012) (lf 8265042159511796252716) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1728595) (lf 8043735289215570313288) (lf 1728595) (lf 1728595)) (node (lf 7986798647) (lf 1130507971080994852) (lf 7986798647) (lf 7986798647))) (node (node (lf 101715631349909) (lf 8412580072309605793816) (lf 101715631349909) (lf 101715631349909)) (node (lf 69823350956091) (lf 8265060178308352278580) (lf 69823350956091) (lf 69823350956091)) (node (lf 8120770585) (lf 9150611997831264501844) (lf 8120770585) (lf 8120770585)) (node (lf 3318163) (lf 134705074077790) (lf 3318163) (lf 3318163))) (node (node (lf 15369281699) (lf 109963242962996) (lf 15369281699) (lf 15369281699)) (node (lf 117111478853827) (lf 9371864823832450269238) (lf 117111478853827) (lf 117111478853827)) (node (lf 141302345490593) (lf 1103478674856214536) (lf 141302345490593) (lf 141302345490593)) (node (lf 3424565) (lf 7305631303900850290696) (lf 3424565) (lf 3424565)))) (node (node (node (lf 319495) (lf 3424633) (lf 855785094336987158) (lf 319495)) (node (lf 3154468903) (lf 126458870415456) (lf 3154468903) (lf 3154468903)) (node (lf 13691871426) (lf 9372062984415078187066) (lf 13691871426) (lf 13691871426)) (node (lf 13503516619794991923246) (lf 134700241584150) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 117110136283283) (lf 119856968712216) (lf 111063023288394) (lf 117110136283283)) (node (lf 7010591510958326464662) (lf 8412670155297269645356) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1744981) (lf 8412724213885960978504) (lf 1744981) (lf 1744981)) (node (lf 140754200477940) (lf 1103486373450989606) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 14698111123) (lf 918817893981454360) (lf 14698111123) (lf 14698111123)) (node (lf 12819325111) (lf 9150566944242804670516) (lf 12819325111) (lf 12819325111)) (node (lf 122610245066955) (lf 9371954913417183887446) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326221) (lf 1103490773510832196) (lf 3326221) (lf 3326221))) (node (node (lf 56628540137507) (lf 123157516910646) (lf 56628540137507) (lf 56628540137507)) (node (lf 7822338331541218279556) (lf 9371927874227233570870) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15504007331) (lf 134699302060040) (lf 15504007331) (lf 15504007331)) (node (lf 3350935) (lf 7231979435594699227144) (lf 3350935) (lf 3350935)))) (node (node (node (lf 614411) (lf 12214255623) (lf 891813892027105312) (lf 614411)) (node (lf 1450157) (lf 8043591158634331406380) (lf 1450157) (lf 1450157)) (node (lf 121510062301381) (lf 8486457142587358347328) (lf 121510062301381) (lf 121510062301381)) (node (lf 811059) (lf 1130514567479771162) (lf 811059) (lf 811059))) (node (node (lf 10256777044238889312274) (lf 8486276976612030644248) (lf 909835983359918150) (lf 10256777044238889312274)) (node (lf 12416622745) (lf 9371954890327439704108) (lf 12416622745) (lf 12416622745)) (node (lf 6376054807) (lf 9150539935839179931724) (lf 6376054807) (lf 6376054807)) (node (lf 1810621) (lf 1103489672254357546) (lf 1810621) (lf 1810621))) (node (node (lf 53330676293657) (lf 9371909843336049639448) (lf 53330676293657) (lf 53330676293657)) (node (lf 9445602264933595545776) (lf 7896044233139708969014) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 53332690034775) (lf 9372063002007264231514) (lf 53332690034775) (lf 53332690034775)) (node (lf 3293463) (lf 1130534361642156102) (lf 3293463) (lf 3293463))) (node (node (lf 11879637129) (lf 139650460008506) (lf 11879637129) (lf 11879637129)) (node (lf 117661167575234) (lf 7822284280641524072506) (lf 117661167575234) (lf 117661167575234)) (node (lf 61029942616135) (lf 1130511268005314572) (lf 61029942616135) (lf 61029942616135)) (node (lf 3293511) (lf 6051198665889813790732) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 90117) (lf 3211601) (lf 7010429357724455305228) (lf 90117)) (node (lf 12416589961) (lf 119859653066816) (lf 12416589961) (lf 12416589961)) (node (lf 1646665) (lf 864793390150582330) (lf 1646665) (lf 1646665)) (node (lf 108203214782563847118798918) (lf 1130517865075179532) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 112711552835717) (lf 14362001419) (lf 855771897110446112) (lf 112711552835717)) (node (lf 3959857203) (lf 7084369473998944649260) (lf 3959857203) (lf 3959857203)) (node (lf 936861435992506508) (lf 8412679173491640680512) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2007267) (lf 1103472079396962336) (lf 2007267) (lf 2007267))) (node (node (lf 118207768879251) (lf 7527082313574408159256) (lf 118207768879251) (lf 118207768879251)) (node (lf 9150449853405433594008) (lf 1116987273641803820) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 118211661586583) (lf 9371909871923351961676) (lf 118211661586583) (lf 118211661586583)) (node (lf 1720444884563640382) (lf 1130517867088445482) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 12953329817) (lf 8486511163792654336024) (lf 12953329817) (lf 12953329817)) (node (lf 1597507) (lf 837769593363054646) (lf 1597507) (lf 1597507)) (node (lf 69825364451415) (lf 9371981940512506298464) (lf 69825364451415) (lf 69825364451415)) (node (lf 3277083) (lf 1130525566220091472) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1335443) (lf 3277151) (lf 765688909446594572) (lf 1335443)) (node (lf 102266125508770) (lf 123158993305676) (lf 102266125508770) (lf 102266125508770)) (node (lf 57729259970569) (lf 7896161328929044070458) (lf 57729259970569) (lf 57729259970569)) (node (lf 9076870067985174806694) (lf 138001058529300) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 5435957261) (lf 864793387331960843) (lf 7231916401692590342182) (lf 5435957261)) (node (lf 169328347856932) (lf 7822284272944942678060) (lf 169328347856932) (lf 169328347856932)) (node (lf 12396644407632502292552) (lf 1144019866924957760) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 2007253) (lf 1130517866417356832) (lf 2007253) (lf 2007253))) (node (node (lf 18143619751945) (lf 819738702179123224) (lf 18143619751945) (lf 18143619751945)) (node (lf 9224218816401005428890) (lf 8265006135112823734324) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 5839069209) (lf 963886875604074580) (lf 5839069209) (lf 5839069209)) (node (lf 2105569) (lf 134701986414640) (lf 2105569) (lf 2105569))) (node (node (lf 12013887651) (lf 112161729380396) (lf 12013887651) (lf 12013887651)) (node (lf 1613893) (lf 8265042165009354391606) (lf 1613893) (lf 1613893)) (node (lf 17114587351) (lf 1103464381204840456) (lf 17114587351) (lf 17114587351)) (node (lf 3244331) (lf 5903633718300100444168) (lf 3244331) (lf 3244331)))) (node (node (node (lf 10000343173) (lf 3285391) (lf 101165002719252) (lf 10000343173)) (node (lf 103915460059277) (lf 125358687682646) (lf 103915460059277) (lf 103915460059277)) (node (lf 50033081294923) (lf 9371927876426256826426) (lf 50033081294923) (lf 50033081294923)) (node (lf 876589) (lf 1130500273559961622) (lf 876589) (lf 876589))) (node (node (lf 10403111059) (lf 1026940568519524363) (lf 7305766430581369323562) (lf 10403111059)) (node (lf 65424633159703) (lf 9371846803936382615596) (lf 65424633159703) (lf 65424633159703)) (node (lf 5839151171) (lf 9371900862525073948744) (lf 5839151171) (lf 5839151171)) (node (lf 16712130743) (lf 1103492970386636836) (lf 16712130743) (lf 16712130743))) (node (node (lf 828750302635278484) (lf 7896107267041817853976) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 69823216705583) (lf 8412670159695316156468) (lf 69823216705583) (lf 69823216705583)) (node (lf 12691900407449786056728) (lf 1117009263874359380) (lf 12691900407449786056728) (lf 12691900407449786056728)) (node (lf 3178761) (lf 138004682702958) (lf 3178761) (lf 3178761))) (node (node (lf 11611185285) (lf 125356405981236) (lf 11611185285) (lf 11611185285)) (node (lf 117111747322053) (lf 9150539923744552026166) (lf 117111747322053) (lf 117111747322053)) (node (lf 1153045214564941984) (lf 1130507969201946632) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3424567) (lf 828753600028393480) (lf 3424567) (lf 3424567)))) (node (node (node (lf 9740205138888510980100) (lf 3219847) (lf 891795196571336726) (lf 9740205138888510980100)) (node (lf 7449600047) (lf 15301689444) (lf 7449600047) (lf 7449600047)) (node (lf 44535388921925) (lf 8412616123096857378880) (lf 44535388921925) (lf 44535388921925)) (node (lf 17248936113) (lf 1130494776270176282) (lf 17248936113) (lf 17248936113))) (node (node (lf 810731505810817156) (lf 136349643374616) (lf 7674737351848366751806) (lf 810731505810817156)) (node (lf 9076653868811560468630) (lf 8043744281021662281772) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 121510330671253) (lf 1026930673317609544) (lf 121510330671253) (lf 121510330671253)) (node (lf 2089211) (lf 1130512369261789222) (lf 2089211) (lf 2089211))) (node (node (lf 1319063) (lf 8412670144302153367576) (lf 1319063) (lf 1319063)) (node (lf 1581121) (lf 9150593965840568942644) (lf 1581121) (lf 1581121)) (node (lf 9224371956933029609626) (lf 1117010363385987158) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3293455) (lf 1103503967650562116) (lf 3293455) (lf 3293455))) (node (node (lf 10847144912193109417990) (lf 139650191573046) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1630279) (lf 9371954895824997842998) (lf 1630279) (lf 1630279)) (node (lf 7047258181) (lf 1130484879725854732) (lf 7047258181) (lf 7047258181)) (node (lf 3522881) (lf 7305793433487435923464) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 155655) (lf 3391829) (lf 7674512144379207122956) (lf 155655)) (node (lf 101166211170440) (lf 12885770304) (lf 101166211170440) (lf 101166211170440)) (node (lf 40136939708425) (lf 7822320309438543102010) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407143526599) (lf 1130534357749841932) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 13691617421) (lf 15301640203) (lf 882793494874718240) (lf 13691617421)) (node (lf 12282405043) (lf 8412535047308448284716) (lf 12282405043) (lf 12282405043)) (node (lf 5436465227) (lf 981890278997311552) (lf 5436465227) (lf 5436465227)) (node (lf 2023651) (lf 1130496975696117792) (lf 2023651) (lf 2023651))) (node (node (lf 12282159251) (lf 8412526029114077249560) (lf 12282159251) (lf 12282159251)) (node (lf 1414164371814629418) (lf 819754095341912116) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1108007568553951382) (lf 9150593979034708475980) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 140204310388927) (lf 1130534359763107882) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 123158188531864) (lf 8486529178191163850776) (lf 123158188531864) (lf 123158188531864)) (node (lf 5570650179) (lf 7527136373262611120182) (lf 5570650179) (lf 5570650179)) (node (lf 12913288357932669026382) (lf 1035953265735155812) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 3244321) (lf 134705073422430) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1089541) (lf 3514795) (lf 1071957875780075532) (lf 1089541)) (node (lf 12483649698) (lf 136353133035596) (lf 12483649698) (lf 12483649698)) (node (lf 7047028745) (lf 954865382698156090) (lf 7047028745) (lf 7047028745)) (node (lf 66527500738633) (lf 1103490770289606676) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 3288604689) (lf 105560230330375) (lf 891813892429758502) (lf 3288604689)) (node (lf 103916265447589) (lf 8486367059599694495788) (lf 103916265447589) (lf 103916265447589)) (node (lf 12396644407632502259728) (lf 8043699260418551283784) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8121147495) (lf 137999447556128) (lf 8121147495) (lf 8121147495))) (node (node (lf 88520954929301) (lf 8412553050711841521688) (lf 88520954929301) (lf 88520954929301)) (node (lf 12685107373) (lf 7822320306140008218676) (lf 12685107373) (lf 12685107373)) (node (lf 6510256153) (lf 8412724220483030745172) (lf 6510256153) (lf 6510256153)) (node (lf 3187075) (lf 138001461477438) (lf 3187075) (lf 3187075))) (node (node (lf 55528894275619) (lf 123156845821996) (lf 55528894275619) (lf 55528894275619)) (node (lf 55531042086981) (lf 9371846809433940754486) (lf 55531042086981) (lf 55531042086981)) (node (lf 6510338081) (lf 1130491476527284232) (lf 6510338081) (lf 6510338081)) (node (lf 3178801) (lf 675614717875765256) (lf 3178801) (lf 3178801)))) (node (node (node (lf 11074117765) (lf 3359091) (lf 6493974572352735019030) (lf 11074117765)) (node (lf 846773498580123788) (lf 139652339056726) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 58829979607107) (lf 1026922976736215098) (lf 58829979607107) (lf 58829979607107)) (node (lf 1957999) (lf 1130507970141470742) (lf 1957999) (lf 1957999))) (node (node (lf 1220629) (lf 94568200896536) (lf 909831590682116158) (lf 1220629)) (node (lf 11437512780695877238806) (lf 8265060173910305767468) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14295916739) (lf 8486466154184659615816) (lf 14295916739) (lf 14295916739)) (node (lf 16577781975) (lf 134701181108260) (lf 16577781975) (lf 16577781975))) (node (node (lf 1269787) (lf 9150485864056349065240) (lf 1269787) (lf 1269787)) (node (lf 11732696719620923899950) (lf 8043744285419708792884) (lf 11732696719620923899950) (lf 11732696719620923899950)) (node (lf 52232909840411) (lf 981902373625217110) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293449) (lf 1130514569895690302) (lf 3293449) (lf 3293449))) (node (node (lf 15369281669) (lf 102266795671606) (lf 15369281669) (lf 15369281669)) (node (lf 117111478853765) (lf 8412679167994082541622) (lf 117111478853765) (lf 117111478853765)) (node (lf 1859683) (lf 1130512367248523272) (lf 1859683) (lf 1859683)) (node (lf 3391803) (lf 7453277314084833198088) (lf 3391803) (lf 3391803)))) (node (node (node (lf 110511187370117) (lf 3408255) (lf 855785094605422618) (lf 110511187370117)) (node (lf 11215908654132681342992) (lf 136354877866086) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 44535388872717) (lf 7822338327135587500096) (lf 44535388872717) (lf 44535388872717)) (node (lf 17181819056) (lf 134702523695130) (lf 17181819056) (lf 17181819056))) (node (node (lf 954862087049461892) (lf 7084324427007554584600) (lf 999903577860980798) (lf 954862087049461892)) (node (lf 12953526455) (lf 9150548925446248644652) (lf 12953526455) (lf 12953526455)) (node (lf 9003002017000365523092) (lf 9371981927318366765128) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2056413) (lf 137999850209318) (lf 2056413) (lf 2056413))) (node (node (lf 1564827) (lf 9371900836136794882072) (lf 1564827) (lf 1564827)) (node (lf 175926223028256) (lf 9371972909123995729972) (lf 175926223028256) (lf 175926223028256)) (node (lf 14832853205) (lf 9150593986731289870426) (lf 14832853205) (lf 14832853205)) (node (lf 3227925) (lf 1130514570432561222) (lf 3227925) (lf 3227925))) (node (node (lf 15503646887) (lf 116560715481146) (lf 15503646887) (lf 15503646887)) (node (lf 98531217821732469624815622) (lf 1035927976967716918) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 125909316706469) (lf 1130493675819008012) (lf 125909316706469) (lf 125909316706469)) (node (lf 3227973) (lf 891787499989942280) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 548875) (lf 3211609) (lf 5903633720499123699724) (lf 548875)) (node (lf 32438747504683) (lf 117661166649416) (lf 32438747504683) (lf 32438747504683)) (node (lf 7047028807) (lf 8412616119798322495546) (lf 7047028807) (lf 7047028807)) (node (lf 135805726941351) (lf 1130491477332590612) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 647185) (lf 17046683659) (lf 936836690403262496) (lf 647185)) (node (lf 12550856883) (lf 7084387488397454164012) (lf 12550856883) (lf 12550856883)) (node (lf 5302214727) (lf 1008911876761583680) (lf 5302214727) (lf 5302214727)) (node (lf 2056403) (lf 138001058627616) (lf 2056403) (lf 2056403))) (node (node (lf 963870386017198226) (lf 7084369463003828371480) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 105016045559979) (lf 7379535397975390371892) (lf 105016045559979) (lf 105016045559979)) (node (lf 6510272597) (lf 1035940071595622476) (lf 6510272597) (lf 6510272597)) (node (lf 9445881521099197104318) (lf 1130507971886301232) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 2886000675) (lf 9371981900930087698456) (lf 2886000675) (lf 2886000675)) (node (lf 14161584323) (lf 8265006136212335362102) (lf 14161584323) (lf 14161584323)) (node (lf 140202833862875) (lf 1144039658134257764) (lf 140202833862875) (lf 140202833862875)) (node (lf 3162407) (lf 5460866824533992112136) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630585349) (lf 3539303) (lf 7010438369321756573716) (lf 4630585349)) (node (lf 24741897609229) (lf 123159530176596) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912455598217) (lf 8265105217603160948794) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449960523) (lf 1130488178931875862) (lf 7449960523) (lf 7449960523))) (node (node (lf 1543675923) (lf 1008916274136809479) (lf 101166210678822) (lf 1543675923)) (node (lf 9002857885867424759972) (lf 7822320301741961707564) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15101206733) (lf 9150503904843137646664) (lf 15101206733) (lf 15101206733)) (node (lf 8523800663) (lf 1130500274499485732) (lf 8523800663) (lf 8523800663))) (node (node (lf 101715631349911) (lf 7379562404179991855128) (lf 101715631349911) (lf 101715631349911)) (node (lf 864795044787683500) (lf 9150485879449511854132) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 8120967241) (lf 9371954912317672259668) (lf 8120967241) (lf 8120967241)) (node (lf 3252619) (lf 138002266783818) (lf 3252619) (lf 3252619))) (node (node (lf 10773348923200854310916) (lf 136350985551916) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 97926681115941660810297348) (lf 8265060179407863906358) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 123710025212113) (lf 1130494775062216712) (lf 123710025212113) (lf 123710025212113)) (node (lf 3309873) (lf 828750301493461000) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13221798021) (lf 3252619) (lf 828753600967917590) (lf 13221798021)) (node (lf 3288719399) (lf 136354072559706) (lf 3288719399) (lf 3288719399)) (node (lf 99740291233317385788735498) (lf 9371981919621785370682) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 69826438324271) (lf 1130514567211335702) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10182981044251920580612) (lf 112160387203096) (lf 108864000032838) (lf 10182981044251920580612)) (node (lf 105015777091735) (lf 9371864818334892130348) (lf 105015777091735) (lf 105015777091735)) (node (lf 14430134419) (lf 8265123239698251857992) (lf 14430134419) (lf 14430134419)) (node (lf 2039929) (lf 1130500274633703462) (lf 2039929) (lf 2039929))) (node (node (lf 1270064576834265098) (lf 8265060162915189489688) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 12953575607) (lf 8265123228703135580212) (lf 12953575607) (lf 12953575607)) (node (lf 1558295504352788506) (lf 8486511197877514797142) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3244301) (lf 134702925938750) (lf 3244301) (lf 3244301))) (node (node (lf 125906229436549) (lf 116560447045686) (lf 125906229436549) (lf 125906229436549)) (node (lf 125907840311429) (lf 8265123229802647207990) (lf 125907840311429) (lf 125907840311429)) (node (lf 15369789635) (lf 1130517864806744072) (lf 15369789635) (lf 15369789635)) (node (lf 3162431) (lf 936849886690279432) (lf 3162431) (lf 3162431)))) (node (node (node (lf 106507) (lf 10200743947) (lf 828753601639006240) (lf 106507)) (node (lf 1369129474381430800) (lf 139654620758136) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 121509793849541) (lf 8043735284817523802176) (lf 121509793849541) (lf 121509793849541)) (node (lf 974947) (lf 1103489671180615706) (lf 974947) (lf 974947))) (node (node (lf 47832446984211) (lf 7895981166252251250712) (lf 8191291225207982391364) (lf 47832446984211)) (node (lf 16711622839) (lf 8412724198492798189612) (lf 16711622839) (lf 16711622839)) (node (lf 5839151127) (lf 8265096220299510841420) (lf 5839151127) (lf 5839151127)) (node (lf 2105533) (lf 138001058709546) (lf 2105533) (lf 2105533))) (node (node (lf 1827007) (lf 8486466127796380549144) (lf 1827007) (lf 1827007)) (node (lf 106115288670369) (lf 7379535399074901999670) (lf 106115288670369) (lf 106115288670369)) (node (lf 14832804045) (lf 9371981937213971415130) (lf 14832804045) (lf 14832804045)) (node (lf 3211543) (lf 134703462809670) (lf 3211543) (lf 3211543))) (node (node (lf 12416508069) (lf 125356808634426) (lf 12416508069) (lf 12416508069)) (node (lf 127007083520195) (lf 9372062982216054931510) (lf 127007083520195) (lf 127007083520195)) (node (lf 134155788124324) (lf 134702523580428) (lf 134155788124324) (lf 134155788124324)) (node (lf 3211591) (lf 5534689831825006821388) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359067) (lf 738667311682322444) (lf 77978150488493595035746308)) (node (lf 90068884478223274941366282) (lf 13422641224) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57729796874309) (lf 8043699252721969889338) (lf 57729796874309) (lf 57729796874309)) (node (lf 1108016365720846502) (lf 1130496974890811412) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 9961593105863934033926) (lf 837768490630152203) (lf 792723701350400036) (lf 9961593105863934033926)) (node (lf 12550824083) (lf 837764095804915756) (lf 12550824083) (lf 12550824083)) (node (lf 7449731143) (lf 9150611986836148224064) (lf 7449731143) (lf 7449731143)) (node (lf 1728691) (lf 1130511269347491872) (lf 1728691) (lf 1728691))) (node (node (lf 1677910037) (lf 7896026202248525037592) (lf 1677910037) (lf 1677910037)) (node (lf 105015911211163) (lf 9150422829054728552500) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510272585) (lf 8043744303011894837332) (lf 6510272585) (lf 6510272585)) (node (lf 17249067201) (lf 1130514568956166192) (lf 17249067201) (lf 17249067201))) (node (node (lf 15235063971) (lf 98967589650476) (lf 15235063971) (lf 15235063971)) (node (lf 15235342531) (lf 9150449851752004452406) (lf 15235342531) (lf 15235342531)) (node (lf 17114603743) (lf 1103458883646619656) (lf 17114603743) (lf 17114603743)) (node (lf 3309863) (lf 5534689829625983565832) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2483200005) (lf 3342697) (lf 720657311219318804) (lf 2483200005)) (node (lf 103915728511147) (lf 136353669906516) (lf 103915728511147) (lf 103915728511147)) (node (lf 110514207752328) (lf 8265123232001670463546) (lf 110514207752328) (lf 110514207752328)) (node (lf 61030076604459) (lf 1130493676490096662) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 10134659219) (lf 1026937269984591883) (lf 999890383721447462) (lf 10134659219)) (node (lf 9002857885867424645268) (lf 8412616112101741101100) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5839167571) (lf 8265096218100487585864) (lf 5839167571) (lf 5839167571)) (node (lf 7986667575) (lf 1103489671851704356) (lf 7986667575) (lf 7986667575))) (node (node (lf 101715094446217) (lf 864774698452910104) (lf 101715094446217) (lf 101715094446217)) (node (lf 35738356211759) (lf 8412634130898297126964) (lf 35738356211759) (lf 35738356211759)) (node (lf 12691900407449786155080) (lf 9371972926716181774420) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 3350935) (lf 138003608961118) (lf 3350935) (lf 3350935))) (node (node (lf 99517413499043) (lf 112162266251316) (lf 99517413499043) (lf 99517413499043)) (node (lf 125907571876035) (lf 7896161326730020814902) (lf 125907571876035) (lf 125907571876035)) (node (lf 123709890896033) (lf 1130500272620437512) (lf 123709890896033) (lf 123709890896033)) (node (lf 3506485) (lf 7453205256490795139080) (lf 3506485) (lf 3506485)))) (node (node (node (lf 581639) (lf 3449251) (lf 101165136936982) (lf 581639)) (node (lf 4228243499) (lf 15033253984) (lf 4228243499) (lf 4228243499)) (node (lf 14631403723) (lf 7527172407557188288576) (lf 14631403723) (lf 14631403723)) (node (lf 13503584176538181550126) (lf 137998776467478) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 99516071190661) (lf 123155503644696) (lf 130854232637544) (lf 99516071190661)) (node (lf 9076653869361651925158) (lf 8486457131592242069548) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5704933397) (lf 8486511190180933402696) (lf 5704933397) (lf 5704933397)) (node (lf 1153058410315284664) (lf 1130507971215212582) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14698373275) (lf 9150503878454858579992) (lf 14698373275) (lf 14698373275)) (node (lf 140200551866551) (lf 9371927873127721943092) (lf 140200551866551) (lf 140200551866551)) (node (lf 122610245001371) (lf 8486529212276024311894) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162383) (lf 1130512371275055172) (lf 3162383) (lf 3162383))) (node (node (lf 56628540203047) (lf 125356540198966) (lf 56628540203047) (lf 56628540203047)) (node (lf 8412634141899923931268) (lf 8412724203990356328502) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1035953273856082082) (lf 137997836943368) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3375425) (lf 7305766411889671651336) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1155085) (lf 12214255627) (lf 101165808025632) (lf 1155085)) (node (lf 12953460909) (lf 8264952087519248678956) (lf 12953460909) (lf 12953460909)) (node (lf 114912724033677) (lf 954868681233039424) (lf 114912724033677) (lf 114912724033677)) (node (lf 679987) (lf 1130517866014703642) (lf 679987) (lf 679987))) (node (node (lf 10256777044238889312262) (lf 774702705905336344) (lf 936857581124190278) (lf 10256777044238889312262)) (node (lf 16711622837) (lf 8486529189186280128556) (lf 16711622837) (lf 16711622837)) (node (lf 5839052823) (lf 8265105227498765598796) (lf 5839052823) (lf 5839052823)) (node (lf 1153058959936684220) (lf 1130511270018580522) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 53330676293649) (lf 8265123213309972791320) (lf 53330676293649) (lf 53330676293649)) (node (lf 9445602264933595545760) (lf 8043618185729653817398) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 69825498701915) (lf 8486529217773582450784) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326231) (lf 1130517869235929162) (lf 3326231) (lf 3326231))) (node (node (lf 12416508041) (lf 109964048269376) (lf 12416508041) (lf 12416508041)) (node (lf 126457260597442) (lf 7896071256936496496698) (lf 126457260597442) (lf 126457260597442)) (node (lf 61029942616103) (lf 1103490769752735756) (lf 61029942616103) (lf 61029942616103)) (node (lf 3342663) (lf 6124985642184786214924) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 155653) (lf 3244369) (lf 7231790286609372577804) (lf 155653)) (node (lf 828759099600830600) (lf 123158187999296) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 44535120453701) (lf 9150449853951027707962) (lf 44535120453701) (lf 44535120453701)) (node (lf 108203214782563847118798886) (lf 1130525561656688652) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 11543879812) (lf 14630469639) (lf 7305793446681575456800) (lf 11543879812)) (node (lf 3557187603) (lf 7379517379178834346028) (lf 3557187603) (lf 3557187603)) (node (lf 990906280989769868) (lf 963875880487796800) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 2007251) (lf 1130493677161185312) (lf 2007251) (lf 2007251))) (node (node (lf 12282175639) (lf 7822230218754297856024) (lf 12282175639) (lf 12282175639)) (node (lf 1531963) (lf 1144008871808679980) (lf 1531963) (lf 1531963)) (node (lf 122609976533143) (lf 9371927886321861476428) (lf 122609976533143) (lf 122609976533143)) (node (lf 1720444884563509310) (lf 1130525563669954602) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 15100813465) (lf 1008889886529028120) (lf 15100813465) (lf 15100813465)) (node (lf 4765294659) (lf 9150422830154240180278) (lf 4765294659) (lf 4765294659)) (node (lf 69825364451407) (lf 1117015860944126048) (lf 69825364451407) (lf 69825364451407)) (node (lf 3293467) (lf 134704133898320) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1597587) (lf 3318163) (lf 7010555458514021908492) (lf 1597587)) (node (lf 11544125602) (lf 125358016593996) (lf 11544125602) (lf 11544125602)) (node (lf 7047094345) (lf 8043735281518988918842) (lf 7047094345) (lf 7047094345)) (node (lf 66527500755045) (lf 1103486372243030036) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 2214731785) (lf 1026922976333217803) (lf 7453277330577507614758) (lf 2214731785)) (node (lf 169328347856916) (lf 7896071249239915102252) (lf 169328347856916) (lf 169328347856916)) (node (lf 101553310987325458780586000) (lf 9372062987713613070400) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2007221) (lf 1103503965234642976) (lf 2007221) (lf 2007221))) (node (node (lf 2214797333) (lf 9150404799263056248856) (lf 2214797333) (lf 2214797333)) (node (lf 9224227823600260169882) (lf 8486367063997741006900) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8120885273) (lf 9150548947436481200212) (lf 8120885273) (lf 8120885273)) (node (lf 2105537) (lf 138000521297968) (lf 2105537) (lf 2105537))) (node (node (lf 15235113123) (lf 116559775957036) (lf 15235113123) (lf 15235113123)) (node (lf 46734412161093) (lf 8412616117599299239990) (lf 46734412161093) (lf 46734412161093)) (node (lf 1144037465621479638) (lf 1130485978969063432) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3260715) (lf 6493929528659879837704) (lf 3260715) (lf 3260715)))) (node (node (node (lf 11074084997) (lf 3309935) (lf 7305766418486741418004) (lf 11074084997)) (node (lf 97318390243469) (lf 126458199326806) (lf 97318390243469) (lf 97318390243469)) (node (lf 50032947060803) (lf 8412724206189379584058) (lf 50032947060803) (lf 50032947060803)) (node (lf 827469) (lf 134702523662358) (lf 827469) (lf 827469))) (node (node (lf 12013723795) (lf 1026943867054456843) (lf 909820590197129258) (lf 12013723795)) (node (lf 11437260579116744491030) (lf 7822338316140471222316) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 6107586627) (lf 8043744296414825070664) (lf 6107586627) (lf 6107586627)) (node (lf 17114783975) (lf 1130514568150859812) (lf 17114783975) (lf 17114783975))) (node (node (lf 828746454143238280) (lf 8265042148516679974936) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 69823216672815) (lf 954862084163272756) (lf 69823216672815) (lf 69823216672815)) (node (lf 12691900407449651839000) (lf 1144030862041235540) (lf 12691900407449651839000) (lf 12691900407449651839000)) (node (lf 3211529) (lf 1103489673596534846) (lf 3211529) (lf 3211529))) (node (node (lf 15369347237) (lf 12080463924) (lf 15369347237) (lf 15369347237)) (node (lf 125907840344261) (lf 9371900852629469298742) (lf 125907840344261) (lf 125907840344261)) (node (lf 9445746397716005126304) (lf 1103489669972656136) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3473719) (lf 7010510420318724866056) (lf 3473719) (lf 3473719)))) (node (node (node (lf 9740205143286557491204) (lf 3416479) (lf 720660609754202138) (lf 9740205143286557491204)) (node (lf 1450033) (lf 136354743648356) (lf 1450033) (lf 1450033)) (node (lf 44535388921869) (lf 900825485704495168) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040730801) (lf 1130496975293464602) (lf 16040730801) (lf 16040730801))) (node (node (lf 954846693886673028) (lf 139648178307096) (lf 8191246185913173721150) (lf 954846693886673028)) (node (lf 106115288719541) (lf 8265105209906579554348) (lf 106115288719541) (lf 106115288719541)) (node (lf 1098999269653364932) (lf 9150611991234194735176) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2056411) (lf 1130514568285077542) (lf 2056411) (lf 2056411))) (node (node (lf 1564833) (lf 8486457120597125791768) (lf 1564833) (lf 1564833)) (node (lf 35738356162593) (lf 9371954894725486215220) (lf 35738356162593) (lf 35738356162593)) (node (lf 9224362949183415074970) (lf 1144031961552863318) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3326223) (lf 1130525565414785092) (lf 3326223) (lf 3326223))) (node (node (lf 88859811120685952352403462) (lf 105565599039546) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 56630687899719) (lf 1026920777712959542) (lf 56630687899719) (lf 56630687899719)) (node (lf 7047258149) (lf 1130485979237498892) (lf 7047258149) (lf 7047258149)) (node (lf 3547567) (lf 7674728314962298044424) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 286727) (lf 3490133) (lf 8191020978444014092300) (lf 286727)) (node (lf 101166882275464) (lf 136352327729216) (lf 101166882275464) (lf 101166882275464)) (node (lf 5436416071) (lf 7896107285733515526202) (lf 5436416071) (lf 5436416071)) (node (lf 131407143526567) (lf 1103464382010146836) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 112161729912964) (lf 15435874315) (lf 7674737335355692335136) (lf 112161729912964)) (node (lf 12550840499) (lf 819749697295401004) (lf 12550840499) (lf 12550840499)) (node (lf 5436465223) (lf 9371927879724791709760) (lf 5436465223) (lf 5436465223)) (node (lf 2023635) (lf 1103478676466827296) (lf 2023635) (lf 2023635))) (node (node (lf 14429642899) (lf 810731502924365848) (lf 14429642899) (lf 14429642899)) (node (lf 1414164371814629402) (lf 9150404814656219037748) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1108003719927611542) (lf 9371954907919625748556) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 9445881521099734106334) (lf 134702523875376) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1335331) (lf 1026904285038542872) (lf 1335331) (lf 1335331)) (node (lf 6644392003) (lf 7822284278442500816950) (lf 6644392003) (lf 6644392003)) (node (lf 12913288357932668993614) (lf 9150621013826612281444) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 3277089) (lf 138003608305758) (lf 3277089) (lf 3277089)))) (node (node (node (lf 872488965) (lf 3391845) (lf 909804097522712588) (lf 872488965)) (node (lf 1417261) (lf 139651667968076) (lf 1417261) (lf 1417261)) (node (lf 114912455614661) (lf 9150539925943575281722) (lf 114912455614661) (lf 114912455614661)) (node (lf 1621353597059760200) (lf 1130517865612050452) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 5436088337) (lf 105560230330379) (lf 909828290939273254) (lf 5436088337)) (node (lf 103916265447573) (lf 864785693569187884) (lf 103916265447573) (lf 103916265447573)) (node (lf 12396644407632368042000) (lf 8265060189303468556360) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 8121147479) (lf 1130534359092019232) (lf 8121147479) (lf 8121147479))) (node (node (lf 84122774184073) (lf 837753100688637976) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953559221) (lf 7896107282434980642868) (lf 12953559221) (lf 12953559221)) (node (lf 8120868937) (lf 8486511196778003169364) (lf 8120868937) (lf 8120868937)) (node (lf 3195139) (lf 134703329247300) (lf 3195139) (lf 3195139))) (node (node (lf 29140078338053) (lf 125355869110316) (lf 29140078338053) (lf 29140078338053)) (node (lf 97926681115943860034904130) (lf 7822338321638029361206) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 53332689952801) (lf 1103472077786349576) (lf 53332689952801) (lf 53332689952801)) (node (lf 3211569) (lf 693629116385280008) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13221601413) (lf 3391859) (lf 828750302432985110) (lf 13221601413)) (node (lf 846771849111306380) (lf 123159932829786) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 99739700883462732043010058) (lf 9150611983537613340730) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 69826438324327) (lf 1103489670912180246) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 46732801122323) (lf 98966247473176) (lf 104465953521726) (lf 46732801122323)) (node (lf 11437512784544503480342) (lf 8412634126500250615852) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 14295916691) (lf 963880278534307912) (lf 14295916691) (lf 14295916691)) (node (lf 16577781943) (lf 1130534359360454692) (lf 16577781943) (lf 16577781943))) (node (node (lf 50031738707987) (lf 9371846792941266337816) (lf 50031738707987) (lf 50031738707987)) (node (lf 106115691405495) (lf 8265105214304626065460) (lf 106115691405495) (lf 106115691405495)) (node (lf 1558297154224275530) (lf 9150566962934502342742) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3326217) (lf 1130517868430622782) (lf 3326217) (lf 3326217))) (node (node (lf 99517413499013) (lf 105565330604086) (lf 99517413499013) (lf 99517413499013)) (node (lf 125907571875973) (lf 963870382929657910) (lf 125907571875973) (lf 125907571875973)) (node (lf 6913040483) (lf 1103492968507588616) (lf 6913040483) (lf 6913040483)) (node (lf 3440955) (lf 855785093397463048) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13490004101) (lf 3441023) (lf 101165405372442) (lf 13490004101)) (node (lf 1369129474381430828) (lf 139653412798566) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 114912724082885) (lf 918839884214009920) (lf 114912724082885) (lf 114912724082885)) (node (lf 15973613744) (lf 138001058578458) (lf 15973613744) (lf 15973613744))) (node (node (lf 954862087250813060) (lf 7379472332187444281368) (lf 8781650082664010203198) (lf 954862087250813060)) (node (lf 106115288719513) (lf 9371909854331165917228) (lf 106115288719513) (lf 106115288719513)) (node (lf 1098999269653250196) (lf 1117002666804592712) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2056381) (lf 1103512761730449446) (lf 2056381) (lf 2056381))) (node (node (lf 1826971) (lf 8043744270026546003992) (lf 1826971) (lf 1826971)) (node (lf 106115691389105) (lf 9371981916323250487348) (lf 106115691389105) (lf 106115691389105)) (node (lf 14832853197) (lf 9371954915616207143002) (lf 14832853197) (lf 14832853197)) (node (lf 3277077) (lf 1103496271203270726) (lf 3277077) (lf 3277077))) (node (node (lf 127005875298467) (lf 117660227125306) (lf 127005875298467) (lf 127005875298467)) (node (lf 98531217821735768226848774) (lf 9371981917422762115126) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 134155788370116) (lf 1130494775330652172) (lf 134155788370116) (lf 134155788370116)) (node (lf 3260741) (lf 909801898499457032) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 286739) (lf 3227993) (lf 6493929530858903093260) (lf 286739)) (node (lf 58827026571307) (lf 123158724870216) (lf 58827026571307) (lf 58827026571307)) (node (lf 4899528713) (lf 900822187169611834) (lf 4899528713) (lf 4899528713)) (node (lf 131407143297191) (lf 1103472078591655956) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 385035) (lf 837764092583575559) (lf 999887085186564128) (lf 385035)) (node (lf 12282388643) (lf 7379535393577343860780) (lf 12282388643) (lf 12282388643)) (node (lf 6375989323) (lf 9150593972437638709312) (lf 6375989323) (lf 6375989323)) (node (lf 2056371) (lf 1103486373048336416) (lf 2056371) (lf 2056371))) (node (node (lf 1253401) (lf 7379517368183718068248) (lf 1253401) (lf 1253401)) (node (lf 103916399648939) (lf 7822257255745224917044) (lf 103916399648939) (lf 103916399648939)) (node (lf 5839167561) (lf 9150621000632472748108) (lf 5839167561) (lf 5839167561)) (node (lf 17249067257) (lf 1103489672657010736) (lf 17249067257) (lf 17249067257))) (node (node (lf 11208532131) (lf 1116976278525526040) (lf 11208532131) (lf 11208532131)) (node (lf 15235326147) (lf 8412580088802280210486) (lf 15235326147) (lf 15235326147)) (node (lf 15101321435) (lf 1117019159479009382) (lf 15101321435) (lf 15101321435)) (node (lf 3211559) (lf 5903588682303826657288) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1409392645) (lf 3178857) (lf 828750302298767380) (lf 1409392645)) (node (lf 26941055082509) (lf 125358553464916) (lf 26941055082509) (lf 26941055082509)) (node (lf 114362699792580) (lf 8412679170193105797178) (lf 114362699792580) (lf 114362699792580)) (node (lf 7449960491) (lf 1103469879702585366) (lf 7449960491) (lf 7449960491))) (node (node (lf 1812111379) (lf 1144024264971190283) (lf 1071957877524906022) (lf 1812111379)) (node (lf 9002857885867424759956) (lf 7896107278036934131756) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15101206729) (lf 9371864833728054919240) (lf 15101206729) (lf 15101206729)) (node (lf 8523800631) (lf 134702523777060) (lf 8523800631) (lf 8523800631))) (node (node (lf 101715094462601) (lf 7527136356769936703512) (lf 101715094462601) (lf 101715094462601)) (node (lf 1564735) (lf 7822338320538517733428) (lf 1564735) (lf 1564735)) (node (lf 6510157849) (lf 8486529211176512684116) (lf 6510157849) (lf 6510157849)) (node (lf 3260675) (lf 134704134553680) (lf 3260675) (lf 3260675))) (node (node (lf 11611185315) (lf 100067638165556) (lf 11611185315) (lf 11611185315)) (node (lf 97926681115943860034904068) (lf 8412634131997808754742) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 123710025212065) (lf 1103475376321282056) (lf 123710025212065) (lf 123710025212065)) (node (lf 3375413) (lf 7010483398720960593928) (lf 3375413) (lf 3375413)))) (node (node (node (lf 73735) (lf 3375481) (lf 7231916392896497319958) (lf 73735)) (node (lf 4228259887) (lf 139652607492186) (lf 4228259887) (lf 4228259887)) (node (lf 120410282221763) (lf 1116994970223198266) (lf 120410282221763) (lf 120410282221763)) (node (lf 69826438291535) (lf 1130517865746268182) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 99516071190675) (lf 116558433779736) (lf 1071965575314260038) (lf 99516071190675)) (node (lf 101717107859607) (lf 7896161321232462676012) (lf 101717107859607) (lf 101717107859607)) (node (lf 14698569923) (lf 981894677043822664) (lf 14698569923) (lf 14698569923)) (node (lf 8121147497) (lf 134702523793446) (lf 8121147497) (lf 8121147497))) (node (node (lf 10404369013426299748362) (lf 8412634115505134338072) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 140200686117047) (lf 8412697181293080428596) (lf 140200686117047) (lf 140200686117047)) (node (lf 12765570287405265141786) (lf 1008923971389489238) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3260685) (lf 138001460822078) (lf 3260685) (lf 3260685))) (node (node (lf 8412526040113556504708) (lf 117659958689846) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125908377182341) (lf 8486484158687564480566) (lf 125908377182341) (lf 125908377182341)) (node (lf 15369789603) (lf 1103503963624030216) (lf 15369789603) (lf 15369789603)) (node (lf 3244351) (lf 101164197412872) (lf 3244351) (lf 3244351)))) (node (node (node (lf 221195) (lf 11543085067) (lf 7010510433512864399392) (lf 221195)) (node (lf 1369129474381414416) (lf 7379508371979579588652) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 112713566560397) (lf 8265096213702441074752) (lf 112713566560397) (lf 112713566560397)) (node (lf 974899) (lf 1130511268944838682) (lf 974899) (lf 974899))) (node (node (lf 10256632912558071889926) (lf 8264916047727113371672) (lf 936856481612562500) (lf 10256632912558071889926)) (node (lf 136901614297241) (lf 1008900881645305900) (lf 136901614297241) (lf 136901614297241)) (node (lf 6376054855) (lf 8412670172889455689804) (lf 6376054855) (lf 6376054855)) (node (lf 2007261) (lf 1103486373719425066) (lf 2007261) (lf 2007261))) (node (node (lf 999903581619568790) (lf 963853890255241240) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 141300197695665) (lf 7527109351664846848054) (lf 141300197695665) (lf 141300197695665)) (node (lf 1008927827197329612) (lf 1117012562409242714) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3227927) (lf 138001997692998) (lf 3227927) (lf 3227927))) (node (node (lf 11208532105) (lf 12483117114) (lf 11208532105) (lf 11208532105)) (node (lf 127008023060679) (lf 7379562422871689527354) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892455) (lf 1130507969470382092) (lf 1892455) (lf 1892455)) (node (lf 3227975) (lf 5682263784414951669772) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1204357) (lf 3391835) (lf 6494001588452941152268) (lf 1204357)) (node (lf 90068884532267570048622602) (lf 136352864600136) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 44535120437257) (lf 8265060181606887161914) (lf 44535120437257) (lf 44535120437257)) (node (lf 1071983720075411622) (lf 1103478675661520916) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1140957193) (lf 981883680853491723) (lf 101166076461092) (lf 1140957193)) (node (lf 6863008549520194945170) (lf 9371783753541599313964) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 7449862223) (lf 9371972915721065496640) (lf 7449862223) (lf 7449862223)) (node (lf 9224480056518695862450) (lf 1130512368859136032) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 18143619768329) (lf 8264961083723387158552) (lf 18143619768329) (lf 18143619768329)) (node (lf 9224227824150620029098) (lf 9371783757939645825076) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8120967255) (lf 8265105231896812109908) (lf 8120967255) (lf 8120967255)) (node (lf 2105593) (lf 1130517867491098672) (lf 2105593) (lf 2105593))) (node (node (lf 11476983971) (lf 100067101294636) (lf 11476983971) (lf 11476983971)) (node (lf 14161633475) (lf 7527172402059630149686) (lf 14161633475) (lf 14161633475)) (node (lf 140202699612375) (lf 1130480481410842632) (lf 140202699612375) (lf 140202699612375)) (node (lf 3326247) (lf 5903624711100845686792) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630683653) (lf 3441003) (lf 6493992585651732906004) (lf 4630683653)) (node (lf 97318390292621) (lf 139652204838996) (lf 97318390292621) (lf 97318390292621)) (node (lf 114362699792520) (lf 8412697184591615311930) (lf 114362699792520) (lf 114362699792520)) (node (lf 13355938164155175485482) (lf 1130494776001740822) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 10403094675) (lf 1144030862041055243) (lf 792726999885283370) (lf 10403094675)) (node (lf 1499191) (lf 8486403088396713525292) (lf 1499191) (lf 1499191)) (node (lf 6107603027) (lf 8412670170690432434248) (lf 6107603027) (lf 6107603027)) (node (lf 17114800375) (lf 1130511269615927332) (lf 17114800375) (lf 17114800375))) (node (node (lf 101715631349897) (lf 9371810764144247308312) (lf 101715631349897) (lf 101715631349897)) (node (lf 69823350956087) (lf 918833287144243252) (lf 69823350956087) (lf 69823350956087)) (node (lf 12691792315561036808216) (lf 1035944469642133588) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 3449251) (lf 16443179112) (lf 3449251) (lf 3449251))) (node (node (lf 125905692565667) (lf 116560312827956) (lf 125905692565667) (lf 125905692565667)) (node (lf 117111747289283) (lf 8265096208204882935862) (lf 117111747289283) (lf 117111747289283)) (node (lf 141302345375905) (lf 134702523547656) (lf 141302345375905) (lf 141302345375905)) (node (lf 3522869) (lf 7674566185375712411656) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1122313) (lf 3473785) (lf 7305766419586253045782) (lf 1122313)) (node (lf 7449468971) (lf 136354475212896) (lf 7449468971) (lf 7449468971)) (node (lf 119860459299010) (lf 7822320312737077985344) (lf 119860459299010) (lf 119860459299010)) (node (lf 17114718439) (lf 1130534358420930582) (lf 17114718439) (lf 17114718439))) (node (node (lf 117108257235077) (lf 125354526933016) (lf 7305793463174249873470) (lf 117108257235077)) (node (lf 9076653869361651925142) (lf 954857686116761644) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5704818709) (lf 1008916274808094792) (lf 5704818709) (lf 5704818709)) (node (lf 1153058410315284664) (lf 1103489671985922086) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 120409073868947) (lf 9371864807339775852568) (lf 120409073868947) (lf 120409073868947)) (node (lf 17114325179) (lf 8412724202890844700724) (lf 17114325179) (lf 17114325179)) (node (lf 120410684874907) (lf 1026938369899003990) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211535) (lf 1103492972534120516) (lf 3211535) (lf 3211535))) (node (node (lf 10846928735012479320070) (lf 126456051843126) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8412670170696942895236) (lf 8486511180285328752694) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876069) (lf 1103512759717183496) (lf 1876069) (lf 1876069)) (node (lf 3408193) (lf 7674701293364533772296) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9887652990688889487364) (lf 12482723851) (lf 7305766425083811184672) (lf 9887652990688889487364)) (node (lf 1581233) (lf 8412526040109193527340) (lf 1581233) (lf 1581233)) (node (lf 121510062301325) (lf 9150539929242110165056) (lf 121510062301325) (lf 121510062301325)) (node (lf 1666396739890462770) (lf 1130525562596212762) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 10256777044238822162438) (lf 9150359763266782461976) (lf 999907975907491910) (lf 10256777044238822162438)) (node (lf 12953526425) (lf 1026915280154820652) (lf 12953526425) (lf 12953526425)) (node (lf 52232641470487) (lf 8412679180088710447180) (lf 52232641470487) (lf 52232641470487)) (node (lf 2089087) (lf 1103490771766001706) (lf 2089087) (lf 2089087))) (node (node (lf 1297071879269580816) (lf 981868288764755992) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 9445602264933595480224) (lf 8264979114614571089974) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 69825498701911) (lf 1026943867457142880) (lf 69825498701911) (lf 69825498701911)) (node (lf 3162395) (lf 1130525565817438282) (lf 3162395) (lf 3162395))) (node (node (lf 12416589989) (lf 112163071557696) (lf 12416589989) (lf 12416589989)) (node (lf 1035945575462789314) (lf 8043645209526441345082) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 57731273252903) (lf 1130512367516958732) (lf 57731273252903) (lf 57731273252903)) (node (lf 3162443) (lf 6272559594774731063308) (lf 3162443) (lf 3162443)))))) (node (node (node (node (node (lf 286725) (lf 3260753) (lf 7305577262904345001996) (lf 286725)) (node (lf 101166882275492) (lf 125357211287616) (lf 101166882275492) (lf 101166882275492)) (node (lf 4899528773) (lf 9371810782835944980538) (lf 4899528773) (lf 4899528773)) (node (lf 108203214755541699262988326) (lf 134699570495500) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 13691363460) (lf 14630469643) (lf 7674728328156437577760) (lf 13691363460)) (node (lf 3959873587) (lf 7527091331768779194412) (lf 3959873587) (lf 3959873587)) (node (lf 990904631520952460) (lf 9371909865326282195008) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2007219) (lf 1103473178908606496) (lf 2007219) (lf 2007219))) (node (node (lf 14429659287) (lf 7896017195049270280216) (lf 14429659287) (lf 14429659287)) (node (lf 34638576050203) (lf 9372062976718496792620) (lf 34638576050203) (lf 34638576050203)) (node (lf 1108007568553951430) (lf 8412724216084984234060) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1720444884026638398) (lf 134701583761450) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 15101075617) (lf 9150593950447406153752) (lf 15101075617) (lf 15101075617)) (node (lf 5033730115) (lf 9371783759039157452854) (lf 5033730115) (lf 5033730115)) (node (lf 69825364418639) (lf 1144037459111002208) (lf 69825364418639) (lf 69825364418639)) (node (lf 3178785) (lf 138002668781648) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1597603) (lf 3342687) (lf 792710507210866700) (lf 1597603)) (node (lf 12483657899) (lf 126457528238156) (lf 12483657899) (lf 12483657899)) (node (lf 5436416009) (lf 8265096210403906191418) (lf 5436416009) (lf 5436416009)) (node (lf 57731273498697) (lf 1130507970007253012) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 3288473609) (lf 102261695397895) (lf 855785095410728998) (lf 3288473609)) (node (lf 169328347742228) (lf 8043645201829859950636) (lf 169328347742228) (lf 169328347742228)) (node (lf 12396576851988690042896) (lf 7822338331533634011208) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2023543) (lf 1130525562998865952) (lf 2023543) (lf 2023543))) (node (node (lf 1677893641) (lf 9371765728147973521432) (lf 1677893641) (lf 1677893641)) (node (lf 12953559227) (lf 864790091615698996) (lf 12953559227) (lf 12953559227)) (node (lf 6510256201) (lf 9371909876321398472788) (lf 6510256201) (lf 6510256201)) (node (lf 17248821441) (lf 1130534360165761072) (lf 17248821441) (lf 17248821441))) (node (node (lf 8338730055520019054755) (lf 117659287601196) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55530505183301) (lf 900819988146356278) (lf 55530505183301) (lf 55530505183301)) (node (lf 1843297) (lf 1130488177992351752) (lf 1843297) (lf 1843297)) (node (lf 3309867) (lf 828744803935240200) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13221568645) (lf 3342703) (lf 7674755343157132083220) (lf 13221568645)) (node (lf 846773498580123812) (lf 14362165334) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 58829979623499) (lf 1008908578226700346) (lf 58829979623499) (lf 58829979623499)) (node (lf 827437) (lf 138001058545686) (lf 827437) (lf 827437))) (node (node (lf 14161207443) (lf 1144039658134208523) (lf 1071957878195994672) (lf 14161207443)) (node (lf 11437512784544503578662) (lf 7896125292435443646508) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14430150867) (lf 8265105225299742343240) (lf 14430150867) (lf 14430150867)) (node (lf 17114783959) (lf 1130517866685792292) (lf 17114783959) (lf 17114783959))) (node (node (lf 828750302635278472) (lf 8412616101106624823320) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 11732417495893935570990) (lf 9150539922645040398388) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 1794139) (lf 9372062998708729348180) (lf 1794139) (lf 1794139)) (node (lf 3227913) (lf 1130511271360757822) (lf 3227913) (lf 3227913))) (node (node (lf 12148056197) (lf 136351522422836) (lf 12148056197) (lf 12148056197)) (node (lf 112713432342661) (lf 8043744286519220420662) (lf 112713432342661) (lf 112713432342661)) (node (lf 1153045214564843680) (lf 1130511267736879112) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3522871) (lf 7010555456314998652936) (lf 3522871) (lf 3522871)))) (node (node (node (lf 9740205143287027277830) (lf 3359103) (lf 828753601236353050) (lf 9740205143287027277830)) (node (lf 35737416622125) (lf 139653278580836) (lf 35737416622125) (lf 35737416622125)) (node (lf 42336231399437) (lf 9150485886046581620800) (lf 42336231399437) (lf 42336231399437)) (node (lf 17248690353) (lf 1103478676064174106) (lf 17248690353) (lf 17248690353))) (node (node (lf 954862087250813074) (lf 6715389545532692463640) (lf 891817186803892286) (lf 954862087250813074)) (node (lf 12416639157) (lf 8412679162496524402732) (lf 12416639157) (lf 12416639157)) (node (lf 1098999269653364884) (lf 1035937872572366920) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2056379) (lf 1130517866820010022) (lf 2056379) (lf 2056379))) (node (node (lf 1826977) (lf 954846691000483864) (lf 1826977) (lf 1826977)) (node (lf 1441187619047604256) (lf 8486529193584326639668) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 9224371956382669815962) (lf 9372062999808240975958) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3178773) (lf 134703328591940) (lf 3178773) (lf 3178773))) (node (node (lf 12282290339) (lf 109963645616186) (lf 12282290339) (lf 12282290339)) (node (lf 98530627489893313900199942) (lf 9150611981338590085174) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 57731139018789) (lf 1130488178260787212) (lf 57731139018789) (lf 57731139018789)) (node (lf 3178821) (lf 882780300735184904) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 155659) (lf 3408215) (lf 666609717644263436) (lf 155659)) (node (lf 101166882259080) (lf 139650862661696) (lf 101166882259080) (lf 101166882259080)) (node (lf 57729796874311) (lf 8043681238323460374586) (lf 57729796874311) (lf 57729796874311)) (node (lf 127008828350631) (lf 1130485979774369812) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 139271) (lf 868363) (lf 891800694129475616) (lf 139271)) (node (lf 12148170915) (lf 9150404810258172526636) (lf 12148170915) (lf 12148170915)) (node (lf 6376005711) (lf 8412724209487914467392) (lf 6376005711) (lf 6376005711)) (node (lf 2023603) (lf 1130500274231050272) (lf 2023603) (lf 2023603))) (node (node (lf 118209782145171) (lf 9150395792063801491480) (lf 118209782145171) (lf 118209782145171)) (node (lf 1414164371814563866) (lf 9371765743541136310324) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1108007568553853078) (lf 1026932872340865100) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9445881521099734106302) (lf 138001058758704) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 2617548835) (lf 9150611964845915668504) (lf 2617548835) (lf 2617548835)) (node (lf 13356277955) (lf 7896071254737473241142) (lf 13356277955) (lf 13356277955)) (node (lf 12913288357382577635406) (lf 9371981942711529554020) (lf 12913288357382577635406) (lf 12913288357382577635406)) (node (lf 3195173) (lf 1130534363252768862) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1409359877) (lf 3408231) (lf 5903633724897170210836) (lf 1409359877)) (node (lf 26941055131685) (lf 117661971955796) (lf 26941055131685) (lf 26941055131685)) (node (lf 110514274869385) (lf 9371900854828492554298) (lf 110514274869385) (lf 110514274869385)) (node (lf 1621361843598311496) (lf 134700107366420) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 5436219409) (lf 1144019866924613643) (lf 936849888703545382) (lf 5436219409)) (node (lf 101716973625493) (lf 9371810775139363586092) (lf 101716973625493) (lf 101716973625493)) (node (lf 123709085556937) (lf 8412634141893413404744) (lf 123709085556937) (lf 123709085556937)) (node (lf 8121147447) (lf 1130494776941264932) (lf 8121147447) (lf 8121147447))) (node (node (lf 101715094462613) (lf 9150422813661565763608) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953559213) (lf 8265042163909842763828) (lf 12953559213) (lf 12953559213)) (node (lf 5704851481) (lf 1008922871877861460) (lf 5704851481) (lf 5704851481)) (node (lf 3219847) (lf 134703463465030) (lf 3219847) (lf 3219847))) (node (node (lf 55528894341157) (lf 126455380754476) (lf 55528894341157) (lf 55528894341157)) (node (lf 97926090784102505085681668) (lf 7896125297933001785398) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6510223393) (lf 1130493675550572552) (lf 6510223393) (lf 6510223393)) (node (lf 3244337) (lf 6125039683181291503624) (lf 3244337) (lf 3244337)))) (node (node (node (lf 11074183301) (lf 3424627) (lf 7010483406417541988374) (lf 11074183301)) (node (lf 846773498580074636) (lf 125358956118106) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 99740291179273090748661770) (lf 9371972912422530613306) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 61030076833871) (lf 1130511268676403222) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 46732801155093) (lf 102264782405656) (lf 891820490707484740) (lf 46732801155093)) (node (lf 101717107957927) (lf 918828889097732140) (lf 101717107957927) (lf 101717107957927)) (node (lf 14698602707) (lf 9150548940839411433544) (lf 14698602707) (lf 14698602707)) (node (lf 16577650871) (lf 1130496976098770982) (lf 16577650871) (lf 16577650871))) (node (node (lf 1270046982567772170) (lf 7822338305145354944536) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 12953575611) (lf 8412679166894570913844) (lf 12953575611) (lf 12953575611)) (node (lf 1558297154224275482) (lf 9371927891819419615318) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3178765) (lf 1103503967247908926) (lf 3178765) (lf 3178765))) (node (node (lf 125906229502117) (lf 109963377180726) (lf 125906229502117) (lf 125906229502117)) (node (lf 125908377247941) (lf 9150548930943806783542) (lf 125908377247941) (lf 125908377247941)) (node (lf 7181492323) (lf 1130514566271811592) (lf 7181492323) (lf 7181492323)) (node (lf 3473723) (lf 882806691161735176) (lf 3473723) (lf 3473723)))) (node (node (node (lf 13490135177) (lf 3506559) (lf 8191210137324945391642) (lf 13490135177)) (node (lf 1369121227842879504) (lf 16643981418) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 121510062301387) (lf 9371864829330008408128) (lf 121510062301387) (lf 121510062301387)) (node (lf 140753461969072) (lf 1103486372645683226) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 1237015) (lf 7527046284777389129752) (lf 7674737355146901635140) (lf 1237015)) (node (lf 136902151184567) (lf 8412697176895033917484) (lf 136902151184567) (lf 136902151184567)) (node (lf 1761367) (lf 9372062992111659581512) (lf 1761367) (lf 1761367)) (node (lf 2105589) (lf 1130534359494672422) (lf 2105589) (lf 2105589))) (node (node (lf 1564823) (lf 8265105198911463276568) (lf 1564823) (lf 1564823)) (node (lf 106115691323553) (lf 1144013269855191092) (lf 106115691323553) (lf 106115691323553)) (node (lf 15101305045) (lf 9150612001129799385178) (lf 15101305045) (lf 15101305045)) (node (lf 3326229) (lf 1130517868967493702) (lf 3326229) (lf 3326229))) (node (node (lf 126456052375714) (lf 119859250413626) (lf 126456052375714) (lf 126456052375714)) (node (lf 98531217821735768159698950) (lf 1116992771199942710) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 134155788370084) (lf 1130496974353940492) (lf 134155788370084) (lf 134155788370084)) (node (lf 3342661) (lf 936823496263729160) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 548883) (lf 3277145) (lf 6125039685380314759180) (lf 548883)) (node (lf 58827831877675) (lf 125357748158536) (lf 58827831877675) (lf 58827831877675)) (node (lf 57729259986953) (lf 9371846811632964010042) (lf 57729259986953) (lf 57729259986953)) (node (lf 135805189808295) (lf 1130494775867523092) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 385031) (lf 1026915279751708679) (lf 828753601907441700) (lf 385031)) (node (lf 12282388627) (lf 7527109346167288709164) (lf 12282388627) (lf 12282388627)) (node (lf 7449731147) (lf 8486529200181396406336) (lf 7449731147) (lf 7449731147)) (node (lf 1859795) (lf 1130507970812559392) (lf 1859795) (lf 1859795))) (node (node (lf 18143619768341) (lf 7527091320773662916632) (lf 18143619768341) (lf 18143619768341)) (node (lf 103916399583387) (lf 8264979113515059462196) (lf 103916399583387) (lf 103916399583387)) (node (lf 8120885333) (lf 1117004865827848268) (lf 8120885333) (lf 8120885333)) (node (lf 2105599) (lf 1130511270421233712) (lf 2105599) (lf 2105599))) (node (node (lf 11476967587) (lf 1143997876692402200) (lf 11476967587) (lf 11476967587)) (node (lf 13624729795) (lf 8486367065097252634678) (lf 13624729795) (lf 13624729795)) (node (lf 140202833862871) (lf 1144040757645885542) (lf 140202833862871) (lf 140202833862871)) (node (lf 3227943) (lf 6493884492663606050824) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2483134469) (lf 3228009) (lf 7674566191972782178324) (lf 2483134469)) (node (lf 3288703013) (lf 126458065109076) (lf 3288703013) (lf 3288703013)) (node (lf 936859236700815496) (lf 963872581952913466) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7181459499) (lf 1130491477466808342) (lf 7181459499) (lf 7181459499))) (node (node (lf 1812127763) (lf 1026932871938015243) (lf 8191210143922015158310) (lf 1812127763)) (node (lf 9002839869819446395028) (lf 8043681230626878980140) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123159329734856) (lf 7896161336625625464904) (lf 123159329734856) (lf 123159329734856)) (node (lf 7986798679) (lf 138001058660388) (lf 7986798679) (lf 7986798679))) (node (node (lf 88520954912905) (lf 8265006119719660945432) (lf 88520954912905) (lf 88520954912905)) (node (lf 35738356244535) (lf 7896125296833490157620) (lf 35738356244535) (lf 35738356244535)) (node (lf 8120967193) (lf 1026937270387376212) (lf 8120967193) (lf 8120967193)) (node (lf 3293443) (lf 138002669437008) (lf 3293443) (lf 3293443))) (node (node (lf 12148056227) (lf 105565196386356) (lf 12148056227) (lf 12148056227)) (node (lf 112713432342723) (lf 918834386655871030) (lf 112713432342723) (lf 112713432342723)) (node (lf 123710025113761) (lf 1130496974085505032) (lf 123710025113761) (lf 123710025113761)) (node (lf 3391797) (lf 7231844327605877866504) (lf 3391797) (lf 3391797)))) (node (node (node (lf 188423) (lf 3408249) (lf 7453277321781414592534) (lf 188423)) (node (lf 7449485359) (lf 125359358771296) (lf 7449485359) (lf 7449485359)) (node (lf 119860459299010) (lf 1144016568390074426) (lf 119860459299010) (lf 119860459299010)) (node (lf 69826438291503) (lf 1130525562327777302) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 117108257235091) (lf 117657945423896) (lf 999910180299456586) (lf 117108257235091)) (node (lf 105015642742935) (lf 8265096202707324796972) (lf 105015642742935) (lf 105015642742935)) (node (lf 14698569875) (lf 9371927884122838220872) (lf 14698569875) (lf 14698569875)) (node (lf 206716307161192) (lf 138001058676774) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 12550627475) (lf 8486421091800106762264) (lf 12550627475) (lf 12550627475)) (node (lf 17114341567) (lf 981883681927544884) (lf 17114341567) (lf 17114341567)) (node (lf 122610379350219) (lf 9150593984532266614870) (lf 122610379350219) (lf 122610379350219)) (node (lf 3293453) (lf 1130534361105285182) (lf 3293453) (lf 3293453))) (node (node (lf 1368103) (lf 119858981978166) (lf 1368103) (lf 1368103)) (node (lf 8412670172896167502018) (lf 981884781439172662) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15504007363) (lf 1130525561388253192) (lf 15504007363) (lf 15504007363)) (node (lf 3277119) (lf 1071957875511640072) (lf 3277119) (lf 3277119)))) (node (node (node (lf 352267) (lf 12080021515) (lf 855785095008075808) (lf 352267)) (node (lf 12953460909) (lf 7527082324569524437036) (lf 12953460909) (lf 12953460909)) (node (lf 121509793849485) (lf 8412670166292385923136) (lf 121509793849485) (lf 121509793849485)) (node (lf 811091) (lf 1130512368456482842) (lf 811091) (lf 811091))) (node (node (lf 10256777027746147745798) (lf 8412490000317058220056) (lf 999906876395864132) (lf 10256777027746147745798)) (node (lf 12953526453) (lf 9150593961442522431532) (lf 12953526453) (lf 12953526453)) (node (lf 7986733143) (lf 954875278302806092) (lf 7986733143) (lf 7986733143)) (node (lf 2007229) (lf 1130507971483648042) (lf 2007229) (lf 2007229))) (node (node (lf 1318945) (lf 9150548914451132366872) (lf 1318945) (lf 1318945)) (node (lf 7121298999747529801888) (lf 7822257256844736544822) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1826911) (lf 1144034160576118874) (lf 1826911) (lf 1826911)) (node (lf 3277079) (lf 1103512763877933126) (lf 3277079) (lf 3277079))) (node (node (lf 12416589991) (lf 136351925076026) (lf 12416589991) (lf 12416589991)) (node (lf 127008023044291) (lf 7527136375461634375738) (lf 127008023044291) (lf 127008023044291)) (node (lf 61029942616163) (lf 1103489670241091596) (lf 61029942616163) (lf 61029942616163)) (node (lf 3260743) (lf 5903624713299868942348) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1335429) (lf 3473755) (lf 828753600296828940) (lf 1335429)) (node (lf 90068884532267569981440010) (lf 139651399532616) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7047028805) (lf 918836585679126586) (lf 7047028805) (lf 7047028805)) (node (lf 1108012517094375590) (lf 1130500273425743892) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 2214731789) (lf 864791188308672523) (lf 828755801064947750) (lf 2214731789)) (node (lf 1482805) (lf 7379562415175108132908) (lf 1482805) (lf 1482805)) (node (lf 1712209) (lf 1035933474525855808) (lf 1712209) (lf 1712209)) (node (lf 2040053) (lf 1103492970118201376) (lf 2040053) (lf 2040053))) (node (node (lf 2214797335) (lf 8412535036313332006936) (lf 2214797335) (lf 2214797335)) (node (lf 9224227824150620029082) (lf 7822284277342989189172) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6510272537) (lf 8412679184486756958292) (lf 6510272537) (lf 6510272537)) (node (lf 17249018081) (lf 1103503966308384816) (lf 17249018081) (lf 17249018081))) (node (node (lf 12013854883) (lf 105564659515436) (lf 12013854883) (lf 12013854883)) (node (lf 15235375299) (lf 7822320307239519846454) (lf 15235375299) (lf 15235375299)) (node (lf 14967070935) (lf 1103463281693196296) (lf 14967070935) (lf 14967070935)) (node (lf 3162411) (lf 828743704423596040) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630814725) (lf 3457387) (lf 828753600833699860) (lf 4630814725)) (node (lf 103915460059301) (lf 119861129461846) (lf 103915460059301) (lf 103915460059301)) (node (lf 114362699776136) (lf 8486484160886587736122) (lf 114362699776136) (lf 114362699776136)) (node (lf 876645) (lf 1130496975025029142) (lf 876645) (lf 876645))) (node (node (lf 12013707411) (lf 1008923970718318603) (lf 101166479114282) (lf 12013707411)) (node (lf 30239992635415) (lf 900814490588217388) (lf 30239992635415) (lf 30239992635415)) (node (lf 5704933443) (lf 954873079279550536) (lf 5704933443) (lf 5704933443)) (node (lf 16712130791) (lf 1103490771363348516) (lf 16712130791) (lf 16712130791))) (node (node (lf 6789122479188201341064) (lf 7527172385566955733016) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 34638576148527) (lf 7896161325630509187124) (lf 34638576148527) (lf 34638576148527)) (node (lf 12691900407449786155032) (lf 9150621005030519259220) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 3547567) (lf 16845832296) (lf 3547567) (lf 3547567))) (node (node (lf 125906229436579) (lf 119858847760436) (lf 125906229436579) (lf 125906229436579)) (node (lf 125907840311491) (lf 8412670160794827784246) (lf 125907840311491) (lf 125907840311491)) (node (lf 1153045214564942032) (lf 138001058430984) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3359031) (lf 720650714149552136) (lf 3359031) (lf 3359031)))) (node (node (node (lf 9739988966106397196292) (lf 3539321) (lf 8191210135125922136086) (lf 9739988966106397196292)) (node (lf 4228243495) (lf 139653010145376) (lf 4228243495) (lf 4228243495)) (node (lf 14631395522) (lf 7896107289032050409536) (lf 14631395522) (lf 14631395522)) (node (lf 17047609574) (lf 1130491477735243802) (lf 17047609574) (lf 17047609574))) (node (node (lf 117110136316053) (lf 126454038577176) (lf 882809987549134910) (lf 117110136316053)) (node (lf 9076626847213796245654) (lf 9150539918246993887276) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1531270608053633044) (lf 9150593976835685220424) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 136905708437688) (lf 1130511269750145062) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 119859250946194) (lf 7896161310237346398232) (lf 119859250946194) (lf 119859250946194)) (node (lf 17114325175) (lf 8486511179185817124916) (lf 17114325175) (lf 17114325175)) (node (lf 9224371956933029675210) (lf 9150611998930776129622) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3244303) (lf 1103496271069052996) (lf 3244303) (lf 3244303))) (node (node (lf 10847144907794593103878) (lf 12214681654) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8412670172895966150788) (lf 1008906379203444790) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047258211) (lf 1130534357481406472) (lf 7047258211) (lf 7047258211)) (node (lf 3440961) (lf 8191210127429340741640) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9887797105876965343236) (lf 12885426187) (lf 7674701306558673305632) (lf 9887797105876965343236)) (node (lf 1466419) (lf 810742498040643628) (lf 1466419) (lf 1466419)) (node (lf 121509793800333) (lf 9371900858127027437632) (lf 121509793800333) (lf 121509793800333)) (node (lf 2023669) (lf 137999044902938) (lf 2023669) (lf 2023669))) (node (node (lf 10268893331) (lf 9371720692151699734552) (lf 8781650087062056714310) (lf 10268893331)) (node (lf 16711688377) (lf 9150611975841031946284) (lf 16711688377) (lf 16711688377)) (node (lf 52232641372183) (lf 963882477557563468) (lf 52232641372183) (lf 52232641372183)) (node (lf 69826438225983) (lf 1130512369530224682) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1297089471455625232) (lf 9371927857734559154200) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 9445602264933327044768) (lf 8412553067204515938358) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 69825498701903) (lf 9150612004428334268512) (lf 69825498701903) (lf 69825498701903)) (node (lf 3195163) (lf 138002266128458) (lf 3195163) (lf 3195163))) (node (node (lf 11879620745) (lf 116561118134336) (lf 11879620745) (lf 11879620745)) (node (lf 126458200129735) (lf 8265006138411358617658) (lf 126458200129735) (lf 126458200129735)) (node (lf 61029808365607) (lf 1130514566540247052) (lf 61029808365607) (lf 61029808365607)) (node (lf 3195211) (lf 6493920523659648335884) (lf 3195211) (lf 3195211)))))))
set_option maxRecDepth 524288 in
private def p40199 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe041b05239871213fc1f752378c020fa291ac6e5092e126c78d91611e3148ce31d83890a96114a918c09b0eb61cac3d5826e8f3f01dc11880a10f3d48be8b08f70a45b1dd407a522b816e05ac73252299cee458473c522780be001407a52258c763cca911c8630f59488690e809aa433486404d521f90a61dd290ec7752437214c3af52198ec2451c07a47398e721eca90bc00907d11e7e12b86e504d647143d5800d00ae016c3958e3f1ca21e7c8b0821b242b18ec729521380ea01dc73252119d6e08bc779520f90c21dc28f5c05723d5483602b8031014a0474903c05f2387026c8e18742a3b71ba43354ebd9d7a36bc2058ec0a36b1b9c9044ae38dda1b9c57191b523b6481c905c247241306741155207a3b647ec7a15205885a0f6a901c5f507dd47ee37386e306da0b461688360a3b73bbc9018f27240a2b8c8fd823d1e16096403b80590dce1b8c0b98f8f237a026c3af87330f2e471c15e91daa40b480c79381651d5a1b9c37180a51bbe05bc90291dba3b60d82902c6950d12080c16f5203a36a3b34777818f15c608b40b58e8100ea481490180ab02ca3ab2902d1bd02e63e3a901c25300b21b9c371809b238a1d7c1b1873306c21e5c15e81dca36b47ec571822d0dce1b8c12082451e163c9c03b825102e605bc0b28f8f1cba3ab48de80570156026c3af87330f2e46d477791c5238e48061b182bd06c146d68fd8ae304823c2c03b82451e4e09440b98f8f237a05bc72e805702ca3ab4055809b0eb61cac3d5822d04d61b9c3718363236a0d828efd1df0f2547268e291bd239147fe4308792a3f7382c57191f902ca3ab404f80730dda47ec785824d02e605bc0b58f8f1cba3a04900811d23fd480602b91bd0e5e026c12c81f11ddd47fe0ff8ddea3fb218c3bf51fb9c162b8c8fc81651d5a027c039822d0dce1b9411c822b1d9a009c01b816b1d0201f43a7872b0efa05cc0b7845f1f1e39747c080b70a9605428fcc6ed0dce47de12591f5849e47ce0cb822aa3e321843f851ef891a016c04d875b0ebe1cac39988010fea12942bc83e695c72b8c7a1472f816e015c3974ae3a3ae3c2c37386e302ca3ab45718f2706da0d8415e82d305a239747778057032609640fe820303ba3b346ef87930062029408e91ed8e561d0c02f4ae3a3ae3c2c571822f1d9a08c48f48e0aa3d702dc04d872f8eb61d743af872b0e5e1ccc3c3877f0eea05fc0a8857901ed47a60258084a3cf07748f2c77710861e628f1c0f500be47863b891df90c21d0a8e8c7892383218c3b44ae3a3a21b94349868902e605bc0b58f8f1cba47047c0916115c547762188506a3b309f41c04ae39ef2144427f8ae2a3a3474437286e30d261a240b9816f02d63e3c72e8e810a963e048b091d91ef1476e1b68f42a3b3144427f8aeca3af1b9c11351d588e2116a8e9c7390f35474637286930d1205cc0b7816b1f1e3a042c1854b1f02458428889a6a39f458428851cd8f36472e04d87390ec547260b38f8ea38f064c0ee51c584d6026c3d591c390c21d6a8e0ce810dca152c4d451bf809202128dec6e5093212548ddcf7922c23e028dbc6eb0d261a048db51b991e6148447651b787921392886c6a9221946d61688f42a3671b8c32f51b18cbe19aa8d7c7170cba1c3a3e3c6a3078615cc272473f8e7e1f1a8c2d1850f9146b60cf81a10d3946ae13e91a98e4a19c28d3c10905bd46963548704a2f745ec3e451a3854a468642b919f90ca1eda8cec6a523391cf642c873d0fbe0da28cec28b0569466e38e87218d8645e2177c6c30d3e1c8417786dc8db71a7c38e86daa3331a7c38e86d8a32f19ec1525195a28600a23a0c7410fb5464e35a8704a32305e41b5518f8e821f6c1b5518d86d60b248c5c7db0f7f21a43df51898d3e0c0436e47b98f720dac39e87dea30f219c8c2c8690f69460e14082a4a30301bc21e517f81e20b22427c84f0cf945f637186bd0e1d206e40d917b90d221528bcc69f0db145de39e87c3059145d642d87b8a2e7008c01285daa2e31a842f6516f8d6a0cf4163516d803a00941ec516ba2aa45a60cb8224a2cf0d4418f5165855202fc0715163872e115a8b0c39708bd457e35282f7065a0aca8aec12b22b702ec07146e18e3e1b828a7d14f1fde104c7f45159800e000412981df22af09bc3c988610f550c8e373832b0645455637383228fa7095413883490f5621843e951538dc61c6c8a8c32f0df5453e212840d1fd545361fd86cb07f1452e09b8070a2931fdc8a3c8430eed4516194828d0565450e0cc819b0d39142636583fb0a11450636c86bf0d82100289fc571090944f634586970a1544ee39086e08dbf1afc36f5139891612a289bc57b0b6144d60b39124a26704ac898c0bb01c944be2b88488a25b1a7c370512b8d3e1af436e51298dc61b9c62b512790c22002890c6890a164482287c50f0d1a1422892cdcf0a96375a891c6a5039217ca890c6e7186d447e28585090d96447288ac39122294476216911b871e0fea88cc43107f5445e2198070a22b11b422b41d388620fe20dfc1d3037e00a2111c19d044520b6432882ca2271a4c34291118ae21bea887c615220d443636b870310aa442e4348866a213132c2668028a1db0a1c19b830aa16f43b48728601216d441e0ce81eea20b441428e852118c1441662f85331901440e28e85211745) (q (ReplayFast.packedGroup 6 0x5ac0b98e5f1c6639949098e7d04264afc6d3811d132e248c4be82e70b0a243490692ba96172c9c5858e7102d2392c11691d71dee084c95b8e2701664ac295dc28305452c9e585822d164e05ac8eb8ef70426364a95cc1f303ee3ae41178f129b2705ac11691d71dee01dc0b48e4b1e56364c11782331e26080c6e1816d02c23d4474b920d092a126424792731e954abe7a584971ead364e795822d0dce3ae40fe8f13257237d41188ef716df065c1144b27850e0af458582890f9221a43da822d0dc61b9c73891d706c239940b781651c66397c736926f05ee0db495f8e691b4e08bc08e82a312192c2e11686e30dce4b045858341066e328c96786e3066a08b434a86e72596457c5b782270d021a443718d931d612c2e96082890f9221a43da822d0dce2c2c9578339164e089c77952afa5820cd495d816925a12c9e3408691255e0bac1738b27054606a42f792d4a55f1a043488b99255e0a8c0d492c696174b0419a86950d122c2a144c6950d120a2419a92c106220a1c585c28325a205a495d833916164b240f992af05c62e62585c6950d124b5c957915f05ba2c2a96bc6ed0d021a545938b9905ce0aca968c22d0dce4b3e1138e64a583084c96092d1259e0ce496b8e6d257e07cc0fe8da71cc639a402a80a7238e1cae3958792a5af398473686810d2217bc96a8b9917ca06bc95752d585d60b9c59381af19314b3e19a86810d221b8c5f892bb25aa398496b82e7259d4b5e37686810d2a1a4437182b3259d4b5673686e303fa0bac7348ca306ca4b4e0b18e5ea5a34b0419a86ed0dc61ba41a0833719464b4473681f303fa398c1be82c102c638ca968c6810d2a1a443718e6122be4b3e5b78d93835e17bc6c952c1866a1bb437186e925820d0419b8ca302c24b3613e837ca5971bb437492c30dda1ba40fe92c4a58305a419a86ed0d2a1a2437492bb06724b0496481f303fa0b8c9628b98a59305a437686950d121ba496452c182d21bb434a86890dd24b04964c2dd17324b0e13e8378a5831a5496082e722be2e62960c1690d021a449608b0b17320bfc17e8bef12464b0c963c1af0bde2f92962c16106f94b0e37586810d121a4c71d8525179a14c409085390a1a2f046d78ba7085e1392960c6810d220bac2f7864719314aee34086950d221a243718bf105ba0b8c0f985ef0c8e364a144c30d061e0a24143821325634ac495d816b1b4e39b495fc203040239a41178e60a57b02b404d52bb845a370c95d92511be94aee11982311d7207fc78952b1a56239c495d81611d2d4aee0b48e4b014a047495a8055045a017c3a188610f26471c76d92b91bea08cc1188eb903e23c4a95cc6e50dce057c00e8084a56f1b9437392b2a56b1b94373802f1c4e4ace05e815ea563015403b816b02de05cc0b28e331cfa397c052811d01ea1dc43bb886110861d0c3b0809b0932125424792971cf14abe17582f716154ab6143834106194aae23d808890cf21a443391a48ed31da44318744a5530a0c18687c910d2215436b528b9cca18ec73c5125a24a369a057c0af04ca1bb437186e90dce4aa49458360a55302bc94c86950d124a9e0b782dea54b1a4434486e32547187c32f52a184a2094c767529fa4863b3c77f81e30bfa3c2294cc26523b61bb43748275251705941c042758dc61b9c1b081eb236502be8eb82650dc61ba437380af23b605940b7816b02e6197c9098671093e4a2c0fd81eb0c2a49c41b0836304ea1ebc4298747253e38fc6d28e371cae094402a929924614a7e938805725363a2c7538e9d04a21264918529b80ae4a74128923125323dc46eb929b1f194a7602b8db71e123bfc94dc11d082e019a94cc499092a372c94b8f6aa5171b9434886891c7a3b3c7448ee90c3e015c12880ab22c248c424a8ee4a507126424a9282815f49bc0575259815637a2057d29b251605940eb91d70d221a243719299014202bc055865f1bd23a8c92c861ea5374a2c0b291d724e24a6612981d700b21a4434486e302e6197c0b5861f24260f8c94c923125261254782529984a60164371865f0bea455c91f528b84ca476a93dc28324f537ae9458deb1bdd4a5e372916124e639440169295823a017a949c6e51e02458477f52918dca116c9398461251f00b403f528d90a61e5a945c23504623ac2944c78b250f214c3a352858dca125c24d92839dca4584771528180ae026c90e80fca4eb02dc93a527f813649f63ad872b8e561eac139527b85464614186527990d21f2293bc5fb0c023dd293ac16b1cc549ce372916108b637f42388f6ea4e302ac0538daaa4df1b9c37182fd05e20d82911d1a10dad1d469118750a4db1e84911d22304dd49ae27c8d4a9bd708bc6f5514b8086452a8d1d1a30dad49a60559230a4cf3b943008f6aa4cb218c3a852638dca398c73c860122c239da930cee30bf23baa92fc0ab02ce3a2292ec75b01351e5603b8059032648fc10d879524b7218c3d05259808210c4038521ba4361e5a92bc059247d495604d807f24a71d6c430874ea4a30104042524f892e126c7b5473b8ff6026c39d8764a49b1d7c04d473381361d6c3af872b0e661d0c3fa9217a42e018a925c09b07d21d7c924c8530fe9491e3cd88250ff1491639c826ea487016402d8ee2a4830634115523f8326077a91ec6e523a948ee37686e90dce1b8c34a868905be) (ReplayFast.packedGroup 6 0x228c0b4816b0d2a1a240eb82e30dca4c1413e8b90a60f228c0b5816100aa1b9437392b51d2e029408e92f180be1d0c430877125e14c1637286e30dce2f6419c8b7aa6073a848b08e9ca6031ddc97c52ff81360d2c3b088430fad4be602a86e50dce0474978c0f50162057a451d2f102c205ac0b480550dda1b8c37486e71c6e392c052825f25f20df4976836525fa228c1a088aea5fb05a40b08e3702d6392c1b2816d1cae4bcc93f52fb9caa199472e51eda3da1d6a97cc16902da395c979816b1c96097c0b08e37014a015497b809b0eb621843a192b71c1e00bc091805ea5ef01dc0398e3f25eb4b7c6f252f38dca125424c8e5322c23942978c16102d6015437286e705824ad474b80a5023a017c3a188610eb61dc471382591dee4bbe115802302bd389e0b581611d2e0474052816d1ea2015437292b71c4e02cc07b84ff1e9245847a58079092a026a976cf130582390a975d21f0f011e9e3b18219104a1e9a974c16f05b54b9e3738eb323e63bc2169c2d316314b969728e80a5b3065c96c52e5860e3c2a971c45f1e351fae42987eaa5c31d941f687fb8fb21fea96fc6e7047a089a929d2530135449e04d84ab224e1d6a96ec0a502c23a2296dcef1060e3c4a168c6e30dce0b4296cc6e7047208a295cc11925714b5e944817ca5ab0c1c0a752d380aa027403e806125a34a1c3a952cf816e03d2965c5791b014b2619c8368a58f21ac3e5c8650f954b0602a80a502fa03d495fd21f0f151e9642187a4a573048c71b52b190121f643ac5299904a1d5a934c24523d146ce42c87dea31f27148afc8e1019e28e26c9c7a70036209439b4ca3803a057a5cccb991c6e04a46d24b998242047c6d54b198dc61b9c1b6836091531aa436b481d90ca20723e4d18f0f91216642d885890171d8c04d47959ce205a4725474190ca202a2c2c1170549099e14182a484271b94373821304ce22a42c281690e823c4c725805702c23a5c055816d1ea21e5477b822b236a009c76d845f04a63d2c03c849524611e5605586e300ee094458c8f570cbe17d4918879509323b6c30a8f489633127458c4b2788be3d2a58cc25100ee49a2585c1f31e5523ee1158ef68e8305a437686e90e8223ec9628a8c91f71bb434a868905c60b748da81f305d6091c47d47418dda1a54344836311f6243417182dd236a1d02486c3630dce24345859128951b1b9c58c48fb8dc61b9c54d8b0506722ab22c2c8a91ce2099c10986ed0dd22a34731858506f20df417588fa951b39c437686e30dd21b9c8da8a8d164e2a6c5828339155a0bac1bc4b278dda2c9a546ce710dda2a34593c24703e639b258cc90d18052a3637186e7151a2a6a47dc6e50dc6058c0b381871c6639f41608bf117ae15ec5ef48ad80b21b9c8e381dd248239922c2c8a9115a161496948ad9cc639c434a86890dce38cc17182c1121a2e0a2c2ce6300b2099c73488a91ce2095410986e50d2a1a2437186e706ca02ac60188ad1916328c48691c505c616140b88e7c9153099c10986e30dce476c0b58e691152398c02c825311f60d848d982bd02ca17d472f81e30156455a47dc267042605ac73488a923b60d8c731825300b21b940b281731cbe4a9473e80ab22c239e403c8495238922a605786ed236a4a643a0c1f3048d099e109826702d6084c13386e30dce1d041b0836d1cd91d0613e821304ce059472f86950d1205bc719874105be49bc1018da7023a09e447d474182e639f40b78e3302ca397c0f881f904ea46d47308da715c63994909849d04ba4832133c2790e8239c413386e3160a0ce413e8aac8e83099c34a86890dc605a445481f705c61d044868277151b2c141a08a8c921b1b8c48683370682328a486c6e317e20ce45cc47418d221a0445481fd0bde05a434a868903ee0b8c75c8f55121a1d042f28be48e83099c13282870e820c32486c27d04f22ab23a0c3690e821f22454c16904ce1a5434486e305ba22a413b8b05121a2a32454c6950d120b7413386e311522e64651890d86823caa454c6950d120b7413386e31e560ce419b8bf084cf1b9c13c8a9a842722a40b588a904ce084c73681651cbe1b9c937820302de243449648a984ce084c89486810d2a1a4437388a91ce239b40fe8e610bde312c0d78b1922be0b9c6018b0b867a2e0a454d1290d2a1a24373816911520b745c1827d2562300a454c16922521a5434486e703ee0b8c5c188a904fa300a454c22d23ae0cf477b8edb04b2364a133c21322521a0434a86910d121b9c5858b2702d24afc1338f131152300c19e8b8305c60b9c0f98b191d6617bc0d78c4a91531bb437492c484cf1b9c37686e904ce4b146014267a57e05a489486950d121b8c37486e704ce0cf45c182e303d646c2133c26904ce08b48eb81690dce22a44538e4b1dee4ae41178edb1d72064c10092b7043e370c71387a3256a0464429874700bd4afe0b491290dda1a5434486e90dce0de416e8c0317064ac619e8f2a964f39b47348213161639c412a86e7042622a44539129045a089c732822f257e39846d381f3014e398c0c9821f0f461e8442988630f2e1eb48e3833d04e52c2e11686e723ae05ac7328e6d24de05940b792bf125a397c486ce33023a369a109cb0b02d6084c73642898d6615f43824213961608b48eb8b2705121f2443487b50dca1b8c937816502de))) (q (ReplayFast.packedGroup 6 0x489c13088251d021e6c0f04215913e085408e80a500aa4b3c3b888610e861f5c6f8802d00bd227e08e80a504a6478a3ebc055023a4b3c3bb88430f321dc44308743014a1b8c3eb91e300be09840038031113e07860f088bf8bea197a44fcf0b25b23b323ebc11d014a1ca612c91e28687197c793421580aa047410a92cf0ee221843a1877710861e6408e80a500aa1b8c8f1805f04a60964130800700624b9c0f092df0bea197c7854215823a029407991e304a6096473492df1cc903ce37286e702da227c0798e171dd103ce3eb816102da05ac0b486ed0dca1b8c37491b5042a0d0c0798495093a123c24c91bd2526197c30a8f751d3a3d247b78f6b0cca116c939923d08da0df41258f1909623d6c1b2823108462a7a1a1c6eb0dca1a24374869300ee01cc03c8e8b1bde3c049499161247a13fc28885c51e0616b445f40f3842a46d407987d702c205b40b5816900aa1ca477b8e8b014a04741a1809b0ebe3b04429800524590d0e8da8e8b0dd61a2437186e90dce1a4c13182551e163bc432f86650c2a171478185111dfe16b427f8d59068630ca760c7d702c246d4745811d014a3b02394c7d702c205a439492b9023a389a394c72901e61f5c0b5805525e2001495a80f504b64882978c72901e61f5c02a86e50dce4bc2394c16100ba0294938809d0e523a3a906c055240d47b612d82511e253b0602a91ec9c4f4adc70947298296084c0b080a501523a8c6f4923d1c4e3a8210ad1b501e61f5c0b0816d02d601547a88ea71e0a029403b825b042a026c3af88530eea4be210ac16d0dca1b9c9778ec11ef903ce3eb889f02c205b40b580550dca0af410a8ee91ea23a9c8da80a5023a3c1479d807704b607cc76480310322483402f874310c21fc439492ef1efa458422f8f71004e0e0c1c881ef00363d942fa80f308160faa977c6e30926125c7b88f8f25bb185432f52958c763df210ac89f0dca1b9c10a8e179c2e4bbc767528384aa471270bc89f1c2e3af43eb81611d1204740b58edb25ba015403b825b240d385e01792b71c2d480e02a80330846018275ec6e52505085637286e30dce085424a849d093246f432f86151d823daa10ac7d702c205ac02a8ebd0fe221843a182150062480c94a8e96a40708540188ebd0fe221843a191b50fae058402a92031d164a560529294a537098c78552039d7a1fd4429875f02c2015402e807704b64c5c04d80a524e207dc7474e278c76199475642159d7a1fd4429875f02c205ac02a821503e64c1c75c8e8500ee096c98a42159d7a1fd4429875f236a05840b58ef3042a01dc98b8eb8842b05ac3eb91b51de63af43fb88430eee1fd4429875f0fe221843a182bd0296084c0b0816d02d20174374819503de07c49018f3300f218ec98886150ce2127c98b8e971c4e3c4c052821525354c5e02a825b1d264c56052809aa62746d4374866b0c2a3bfc78c8e9d1e92096c053930186ca09ca901c6e50dce3b0622f802502bd3af615e87d700aa1b9498092031d7a06540f981ef1e6617d48b0845f1e7e3cc41c1841707d13af602a805d0dca3b148b0845f1d820e0c1c884ff1d7a0f9a983d1b51de607cc75852038fae01540b582bd2602480c8da86e526263c04949845f09fe3c241c19306a4071b947a5916108be3d24013838309fe480c0f7531380ee4c043eb816100aa1b9412d920d1d42458422f8eab1d3a0e0c27f9307882e0f9a980d1b50fae052c109816102d601e4980863b1dee3a2c1318ef303e648347585301857a1f5c02a9301260e17d491c93110c2a3b040f98f30a6233b340f98f42a60f1b8c0f7865f032a3b32980c079236a1f5c0b0816b0dc64c1c32f8079236a01542fa92390c2a3d2474e93011dfd4c1e7ab8ead1e164c0612d920c8faf227c0a5821302c205b40b5816900aa38f471b8e4b1cae46d405292f31c7e01dc12d809b0eb61d7c43088530e861fd43eb82bd2602394c31d92171cb94c0602a86e522c2117c728802707060e440f78e4f0bea4bde20583e88faf05a40b68e5725e605ac725889f1c7a46d471f825b02c238dc052805500ee026c3b088430fae1d7c42987f50eb621843a192171cba1bfc1a583651c8e07dc721521780aa1b8c32f86150bea394472d8417242d228e2d684aa913f05840b6816b02d2015445193011c6e392c72b80a504be4bcc44f92f701361d7c429879724831b9c8e381dd248238fa44fc16902d64c04725825f02c238dc05288a30d2a1a240eb82e300aa1bb4374837d1c860d9444f92fca603058402e9301260e02949388e8ea60f228c0b081690dca1b9c983825f23c64ae408e92b31c254c3e37391c703ba4c2e9208e8aa3c7015491388250f36077400a800723c54c06451816102da0154373930704be4c2c9808ea7023a489c412879b238e0774986d2411e09489e02a874b0ef2489a985d30704be228c0b08055014a02746f492b725be384c74581190166471c8f280f4a6034c1c12f88a300aa1b8c98088430ec21e640ee81e3002217d404d865f261312748de5301a60e228c0b4816b0d2a1a240eb82e30296084c0b0930926024c2c13c930ca437486c0f1530d8dc61b9c5c391d71522085c745530b914605a40b586950d12075c171816102da1bac34886e30dd21bfc2c1857b1d5a197c3328eab0c3e3a8c2e2842917920fd45d15309a60e) (q (ReplayFast.packedGroup 6 0x3bc02a86e504c2127496b92ed0716077c3cd88250ec61fe404d9307013a3d2c6fa854b25be322c31d8ef6a5af098402a80a724fd1e7e0798e7100ea23ec02a86e706e64bb40538253256a3d5c24e91c5045a089c77b879f045e37d48f48eb8a56b094c371865f0bea1cac0ef4b1983c20afc10a80f302ca397c95a8b1904a609647478e8b04f6475a58cc0550dc61b9c749836d1d1e029c58c8ead0cbe17d413987af10a61e5c0ef923f26154ae61158e8a9633192c8ed42bf83c203cc58c82c3057e39c40b28e5e8587059c0b98e96857f03bc0f08b1924ea0d8c10a86e7256a48ec15f825304b24b5c97642bf91f602dc03a80550dca1b8c15f8f4d0152123c04d875b0eba1d7c430886310a61d0c39687ff0f2e077c2fa865f1eae18047a491611e96152c161838300120d9e1fd840300c50b0e02a801b089a00ac0168461010e37d215fd23b05860afc47d80b700aa4ae40ef879b104a1fe49838f4b092a0d9a983c6e522c2117c7a4838309fe12641f752b98dc617d432f8f57071717ec7aa436780ea01543b187370136029c95c836700361f741c5838d109b2194426867ca47723ec02a930703ba1e6c412923aa60f1b9c982c25304b23c4c96bcef7258309e411352b5842a078437186e702ca0d8415e8b9904a609647478e8b253309e48eb4b9980aa03bc02e8b98a4eb3d440b28ea6963308540f080ef01e6015434a86890dc60cd412f82c105c64c144868b19172201d460392751e42029c4f192838dca4a0c0f1879b104a1d8c04d84490ca23df47c7916125494a0e3719282a4eb0b0412f80550dc61b9c8e78b8724ea20943cd81e3250717d4326865f1f1d49d602a923b8ef2048496751cf80ea097c02a86e7060e3c14115822725be06341168e0503ba0274016807d25321e6a603c2c104be03bc02a805d02ce2e665cc92cf0eee210c3cc930e972339f40b38e5e96330b0498286e30fae0ce44f147d78aee03bc34486e30dce1a4c5c385830a162de210ac1e101de03cc37286950d121b8c37386931cc63a240b2816705c63b6c77482150ee2152c772916108be3b8c288802709fe08ac767830716f20cf461c47718dca1b8c3739305066e0cf4621421583c23a240b38ee91d7a03bc0b28edb0d2a1a2417180f31cc601d402a86e50dce0854767822b044e009c116845f1dca152c3aa827b1da6029c94147558dca1b8c3738b91191a0d045fe421583c23a240b38ee901de059476d80f31cc61b9434486e30dce1a4c1838215180e2ff42a585831dca473c5fd421583c23a240b28edb04b6059c7748ebd042a3b4c1b98ed6842b03cc731807500aa029c8e2822d046208bc6f691e91d5d078610a87d703c21d543b882bd16323b5a3b8c2150fae078493a811d25811d563eb8173042a07847749275023a02940bb80ef00aa48ec775872f0856019a397c7430e8e218442987710f1603dc397818083c305cc08e80a500aa07843aa92b50f161e3442988430e8e1dd43cb87b100be047402a800501ee13bc08e80a500aa019c20192d725ce3c8412c923f09fe17d41ff8f18a5af02941298272a56b029408e817c8eab047405292d7113d1cbe37286e30af215f4937897e83c3078415e8173023a02940798055163239b479d80b70e5e3adc44f874310c21dc427c80f68e5f03cc7368075023a029402a92d91de605f439782590f1a026c421848f092a12643aa92911e65227e02a889e8faf085408e80f30fae4c1c95a8e70a60f1f5c983811d014a097c8f153078fae03cc10a811d1cc64ad605b92c08faf05dc07780f302ea08543eb92b51db54be694387aea56b4ad46f680f31cc6085408e80a500aa1b9c0be922d0f1a0cfc18388431d9e1ec411392df045a09ac76952b581e6398c03a8215023a029402a86e702fa48b43c6830710863b3c3aa8227045a1ca2916c0b700ea385c0a747d781e60b047388075014a03bc02a922d256a3d34978802b005a00c40198df51d723d1c042808724d208b423a92ed1e96094c24591c4842b047405280ef01e6015437186e706c6085415e83610fae0b047388075245a4ad47a692f1005600b401880331bea3ae47a3808724d211d49768f4b04a6122c8e18066a5e303cc73880b702ee03bc0ba811d014a015437586e50dc61ba4030874310c21dc407b84ef0b92169295ad22d01e639c405b817701de05d408e80a500aa1b9437192b900c21d0c430877101ee13bc2d285a725694ae6015802d006637d49428f46a56b029402a806125431d1c429928f8f1605fa47dc6e7031a064c47d522d8806109c7a6922d08423d1a916c0f31ce202dc03a811d014a015491680f70ee221843a7878702fe169c25b846108f64a3c6fa528588f6021a916c4ef09f63d24913c38f07f13b360528ec180aa019a70bc6e50dc61e043bf885310c61dd43c480f7186705fc54fc4ef0b4e16923ebc3630dce1b8c10a82bd06c23b6c19b833d0dc61b9c4fc4215823a029407780f300aa07847318075259e1dc43bb886110861d0c3b0821501361f5c757889f8062017a3ebc0a500aa017c015802d1bda49a40428ed304824a82394c02d00f9085637286950d221a2437192851d7a3bbc774865f02e60b8c76d9305121a112477291610c3d078608e80a501e6227c10a8e6903c2398496c87291cc9078608e80a501e60154371818f23c6) (ReplayFast.packedGroup 6 0x15403a809b0ebe214c3cb875b10c21eac37486ed02de058c1be81dd057a301c37f8b9916323a842a58770980f1b9c77b8f13044e08b41374b998dfe2c641b288af0ee12c6603a849d0dca1b8c64692d7115f152c78d48ad8dd21bb415f816f02c60df424e80f30dc6398c7388e5f1cd21bfc1b288af25ad0d2615f816f02c61ca424e80f300ee0d247318e711cbe39a41b292d68e53127432780f300aa1b9439482131cc622b49098e652516026c31d916108be1d7c9318e7707060e444298e750fea4bda456c0f300aa1b9c11592df004e06346f38073005a026c2c3875b0bea18044308e7706cf1d0c1b34729893a193c02a807501361d7c42987f506921f543ad88610e9e0afc0b786e716321bfc456854b1e02089c96f822d0e5237fa58cc0750dce3bdc11392df045a1ca46fa4a8d8c360ffa456c6e50dc629523ebc6e50dc63bdc78086ff0a9635ca3eac0550dca1b9c220845f004e0e0c1c8822b1df63b3c3eb929286931274327805500ea026c3af88530f2e1d7443187ff0f421d6c430874f057e05bc37286910d120d248b0845b08be188c23087d50722127c91e8a8d115a4a42546c0751dbe37b4019807e915b0154300923e8faf180497b47d58dca0afc0b78163093a015403a809b0eba218c3d087ff0692117c1c191610ebe214c3fa87d51d123a8c74e8411246d1f5610a82bf02c61ba437585c50dca05bc24e805500ea026c3ae88630f421ffc1a4845b08c245843ad886110021d3c37186e70faa1bfc1838c53189216b494886011dcd1f567a68f490b5a1044252434980ea12743ea8edb11f63d2c2a5863b06911f5637186e70dfe0c1c31a8c56868f1b9437383471d2d1e7e31d8c408c9f0afc0b1816f042a03cc37286e7014a029c04e80a91cbe3a5c7538ead1d1e37a475192df247a3a2c1a3cea1060e18ec2a58c40857f08540f080f300aa1b9c7198e3d1cae01d41a392f3057e38fc11580270c9e3974130879f0b0e029c04e92f51c851e7e34486930bea1804728850b0801193e0f080f31c66085472b86e7057e38fc71e822725e60d1c03a80550dc6197c2fa838b0b0e094c13c8e428b0f47340ef42bf83c2085472b92f31c7a0d1c0798e3300ea01543718259057e397432f85f503be1e6c412876301360e2e05380a91c86199472a42bf83c238f412c82151cae4bcc1a380f31c6601d402a86e50dc60afc729854b0c7635dc37f8e4b02ca38dc052809b0eba218c3d087ff0693086c3248450857f0d1c0798e3300ea0154372916108b6117c7288461004a00841c183910c02393c019840b07d21fc43f987f510c2218c42987e70e5a1d7c1d7801b0136136405a80a51c1e38dc723813901c908560f081711c7a0d1c0798e3300ea05cc725825f02ce38dc05286950d120b8c02a86e50d221b8c10a8365121a1dc472182bf1cba197c2fa866503be187c72a879b22c2209472987630916026a15fc34701e638cc03a825f014a015415f879b104a1d8c3a5809b0892124424d92971ca50afe12f81df0bf6396a10ac1e102e238f41a380f31c6601d40b98e4b04be059c71b80a50d2a1a2417180550dca1b8c10a81df0bea0d2432f8e431cba180472891611ca6125c04d875b0eba2184431874f0f420afc71f83070c76087a1a4c34701e638cc03a8e37014a392c02a86ed0dd209941be8a8d256a397432792d6868f1b9c0c68193045638fa10ac05503c205c40b98e4b01e638cc71e81671c6e029410a825f0f2621843d5834704e64bb21a3c17103c2059c71b80a501e638cc03a8e3d02e6392c12f80550f3620943b1809b0f2e214c3ea87a30eae1b9434886890dc60afc71f8193060e0d2410f86511cba197c332861f1caa45842458e52857f03cc0b88e3300ea059c71b80a50dce089c96f822d0e52379210ac07504be1b9437392410f361e4c3cb882510c2214c3b187ab0faa026c1a383071c7e08ac1138027045a117c1358e531c86125c24592fa83c31a5434480ef03c2085415f838b066a0b0417188ad1632161c04e8c0705820cd407780f302ea2e6405b82c104be0154373879f060e0d2c0ee818d031e08ac9738eb124d237ba1a5c6e50f361e5c41288530ef21f5407e834b0afa160c3aa818717a5161e16088ad016e01d412f833501de03cc02a8c0702ea2e643eb818f03ba1e6c3cb882510a61d8c3bc87d5013603f42c3834a9cff1b9424b849b26052e6619a80f30dce05d479d8f2106e6473c5b84b1983c2085415f838b058203bc34a8689066a0b8c456825f00aa029c3958b19180e2e647c74c078582301c4564b9980ea097c37286e30dce2e64782830716f62e1c9418b8297331b94373822b044e009c116845f238a125c7be4b1980aa097c16080a70e5622b403a80f317321e7c58c86ff093a4bfa58cc6e723924b9411682268e571b8c32f85f50e56078a456c25f01e62e44456879b0f261e5c412886110a61d8c3a587ab0faa0d2c37f8e81163239a40538272963303cc02a86651cf639fc054848f0852026c00180628faf1e7c18392e70fae0dcc4e647d79de64b6475b479f8dca1b9c3eb8b7a871703cc58c8e7103c23a5c10a88fb01de0b0c93a82bf00aa48ec795879f07163d5c98392ed014e4ad2983c6e30cbe1b9434886890dce187c8b08f4b0a962ff46458279044e2a9c10b8ef6871703cc738807511f6)))) (q (q (ReplayFast.packedGroup 6 0x1cec73b8f711dfe3dd424a83071ed6116c939923d222a12c4118824b1eb6108c54a473b8dd219c40f091b501e61bb437286e70932124c5c88f051f1a3df4183841708b648f42588e0504961cea3a3c72f04aa1ba437191db03c219c432f86150bea00ac07991b524261bb437286e71cbe3a2c7558e9d060e105c39984931d42116c91e84b1049637a439dc23115291cce02a87328e5f476c0f086e30cbe18542fa802b01e646d4909805505861cbc7458e971d563a74753825102de105c24c8e37013613fc970472f80560b0c8ed81e10dc6197c30a85f501e646d4909805502c6059472583491eaa3d247a8841709fe126439d83ec8c9f125c327472980aa1b947be916108be3dc41c183910e51193e3728e7f093a126c0b388ac857f45847be402b8dd200ac3354215a49e3de42498f8080cf3d440b88e4a80570afc07981e1236a484c02a86e30dd2197c30a86710c9e08b43978251045e08c4033821502e63e34702802b247a1d0c7be886125de4972033c1e100ce05c476481f31e750856327872f046208b437481e10ce21b8c32f861501e646d490980550e8e00ac7ba82151c12124c91e8f7e8e8f193c397823104a21ba40f086710dc6197c0bb80f3236a484c02a87430e8e2184429875b0f5e026c9899301092637d43d6d23d1e95019e08e8e3b03e6391a015c05500ce480c02f84171eb600ac9558dfc8e5f0784371865f0c2a0afc8da805d1e0a05cc0b883491dee38fc98092f92539193e37481e10ce21b8c32f8615057e03cc8da921300aa1bb4397824b247a193c7828eff1e0205cc24983492461193e37481e10ce21bb48da872f049648f4371865f0c2a0afc079921300aa094458581730c9e1eb41b28e771cf2124c8e24b0b83c21b8c32f861501e646d490980551ee23df424992308f5b094437481e10ce21bb48da872f049648f4371865f0c2a0afc0bb80f32426015437286e706fa193c1b28307238a09c45fe8c030f5e1eb4224885310c63dfc7b587470f42105c10c800700c51cbe0f086e30cbe0afc0bb91b50dda1ba437380af06fa0d24327836515262abc1a081eb1505193e0f086e30cbe185402a8f511eaa3d240b884171c9609bc08e87b300ce20943a542d186ca0c1c54942bf83c246d437686e50dc61ba415f848f093a125424c91bd2526197c30a86711ed63dd422d923d222a49cc258824b1eb608c421189a0857f1ba433580f303c246d49098055057e0d2404d82d10eb621843d5930116150d268f682551ded0b4604d92310eb621843d593011dee08bc75c42bf83c21b8c32f861501e646d49098055057e0b441b1834904a249fa1a4c1e105a20d8c0b791b500aa017471f922b023a1cbc94e42bf83c21b8c0b78177236a1bb437486e707020d8415e82bf04a23bca15fc0f303c246d4909805501361d6c3af886110a61d0c3fa8775242e04749678e6c842b46d4784825101361d6c43087ab260209cc7aa836305a23cfa0f0c0f300aa085415f816f02c6193c0f08e631d123b6c7748ebd00ea029404d875b10c21eac1a493011da50d2615f816303c23a2405280f31cc601d43278055042a3ba475e809b0eb6218440083490cca3bac77388fb8b5a10a425541e18c9e1b8c1a4865f0bea0afc0b1821501e6015437381e111f639f47538075014a32347078f2106ca4ad40c6819318a5383e371865f0dca1a4434486650c3e3e0c8b0848b1ef9323604d875f10a61e5c3738587247e4c32629c22b1e0923ee32786e30692197c2fa82bf02c603cc02a86e50dce23ec72f80a5180e31241158027031a117c2c380791cf131269098e650326161a603c6e5092a126491448fb8c9e1b8c1a4865f0bea0afc0b180550dca01d447d8b191732161c24a849926052e6605380a91d1e19947514b198dce06340c992b891f701d40f0864f0dc60d2432f85f500aa1b9434886890dce029430f83e322c223ec0c68015032608ac94984950a96026c3ae88630efe054247dc58703be123c24a87931ef6218433287ab26023c6a3cac09b06ca49f20f0c64f0dc60d2432f85f5057e058c0b7821503c201543ca8e9711f63d4403a80a50b0e1f56372849509323d2c8b08f488c9f0afc0b786e70c9e097c982464f857e05bc3738edb04b6095476792c11da50d2615f816f06920d9e1b3826104c63b6a1b3ceef04be3d5a1a4c64f057e058c0b7821501e6015437686e50dd21b9c1a48eef1d023d5c7c791bd00ea026c3af88530f2e0d9c785822b004e063422f8f810a96077415e8771259a1d521b3c0f31d0201d402a91bd01361d74431877f0dca0c1c0a78153002e00142a58f8122c2116c22f8f7908c20e4492a8f691c16102c91e91ef1f110d2632782bf02de085407986e506923ba47a88e7d06ce3c1418387d5092e126c456d22f1ef91f561b38f05032603cc73e807500aa1b9404d875d0ebe218c42987a10fea087c31d8f7d22c2117c7b8838307221804394d2f71ec90d9e0798e7d00ea015437286e70456009c0c6819708be3b247be8031092e161c04d85f50c021d6c7b8886106cd0d2632782bf02c605bc02a86ed0dca1b8c374849d0e520df41a488ad00ea026c3af88530fea1f5458c8e891db63b9476986ff17312c6658c86e90dda05bc0b1837d0dca1b8c373818d031e23ec11592e70dfe3a2c7808b9986ca152c6464b19893a) (q (ReplayFast.packedGroup 6 0x5dc0b28167164e3bdc7ab8ec71c96144427f8f4b0c76152c6a547479e12163c394833f01e607848da921300aa30cc3a3809b1e4e0f8c37286890dc61a4c28881751d7a2b8a3a3cf090b1e00ac07981e1236a484c3ae88630efe054405b87471c9530ce784858f0e520cfc07981e1236a484c02a814d1866026c3bb8f2782e63bee77b825d1ead1dde0f091b501e60154372817515c609747458e3f1e0a13fc2a58b0b1e021ddc22f884307060e443fb83e708163bea619c58f0dca1b8c3ad875f10c2214c3c387750e6615dc0b982c300cf019c08e8c3316151cce3af88530eea1d6c43087871e1200ac0f080f300aa1b8c373817523f63a4c3998e4f823a05f490092ce8e673c243728e570a96394c22f87330722393a784c58f0e520cfc07981e1236a484c02a80ef02de019c77b8f5704ba026c3ae88630ffe3b1c9198f4a9d8f03cc0f091b524261ca402a858f067e3d5c77b825d01361b9422f873307223d1a75ec25d1c7e3c1427f8d4b0ca6353a045c6eb0dca02140458021009a117c240458f867e163c758c6e90cd139fe04d875b10c21d0c0314e75867e03cc3728dfd08be1ccc1c88e749c67118422d4b0b80aa047407b458f81e607848da92130e52015419f8b9101361d8442188230ebe214c3ba875b10c21e1c5858dfd1c66163c7854e33867e2c2c6fe830703c200ac71984171cb707dc79f4e3381e607848da92130e52015419f8b9101361d74431877f0eb621843a18063000a053a704c6930aee1a241f185110dca1b8c3738c431872152c27f8e529bfb07848da80f31bf3084c9458e8088a718ec229458f9e02163c6fc4c8d81e607848da8e6500aa32326fcc1e1236a3a2c0798e6500aa304c7828c8d82e238fc08e92cf245a0cdc0be4c138dca1b8c37f854b14a9163e0b181671c7e3c1427f86ff0a96163a5c8c25b25352c2e394833f01e607848da921300aa1b9422d846d247a11845858f0b1df6098c399809a96171ca407981e1236a484c02a825b01361ccc6fc802d24a91cce3ad88610e860154019840b00c51ca619f81e1236a03cc02a849b09323a047858ae31f1e3d5c0b38171060e3ab472e8343823a48b219fc3e3005607848da80f300ba1bac34086e50d221b9c332833f0932124c2468f831e0639ec7c38f7b02e6105c22d845f1e9a0e4418384390bda3d842448c130bce49a4763433f80561b8c332865f0bea078407991b5242601543728343067e3c247c3825b0822026c585875f094e214c23087f508b60fa41c48f7e867f0d0c01586e30cca197c2fa80f303c246d490980550dca105c58587330e520cfc1f683e909fe0e0c1c4845f1ca6058c750433fa4261b9437186e70fea1fdc42988430ebe1ddc04d825b1d1639947818163094e38fc23080b709fe116c07e8f01068a0cfc2a58c428e5301540f091b501e6484c371865f0bea0d0c20b8b0b005619945c881671e0a1ca47c14b918e6601540f091b501e6484c371865f0bea0d0c20b8b0b005619947458ea30e53096c255809b0b4e1d943fd87288e6701540f091b501e6484c371865f0bea0d0c20b8b0b0dca2e4439984ab0b4e1ca43fa87f710a6210c3af87770136096c7328f0502e2169471f84ef023a314e05b80f68e53015437286e307da0fa427783890b4a1ca2399c417068600ac37186650cbe17d407981e1236a484c3994b9180aa07848da80f324261b8c32f85f50686105c585802b0cca228c399cf0304b61cca585c6e5100a202442987d90fea1d941f4809b07060e2412d845f1e011fc62d69126868700ac0f080f3068639c48fd8e6c868700ac37186650cbe17d43f88f551f0e05940b7817308223aac72d83431f191fc601586e30cca197c2fa8055082e2c2c5938b911d2e3d340b18e4b016e13fc1f687f10fee218442188010eee12ac07b85a7022a3cac1b9818a972300ac0f091fb02ca3a4a593c2c324e92c2e20b802b0dc6199432f85f500aa1b94585857702e6019c7a6811d016e2c9c1f487f10fee218442188010eee12ac54f80f6964f00249784b0b805607845858f5123f63cea585c41700561b8c332865f0bea0154593816f16160d0e05b8342964f1b947a685ad0956201442987f507d20e0c1c48b26961705dc01581e101e605d43a3d1fb1c8d113e94388048687015408e844e8057078407980550dc600ac73483431e2605940b7817323b63a3c7218f210cbe1cec08e80b70bea3c9478c84170932113e27f80f722920fb21a1c1e1236a00ac77880f31cd21b9437486e7060e0d0c91a8f270e7619c47928f19082e124c78d845b0962279a1a1c1e1236a00ac778825b01e639a4183921300aa1b9404d875d10c61dfc3d087ff06863c648b08f1b0e5e1cec793863b043b0874324844e8e771b8c96e472f84b60c1c00b801902aa112c10f434381e607848da921300563bc412d805501361d7c42987f50dca3c9420b834307d20e0c1c492e286871b8c2fa85f906850fbe27f86ff187100ae07981e1236a484c02a86e50dc61ba401591db0cbe17d430a8671093e1cbc12a874702c6059c39d809b0ebe214c3fa8b0b17223e3472d923909fe3dfc1f7838308bd2e4620b8732961703cc0f091b52426095402a809b0eba218c3bf8e771ee23bfc7288307016e0554918854b046249cc7b5473b8dd219c424f81e1236a03cc37686e50dce) (ReplayFast.packedGroup 6 0x114e7c784ff1cb91146349868907c614443728f511c963d5c7a68df509fe48f43bb8d4a87171a4c34483e30a221b943718ef71c7e3c1478584ff0dfe353a0a9c2bf0d26019c0b3868902c60f8c2888165005602a404e80a703c246d4161834707160c1c1f784450a96054c79043ef88a20fbc702923d1f050fbe37186e707dd1146705923d1f1111167c08f7d0dfe38220a9c1e1236a00ac04e80a900ce059c161816507160c1c0b18347016e0afc04880f324260e242a58f8f0c76054c0f88ec887173d447a68df50a961eb21a3ce331bca48f472a42c39e0a37bc781854b247a3c0215fc69300ce059c344816307c614440b2802b0152029c0f091b50dca1b9c1c582bf0586111433292db068e3c82222c6e50dce3d347c18307068f13fc61842c383c246d401580a701520afc033816702ca02741a18f4d060e0b0a1a1c6651be23c8491e88ae8587019c0b1802b07161a4c0b3868907c61444054809d00ba1b943738f831c063e1c2a584ff082e3dec606845b08ea10e215fcef10cca3c0a033c02b014e02940f08e8f00ce47ec74940678056029404e8de901523a8c91e8ea103c246d474580671d5a18ec37286e71d2e0afc183838718823a6c222847b183d0afe01580a5013a37a40548ea3247a3a840f091b51d16019c756863b014e3a3c04880f324263a5c1a383071d4e05c471b80b702a607c4742415380aa00c40c88d93043d019e01580a5173100ae0f080f30dca0b0c0158e7722c21cec6fe402b858600ac07981e1236a484c02a806702a6058c0b2816717220afc04d875d10c61dfc3d087ff0b161cec372858b22c21ca41a1872f016e05541838f4b0c76114c22880190c92086a1a1ce5d06863d5a394c6e50dc63bdc9498f051e161bfc3198d768b17394477f8f49068702dc183815482a7019c16180f303c246d490980550dca1b8c373858b02e605c45c887291c2e45843a381530efe218c3ae809b1cea4abc1838c4318820d0c3288eac82a705440a980b7060e392a3a3c1e1058605cc5c880f3236a484c02a8c33191a026a397ce4b1ca61cbc229472983c2162c39d8e168b1707848da858b0e520b0c5c88ae304ba00ac8fd8ef28b171ca40f0802b05860afc03380f3236a484c02a809b0b1647ec0b78ae301e607848da921300aa026c3ae88630ffe019c37287470eca458447d8017016e114c72948fb8eca1d1c74986e522c203cc0f091b52426015404d875f10a61dd43ae88630ffe1d6c430874300ce391c585811d09de23ec2298f3291f701541c1800907f2100c030476585863cc23a3c1e1236a3bca2c5c75d10c61ffc3bf92130dca054c0a880170b160c1c7a48f5722c2114c7a5458b8ec2210c4118ef71d163c1478586ff0b56162a394c1e100560b0c15f80f3236a484c02a872911f620240b787d91722193e3b2809a80cf0b0c01580f303c246d490980550dca019c0b281670b1e2e4419f82bf01361d74431877f0f421ffc327874722c21ccc1838ebd1efa1bfc31a91289d7b0c1c10ec63b0e5e0872719ce570a96394a399cf8f0a961cca3a3c1f71e61193e07981e1236a484c161806702ca2e4402a802b02ce0afc04d875b10c22004372873b0cca3dd47b88f6f0852152c2538e331ed5019e16181e10dca1d1c0b981711722019c75e8e1722c21cec95783071cea0d0c3274e759cba125c729434380aa0d0a70bc17102e60b0c07981e1236a484c02a8e9d1ca239d405b811d1c2d3af68da8eff0e7630ca5c8cb9104b609747a4873b1ead2e468da8ef71dfe1cec5c840678e8e05c40b982c301e607848da921300aa1b9404d875d10c61dfc3d08e7522c21cec6468067029e005405b821f242a3972033c747191a1d7c42987750eb621843c381730aee1b94371814d060e019c74b4c8d8ebe214c3ba875b10c21e1c0b981e1236a3bdc6468e8a9ceb394477f8f49016e4b52327c64f1d59396e27783f89c9f214c3984c33a526125c7854b2797223bea3a3c2c3005603cc0f091b52426015437186e7067e0afc3a3817511f62b8c12e809b0eb61d7c43088530f0e1dd45938e571c9e3a9a593c1e1236a0b0c19f80f30e8e05d447d8ae304ba00ac15f92130dca152c61991611d422c9c7294c33858603cc0f091b524263a747288b27823a47aa47dc02b03c203cc0ba91fb05861cec798474783c200ac16182bf236a0cfc079921300aa1b940b7858f060e096c04d875b0eba218443188010efe1e84394814f000a005410f87471ee23e3c8b092948e8f03cc0f091b52426015404d8763104a21143ad88610e860b0c01586810d221b8c373854b0e661bfc0f88e5b00c617bc32d8627189d0afe372874726123dc497782be8e8f1cec3328f71091e3dba399c6e523751ca6161802b03c21cec3328f711d3a3dd447d8f6e8b1f1b947a48f5122c2152c7a5433fa526152c78242c381e607848da921300aa0cfc39482c31d02399473a825d01350b0e2c7833f03c246d437286e7164e1d1c1618c410e6605cc77b8f571d8e1dde31d8f4a8e671b9459387470dce0b0c62086e318863c2419f83e301e61a44344817515c6193430c8c3e85872c9c3a38f090b1e0154399817305860d0c7254733964e3c24394833f01e607848da921300aa05d45718733013609743bb80b71c7d1cce3998b279e12163c19f83e303c246d437286890d26))) (q (ReplayFast.packedGroup 6 0x1d437186650cbe17d419f8ee51efe016412f84451ca602dc16089dd060e064c0f2879b104a1e140a749dd8dce4b0478048ad858202dc12f80590dca1b8c373830703262dec5c381e50b06364c3cd44459ef60f8c0b181711d423c247be88ad01361d6c4308801084a228a19fc6e725821a54344833f05c61994222808b84f2022a3ebc0590582352a222c6eb0dce1214222830708a627741608ee70fae37b24eec6e71caa1f5c6f244459e063b3c6f78e3f08ca0b044e8433f8dce4b040b8866502c608541f180751c2e111419f83070b162b8c774819313b92b8e0b186ed0dd2152c3aa8a6d84060dea4eec05902e2058c371865f0bea19947078ea71e323e0a19fc6e90dd6171437286e30dce3c0c745833f1e0a16b45e98d6d068230ea3ebc46513d1162e37486eb0b8a00ac37286e7224a375c6e98dab0b5a30ea229c6e50dce2e0c5bd844716e911160b886650dd21bac0b185c50d2a1a2408882db040600ac8928dd71b6e0c1c6184215842a0fbe0158c3e842b1a2495286910c461a5437186e7042a3b947c0926717024a947c092670d121a4431186e302e23df437f8a6c842b4a941b386890d22188c10a924300ea1a543738b9705c60fbc0b38453088a084496c92df044e08ac116818d0b161f5c7718e3d1d12307c7578389016e00dc04f801b1c9e01f23ebc2c11ca238dc6f28601013e161a2c5c9dd24c249dc4ee44458d121a4431186e715c611147718ecf1dd60c1c31d858a88a71a2434886231dde39747bc82c11f2217f44ee43ef8d2a1a245cb82e3254a1b9c1f787d708a6089a5cbc689254a1bb434a86e902c605c46b9820305b60dec75e875497030b8c72982c117022fb418383391e0232345cb4445858211141838e3e95c71b9c6fe830715c52e460158db7060e2e423ebc7d71e09114e2298e331ead114e34486910c461b942298eef1dc63ba4775854b0bf22f52229c6930d1214443728beb17aa2f1c93b84531ef12fae2a58f8f24ee2faa6b9c6890d22188c01586e50dc636cc6ef8dcb224a35cc6eb4f5784ee1d52727ce4f0ea53d3692980809b2720943bc80fc8f3f38cc3cf87551b260dcc7a14e338a9638cc1608ee8987f30fc6e149e593960cf44f244458dce0b047288e5d1cee11125c8c02b0dce36cc6d28b911bbd3d2637286e31e0a0cfc73ac6ff17b137f678586910d123bfc3118e7517d718cc5f54c3f84063caa228c6950d120b8c01586e50dce36cc6d28dc3224a37f21f7c3070dc61b9c1f7863b18ae1bfc22843ef8d121a443118f791f1e152c37286e7060e364c1f78c3e9e4f080c16d4f19815a161a784cf7b015a3a8277dc02b1b5602b46e947d79e161a443448eff0c4639d43eb4e179c2e096c12c8eda9c2f385c77b4ec780561d5489282031e663af62a58f3a9d5b086400a819302aa3b942a58ee88edb210c3b64ea386ca05f273bce771cb93a7625a8670869347b41a48ef09caf1a2434883e30c463c1473a8e569cef18ec71f4e759e1618047674e578dc63c2c7678e3f0dfe0b045f64e4b8d2a1a240f781f705b9385e12f8ece9c1747c43a143ef87de3bba704c36517f9380e1188a988eab1dc43aa4dff86ca1d526fec30705822dea6fac2271ded35ce37f86011ae5364e37286e30dce0c1c37f8c428f3f1b943738f711e0a3e3c8b083070f3e3df26a7d2bf030130c637286e30dce310c61d857d1861352e90d809a991b09ec11347ff8fe6218c3ff48ad8dca123c24588ac9867015404d875b10c21d0c03180070b0d307e76792df1bd9303604d921d01ed2e6640084aa97230b04571c63b170508763bf87a10ffe087247dc41d094922be19a86ed0dd21b9c78c81671d3a0df43d6c36518051dde25986708b1f01d42c7421d860e096c03a821c8ecb0d944fd47478582478a397c72f00ce3bfa397c3e30926019c780472984aa097c769458f816e0b04940458b8bf23142228cee91f1e1a4434486e71ee2188c222c60118a10fbe2fe8f9087172b8c7ab4347805a020216bc6e90ce10b466ff824b057f08c416841e185ae187a0a9c6e70456009c079c6e508bd019e34886890dc646d4951402b81e600ac053809d0152019c7348de71cf648f43328dfc80cf00ac054809d014e078437286e700ce05940b3815324e60afc1a383ef07163d447be8f8f060e1e7a1c5c3ef057e00ac04e80a902a649cc03381650dca1b8c37384451882310c1c586ff0eed0e2e15f86e70dca11140f0802b014e02a40a9834700ce058c72e838b09f230c2222c3ef03c200ac05380a902a60d1c15f809d24e6019c0b3816502c61b943448693060e392c7ab8f4b0c76142c93543ef83c200ac05380a902a60d1c15f806702ce05940b191b50dca1b8c77b8e3f1e0a3c2c37f838b09f2353a1c5c06702ce058c34486930a150d1e39d8f190cca3dba15fc02b013a02a40a9927300ce059c0b28163014e07848da86890dc61b9c349858f067e0d1c18382bf0e660e2c7be86ff0a1613e461c438b82a6019c0b381e10056029c04e80a9057e1ccc8da833f02ca163c1838163068e1a5434486e70d2618ec8908121125a060c0c28c03188e243428e82dd05ea315215fc73b06863dba0a9c06702ce05940b1802b015202740f091b50dca1a2437186e70d260f8c28882bf02a60e2c2288307188230c462184530c761bfc22283ef1cad) (q (ReplayFast.packedGroup 6 0x22c07c91da843f01640ef42198dda1b9c8fa8226842b00ac3738ddf1b6e36ac31d83070f5903e604582150dce08ac07c818d004e1ca434a86910d121b8c374869302c6059c32f82e30bea0864338861f0a16074a10cc16702c600ac6d991251bae369402c877103be02dc160834a81f30854373822b031a022c07c82191dc903e637486ed01160df410a86e7044e08ac0cb824f031a009c00f822d0e521a4434486e30cbe17d410f817101f20afc338861f0862074c03884ef0b32045425b847b04da3a247758edf06ca107c4fd426d80b2077c3cd8793104a21843bc87ab04da0d946298e36857f00ac6d98dab24e201641b292b481f317d40c68027003e1ca401586910d121ba46dd8ed31c864bb402c80b703ca19c430f879b0862074c412807109de1de408a80f8843f1ba4376837d004e007c39480750d221a240ba82bf043e19c430f843103a6041c038421f8056375c24a821e857f009c01586910d121ba46dd8f210a9619c430f87550222074a10fc02b1b6636ac938805906ca471210ac08b0d2a1a24371865f0bea08547728f01043e058c0b382e31ca622b47be421f9e02064c10cc0591e363a841b280ab25690856371865f01161a5434886890dd21b9c349821502c6059c1718219043e0c1c22880410ce2187c21891990a1601c40c181850eaa38cc5c2910316f1087e0b381630bea1ca47678f051c7e01642a580b705821dc41a581e28433022c10c879f08a21e841f742198dda092c34a868905c600ac3728db71de23b3c7828e3f0a960b043998a89040237aa10ac6e30cbe17d4045872900ea1bb434a86910d121ba4373837d042a05c417187550432087c18382bf008219c430f843100e2045422283671d12497c71e83652602015c60187b30892472a1b3c30700ea01640c9923f0f2e214c3d18366888b1ca47698e4325da016491f91e5259d0afe01586e71b6636ec6d58da506ca0b045b8421f82e2111210cc6e90dda022c1be86950d121b8c32f821502e20b8c3aa85f50e5201d4373824b088a0c1c3bf82191d120afc6f6421980b248fc0c980590f361e5c41288530ec61e8c10f8219089208c492c809a8eff1a5434482e30dce3b4c97689ca888b1ca47788ecf1d1638fc02c836501560b0439542c38dda092c0158db70efe36ea10ac6e90dda022c1be8445121a08541838671058627bc774854b13b9085637486ed01160df476782c304290b467808f1b0dda1b9c168479f860e022c39480750dda1b94373824b14da1e7c11880a11532225454d854b08923ba404d81930f4d29b601586e50dce44947018d9c8f430c1c372816700561bb437386931b763c842a58733027a08041238eb3153208cc6f88041011246fc03891170f8e387c78b84dd18491dfe01586e71b560afc6ce47618ec2026a161c0590dd21bb4045837d0e5201d43738445121a0b0c18389ef13ba152c75383650156300c224809b0eba218c3bf87a11d5a08bc76482011e75277602086e90dda0df434086e50d2a1a4434486e70e661d545fe82e306ca04d488b82010be23a6c74289dd1d5527be02086810dca1a5434886890dce3c842a587330eaa0b8c09a911704023c5c2f88eb31e4a27762f38c3c8587010403d86e90dda0df424f872900ea1a543448ef11d163c1416180ab1bfe1254399809b057a0b8c3af813510a601c43cb8431253d243637686e70496243418389dd13de152c75382bf1c0927be37286e717fa2a641b282311bd1277637286e71e42152c4f7490d8dca3bc47458f0506ca152c501444580561b943738db71b7636ac89283071c110fbe37686eb0dca1b9c125848507de0c1c3cf84451e3a3e0c118854b15311e7e376824b0dca1b9c6f88e050a962a646f582010e671bb434a86890dd20b6c1bc8754888b1b943738465152e306c118854b1e410fbe376824b0dca1a5434486e30dce3bc46f78f051e06152c2328ac9183634146f5834104020b6c5d8436784320cfe1169250842b1ba437585c50dca3bc47458f051e060d942a585ad1911022e37382151ce2022c9608df88117398c12f80591cf201e437186e70cca197c73d85f50916022c96f822b1bce063419f408b9cf2199473d848b0dc6197c2fa8e6306ce028c0458de686cf097c02c8c48842b08541f7408b8cca022a19fc0a30b0d085610a802b1b9e080c7994215867e0d9c10a86950d221a24373844505c61ccc0b3879f25b24b7c1158027121a277403a802b0dca36cc6d28ddf1b5636bc6ce80590582125c01b809f13be495422389d6921b0cfc758479f8e66059c222833f0d2a1a241718b910dda1ba4373879f060e2a3431d890d14da300a546c6e71dde397416089ca8f3f3c2c7678e3f058218cc4ef47338d2a1a2422282e3067e08541f186910dce05d4399822b004e3ac43cf89dd8c3644623cfc02b0dca1b8c6d98da51bbe44946eb82c11ce91cce39983070f3e2b8a399cf0b1d9e38fc1608f48888b0cfc10a83e30dce05c422287850862277400f822b0e652776348868900e2041c54647338dca1b9c4ee830713de1b9c399863b13e92b8e37286e717062dec31d873293bb3c2c6098f048f0b00ac6ef8c131bad11160b88163067e1bb437484450f0a080c1bd8ec68f0b1a543448f26888b1ba437585c500561b943718ddf224a375c6e98dab0dfe16b46b6433f842a) (ReplayFast.packedGroup 6 0x1bb41bc87550892026c8da81f5069208641a48f0f1d26015c05583652422471210cc07902d238dc721845106ca0d0a04dc08b02961a543448169043a0b7410986e903be1bb41bc8755089201e43738227057e1ca410c82c31e1e0cfc74991f30dce02ac1b291c501362dc43af821710a6386c3ba82d6867f4adc04542c382d238dc72180ab25f9087604581610116077c10e802b1b9e07ec77282011d8a063c7a5872902d2394c02b82c103ba1e4c43087ab0d2a1a241718f1b0296084c37686e90dce0df475080ab06ca2dc41358217045a475c780421d867e07ec100816102d2089c03c86e304323b6c74b8f131eaa3ae412980ab031e05b47a887d50b0e17d42fd865f0715086637486ed06fa05a411386950d120b8c19f80790296084c39487550892112c223845104323a2474282c116324c3c3cd88250e6e389c05982c284331ca40b4822704324adc22980ab06ca087210cc3670432162c1b28deb2389162e6f88eb31de208cc01b8f4c88a7089c7698e1f1d664bb40c791e705ad11460b48e371c8638ec0558365238a08b411791d71c7d0cfe01586ed0dd2370c6dd816104aa0df419f4343a36a016c4558e510e7639da19fc07902d200ac6dd92711b4a36ac02b8365256e3684059811702da375c24a809b0eb61d7c43088530f0e1dd40c080f501ee0af42bc875485af02cc08b80f483bf00ac0ef81f703f236fa168c02507bd0b0e01d801a83bf022c0b081de857f0afc723426d805636fa0efc02b187e4a6434086e9011605a434a868905c6077c10182d10dda07fc159837b05860b5c0a1826c85af1a24348861b067e052c10981690d2602f40b6834300de142c1ff82d7244a3d0a1a1c6eb0d021a4c1a584e501d109b619f814b042605a4344869300e210c42868f330dca1b8c13684af0b4a0b5c31d8f42867f1b943738ca285af395c77f426d8eaa39dc223826d05823b3c31d8eee85a3022c0b486950d120b8c0ef8665040607fc13c91d705871bb4374837b011605a434a868905c6385c79986910d2a069c3aa8169044e052c10986eb00f2112422584471de6391c15f826d090a120495b80411dae064c8e3879b104a1d8c39b82c3022a01c41db80290162006c1688e1300763a12168d2bd1e6d0b0e3b18779013603d40598e13015a38b215fc2c11dad09b61368b8a844f015c02c8e3c83bf052c109816900561b943718db31b9e36ac6d2805904be01e416080f91bbe125c31d8db723ae4b6496f822d1b5e367404f80371e9a111c0b68bd90dfe375a07cc07900b200ac37386651ba63bec245809b0ebe214c3cb80f903ca06340c9822b1b6d03e637188be811700ac04580f91b4e07ec73640f9811600ac0ef80f9011646d437682bf0586089c0fd81f5048e3ccc0b383070dca1b9c7878f3b0a962a641178eb6844f0b0c18382bf01f2022c8da802b05a2089c0f98dbe844f00ac6dd86ed0dca1b9c6d78247044d0b4601591348587022c8da802b1b6e07ec77942bf811607e401581f71b7d03e607c808b0056077e6e181fb1e5503e637486ed01f20df404591b50056077c6e78ea105a246d4376925103ea091a0efc0f903be476a10ac1010191077e04580f90dd21bb41be81df236a0d2490986e30e76085432f82bf05860c1c0f581fb03ea1d54123833f0686494416b83671d1e02846f443678156027c6f8434389261124457433f80b63cc216bc09b0eb621843a782d71d6637c401b823300f90b5e6f5923085873bc4745872f1dfe02ac02d8794857f1b8c32f873b0dd21bb41be91b50692484c486807b03d61d542a583431d4e3dc497783650156016c10ec33f2389085607c82d683bf46d401586e50dce36dc6dd8dab05860c1c10a83650e76300c5fe82d71b96111c5fb8ddb096211ec5fa84091b8d03e6045802b057e022c01581df06ce03e404591b5242607e410e444587ea143210ed1b5164e00ac34086910dce377c6db84970c760c1c453821d10c61d74420809b1df605c42228dcb0cb2376c2fa8e4b223a06546e385ed1b5e179c6254445892e00ac32c85f91bb50d9e045802b057e022c37180f90cbe17d439d8665236a484c37283671e023dec7848f6b1efe096c02d848d081e026c3ad875f10c2214c40087f509562a7c1f6436781161b8c32f85f50e7619948da921303f200ac6db8efb1ba6372c6ed825b0916016c1c4840f249503e6045802b01f20afe0fc8dc281f3022c01580f903bf07e46e740f9811603e40fc878481f3022c8da866503f200ac6db83070b15022e0ef816703be03e473c80790116476c73882d71cda398c7348e7d180e00ac6d38729027a080473082bf0142379c020807108624a9215fc18f057d077e07c8e6300b239e403c808b1ce21ca473486ed0dd20df472f80ab03be3a0424b879483bf02ac73883651cc6016410981df089237fc15e872a83bf01e405580590f2903e604580f91e96077c8ed816706cd0afe02c82be86cf3d442a58f2b0056370c34086910dce04f410082d706963d1c2f8836700ce08ac21883ef803e01c21b3ceb91e261bb43728ef7048e08bc57785e71ea90d2e023911683bf03e404591db1e563c4c74b80ab1db6094c02c802b1b861b8c37382011d72063c32f85f503be1e4c43087ab04de08b41178df4857f1b8c45f858684db1b8c22983391771089e1178a9881f3))))) (q (q (q (ReplayFast.packedGroup 6 0x17e41f44e03a44203ea6ffd1750fbd21be3c7886e9bfb09dc1c046d985fe1b626fcc1c1056537d62b786fa9be315bc27240ed899e1582073c0ed003a039a6f7c3c522e136ce6d98da69bdb13946f5c69722e137a626487c69bcf1a7c6f343e1872e0fea1ebc3d700420f826f3c71d0df537961c883d89bbf45e434585ee9bb715ac26484e68aab160c2aa4dd7899213aa6e9c339061d373e36782dc9b971c9413e866a9b8f09f407c4dc3879236fe26384e89b770f242764db78e4e16fa6d9c723096a36be0b385be9b5701bc0a44da78e4612d42e44da585020cf416443938d2e17bc8b8805307260f626d0c56f1b3b131c2734d9385160ada6b9c3cf0acd35b63e6917504cd352e367810905b9341619a831e99471b3c084850a991b0f248b84c8b8baa00a2644c6f30cd115462bd855098a701bc21f4c498e4a476261fc7250df530f62ea85d3005130ee264855e98631a8437d4c25896619a260fc32b0df5306e8d9836a982712cc2df4c0783920aca601c28306212ff613b837897db12f42a947f980b21fe492491d3249a004410f449780f2125c3cf4beb8df212025ecc56d0ac92f56026808697a7116c22f8391225d2f1e01980a70846018a5d8c0a108ce00e404045c78082021a2e0c5c70de217025cbc69d228600a42e981d497230b0407a4b87871e14141fc4b83a48a1de25c0c4f901f92d5e01280bf0182100430586110d392c9e2ed869c96330e6c1cc869c95df15c42404ae3a3be087a15fc2c1057e47940ee4ac98cfa0c2a54fc7fd07b12a6e26384e4952f1a2c2294a8d85160aca1b8c3710df529b636387190b2e17b24f7c06113bb4b4403f490d809e02ec157812f01c5199e33386fa91f7027445fc02d00bd22be2a38154915b15cc37d47a38322086c3d181b2803705fc39a801a9157039407680bf0565229e26387c6914716bc2524895870a0f9a434c05307b121960bf807f24ca1e22431c76b0ea521868e080d290b73b0422784a4901b4a1c3b5921f101a0182429c28306152146235807e909f15cc273484b8b5e05fa424c0f7228e006a423c47d010d21161c783d89087009c1ed484184a617ec8ab821e8cfb1e5433e483f89ba034a41dc0f725d6054241cc38f080120de8a181d490631a9434f830290571cbc3da42278f3e089a414c0c10f8d209e2588670904b008c06282b503a9208e9438ec090334a1c02f4817871e0f7240ad2450e952036069851501ed20263cb836a8ffb0e541c9869c8feb017c8f087288fdf1c5489547e98f7e1ed23f2c251045e0644936821a8fc71c7489647a38f221e8a3a8c0a10ea201f2170c11d0e510b6616c868f05c11f6692383e88b0f01642c347d58d5e4aa2284c5090a151f4605488fa8f87123c45147bd84aa4c022c7c25f0b1d1ede03992d28f671a7c8a0434780e60d1a3d6c6e722cd018e02a806280bf015402f406580aa0192030c05500c1053e03a814e83bb01640ee408180e6020210dc0770435054603a815082ab01d40aa43eb80b60faa1f4c05b07d101f6039807c87cf016c1f343ed80b60fb20f2c05903c9078e02c81e281fb015c07e40f780ae03da07dc05701f5113603c844c80ff01cc03f42c38d3e0b0a3d5c85b109d1e9e42d87c28e5b214c39647a590a620da3d0c85310291e4642987908ed7214c3b5479f90c249723cdc8610ff91e5e3f287e28f2b1f943e847938fca1ef23c7c82b10511e36415880c8f0b212441f4783909220c2397c8690e5d1dfe3ec88468efb1f6441d47758fb2209a3b8c7d910311d8e3ec88088ebf1f643f7475d904a21123adc82510711d5642188228e6f210c40b473590861e32395c8630e551cce43187e88e63218c3c7467d90a219f2397c84b0cf9006e39a801a8e5b1cc400d472b8e5a006a394c0b701eb015c07a4713855e013c09c80e28e230134942470f8d7e45e2386c6e3235d1b8634f86e08dbf1a7c36f46dd809e459236cc69f227517be35085ee856f1a9415b42b98d4a0ae2340c6e30e2517ce371870e863f1b9c18f45f18dc61c322f6c6e30e21139e35184e68ac31b942b045638dca158a2b2c6e50ac9157e372855e8b171a842f945678d4217c2276c6a309d913a635184e889cb1a8c27244eb8d4613aa15ac6a505690aee35282ba85671a9415944538d3e1b72192c6e706490c863738320863b1b9c18e44518dca159a04dc4410135112e35f919888931a948a2438b872e0fe2015c02b1b9d0dfe0158dc686ef00ac6dd436d805636da1b3c02b1b550d260158d9c868700ac6e1433f8056376a169c12902fd0b0e36086d884e309540558270857f016416092ce84e30d941384227900212a210ec7a50f05086637886f906f103e61bf86f306ed026e045816b0116026c37186e704fa0d8204dc08b0d121a54953808b02ca01e40b9809b0432080c07c42138962120207cc2bd01f2084c04d808b0dce0db40b9816504ca0cd401586e51b5644946db8c8b18820c241b487dd10ca1edc93782e712fa16145ab40f98136022c0b9816500f203e410cd2d925be475c11682030056369c6d591251b5e367405b8037013e01f40a8874f03bf21843be40f981160594101802b1b6636dc12c863b01f2377a04dc08b05a600ac1018da481170874799809b02c2022a04dc21d1e56022c0ef821d04da01e40a586950d1205a416e82130dd2) (q (ReplayFast.packedGroup 6 0x499c879925d24da498436586cf24d618fc69d8d3518522efc69c9039197949b638686c924d618fc69a8c29177e34e465e86290fa949ae6158d371a8632fc5e0862b0fa9499e3609261a4c218fc68f92638a3632f2930ccbf0a36348a927c6e5249e497e13c91f4a4bb31dc929c63f18f549160ad922d08da05a42ae856d08aa1b9425892530cfe1a2c37d823f0ace497492250398c5240e292ec6c10a4e144c664863f1999496631f89c4a4af271492ac63f1385494e0b4855d0dca48fc922524f8dee46f2923c6650c3549162849236a487281c31f8a0aa48305e4466523f8d3e46f291ec06f028148ee00f822aa4731af42f652378a4e14a42898ccea46b149c2898942a46714744af47d5866e1f52916c2790ce140de2ae856d0dca090423a84710486020c81b922d0dde056c91585670d1646f2740ce810c7948b6372922d0df548be695863f1a5d48b6350922b94b618fc52b522996ba18fc5b05037848240dc2c592259472488631f8a34a1e72d0c31f8b44a10f088401450398c9a3a4a81bd03701d605847275037804605741154e4fa06e16a42d78e4f09ba40e281bd037210e43ca824c5270a522cca81bc4dd209216ac81b521d8a5214ac48750878b56421a412c0bb104900260548008a437133c6514e5380b2394a169c0a505a50afe12f82bea24b02d48925035882a40d276dc6a31db5214605188509cef1c6473b5217806a01f22aac4c10aa93a763918e9ca42b02b43e147bd81561ef23dbc02d0f6d44a601a91289ca3029c7284e79867a464a16bc05705ad0d1e04e83468f5b0c9c3d64e6580ea01e473c807702a63992909c6e50dce057c012845f02d6022a77dc71b1df53b8e38b8ee2908f0124423517d8e2a45f2908c5610d364552901c07500ee300a900c68d22f13bee1aa8efaa3f70f747bd83daa3df1a6430f51ed823a3dfa8f5c69b05bd479e8f08060a3c708bc13851df8b3a03b28edc7190bd9476602780eaa39f2354468852d11c5453e2b784e69f1f453c20a8f8e9c2f00b470b51cd808602ec09680e4a39713242b051c98d3a1ff48e3c5d90051385e04e8e1700bd46f672f822a807f00fc20d85e7076146ee0ca81eea36b08f48d7c04d0109463628c851f0a4a34c28bfc5cd0c4a3e1e7c386d69e17180478551678ae613aa8b2c0ab1819455e4308772a2a313fc07b514588da44548a0cddb07b144ee2118f58a26b15b4242512b84f20212894c09f00fd449e36782e2a24b00d406951218ed61e02431c035013e218a88bd17122071a5c27551018ae6131c27543758e4617121b8c37506e143fe0c781dca19f085c8764fcf9f9e3f4421090ce9f9f10542038fcea1a3104c20f8fe2a1131a5c2b35043884e434281ac421085643c2818c25924ad219e43388a89fd73fac2038fe69f4f488c8c14f91813600aa7c7c427085643ea7c6c6c11f131c7c8bc4f878e5e21527c1c5d10bdd3e0634b868b0a193dfe12f87469efb1c947724621a33e0a9a30ec6210d1618727bdc5731b393de620a90d29ee3199c1064f6f8e2e30c27b5c6a90e013da6160825f1c053d9619c91a4889b0e242264f61a33e0a8a431c07f10c6034a7adc3b11eaf1ccc3a24f5586021f8a415c82b05453d4635e871522f13d3608f8fa69e97045c7d34119823204740919030823340d408c904c81fb07948f280fc9e9319941064f479e8e43f42fd90fe9e8f17f430091009e870cf48c98f3b86d23cde3cb88709e6706a413282089e630ca437d4f2b86a20c9c1be4f2786021fba792c5d10c3d00263a487f708220f9c00480609e431b3c58c4f1d8d2e1a6c0d34f1b845608941498f1986560c7a78bc385080e0f9a789ca430a3a295a787c18f1e17098410f4f09808201c2782c021004e44242744f0388ea3c061c884569dff02d40a84efb8d9217ca405c05710153bde2688ef3873e1a72778c051087a0f6a777c23d1dd70674112483b816e045c41d4ead8e3239dc0b18eac9dd3270c46e80cf14693b9e25983da9dcb1b9c19386fa9dc7197476fc6c50be13b6e2638ed38d9e1a72767c72722a13b26200843a9d8f1b3c2854e898d920d547444ec58ba245c26f2c5ef22e2014c6f24ebd8d9e141a75cc29101b20ae275bc57b0a993ace1dd83cd00510b4600e82d09d630cf41b54eaf83820aea571cae300c51c36362870c9d5b131c2cb86c70a150e060c483809d5701bc0a34ea784fa19c2750c64b0e053a6e03783f508753a5e0e485ee888b1b2c2224e9386824432747c857233e4aea745c6bb22fd3a2638d85ec9d0b1c747314e818f0a1f3a73ec279049539ee8bb886c9cef165c2e14e75899e1592738c02d00c24b441a34e6d8d5e0a1c15287e9059139a63578287066e4632731c6c108a539863d5886c9bfb0cbc6fe4e5f8346069434e4e5d816e303272bc45908be39562b680ec9ca7097c9264e51814202ac7ca4e4f8b5216bc8444e4b84722dba184c3091099391e81480352085390e02280709c7f1c8c335486790ce215271ec3f1005138ee88382089c6f119423190049c6704847f946758a860b363b8874c858b0b1433a82cc9c5b152c22647a98efe1ea2713c04f01d1387e30a81ee9c371c7c37d4e17a5a201f241fc03d107d1da621084dd0ed20182709c0b3016e3fd23b4c76901a5303602b8c0c9c1f014c0144e098bae1b3434e4e058936) (ReplayFast.packedGroup 6 0x1c5c58b855d047e17b4325868b0d4e1b1c36487c71ae6495c33e86030c7e1f54625c533142d180e50d86030dae18ac2908d5c8c07215c42e87cb0f06300c61b8c4b18a2189c2e686028cfb29bc33e863f18063a046c652398e2a48e2954c3cf09c9386e34f8e1aa54f134401452a58c7e35ba951c279049d4a7e35a833d0e054a6635786d69f0f173c3558f86a30b461442951a18ae2304e3918c12a2f70ce4454917b10a51a0613391a11151090e340824325314a7622f929b873e0e448b84ac9834a2b2294cc22b004e117a725ce4b10d94a5e2698028a52b042428752918a5214b466e528ba30e1c0a942c3c51d8949fe1d19170a4eb1ee48c1526390ae1b5a91dc6c10a0d48d606788e4a3eb14ac91a50b78a3a14cc65b4f1b8c42215a75bc4bd1d6d3516014829b168b134c34e481b8af6219a340c2790486117c1c8839f22e2090c40d8b45048249c422f86e7065635141c8839f0d024584931848909623c6c31f8a570c7e47d451a50378c7e281a78dca0b14b60cac81b8f1b066a29c45288a6f14c6286c2bd862b10cd3c6e195903704421b9c78c8f1b0d0e1a3c37d86610c3207bc5388a5113be29a42bd833d216d40de373835d1ab52d16373832b0486117c6a2881b073a4584127847108ee2d1491d816502c63c643478511206e18fc93a8a56a06f40dc52d523b8486117c1c88025004203ac40d832b049e11c423b8b452476296c7278a38968b0cac373872306ea1bec0b28b44a4eb18fc532851d148540de537851d148d206e13c824306561b9c81b824f10360714938845f0722351431f9275096249f693e8d2b1a7214cc65e527da48a295a647c63f191d351638e8d451bcd206e195824f02d2052c37381c524e2117c1c8839d22c2110493a846f0962379c51c927d0d4e286c5378a630c56206a93ec511148e144c52d5275891249ce3788670a4e312cc5e952638de2351281bc24308be00940b0802101d60e441cf824108e211dc2b38375206e48ee31f8a3521e7393c52b50378ce21c7481b8a38903729445378bed10361b5a6adc7170bda19fc37d4c2b8c7e2d72340c32b0e4a09ec3408c2b1a8b11bc3384c2b8dce30fc1a78b458d0e3c62340c31b258919f631f8c4c8c47300c8c292ba8abb1c5c34042438ada15742b080ed09721a14346869724e6188c2b686e5088219f45a28c2b04861c8c38e8d45252208aa6a2c63f24e23512121cc2b0dca15b422a86fb047608fc121927d0eee48ec2588d450c7e498c6954d458c7e347a615c6e50ada30fc1088c2b1a8a348c63d833910a61acc3ca887105121c0c697864b0e4612cc337823b0df52d16879822b1593065c2f7467d84221c5c77186fb0bda17c411f83350c962b245a2863f0bde30a493f867d1a692d162f790f28c070f943014ac9968a30ac6918d3d0506214c35b87cd0f5617342f78d368c471574939856d0ac2135c34b868d0d0a12e40768ac924ea188c94546638b9e193431e46238ada1b94311822b032e159c23684750cc61bec11d927c8c47188c391863f14ae144c52146238dca15b461f920908aa084422086fb0476090c91d84b107f24a8c311863f140e356c53389f306724a126adcc351ac2356c19c864d24fd4a4e0cb8566a5171154945925516c200a4948c1970ace11b423a8662a51715b437286fb047608fc93e9254a4eb49cc2b685610d2e1a3434284b901da1b94220927504221c5c77186fb0bda17c411f83350c9617bc31f927f250b27cc33e8a60a4ff30d46ad88531d03173c740467d8506214c2e786b70cf949d6372856d0ac21a1434b87170df608fc2f7925495931574939856d0ac203b410889c524ea49fc564528384ee093a93fc7250e46282c5388a4713ea0ce4429879510e20a2452d4ac9a4ea271434b868d0d0a12e42b686e50df60cbc11d823f0486282c2b68455159249f6338846d0acd2b269048ac9247612c493bc3f90c3d2b261088a47159227d419c8a70a4eb271434b868d0d0a12e438b856d0dca084437d85ed0be208fc19a865d0bde291c564c9f514c629a414186b70b9a2b2291dc489104e48ec1ee4c3f865e30fa939c56d0ac2135c34b868501da1b9419586fb0e46088438e845500522d84936863f24df49bc68f92719a721474695526f94ae14a4532526da06e34bc6a1851d1a4540de52d852914dd2d861e981d10acd15765b0855c9c9721644544b618e4615b46094b17896605842e2455d8296084481b8e4b0aba1bcc0ad8b170e4a1c5c4f88a5f140a300c19c87cb24f61f740d4836904ca093a58bd22b0e4a2c8c5b08b1704221c5c38e8b6516c60ce4354830f0f2a21c4381864d16be17448b8846d0cc5157672590370ada1b940ad855d0d421bec11d823f0ce211b42c5455d8ada11542ae926d0962296c31f8d2b1afe14b466c526da47612241ee923f84f2209a3eac63f0faa35fc66c86291af51f5631f8c451afe2f6c3ea8c8e8abb05ac91c86e50ada157434f86fb047648fc35f91b09c07015c7015039819e236a725d0371c9640e2935c1c50acd499e0e2858aa4c3149c2948a1ca48b149c2948ce4a3eb149c294863f19c9392e0ad92448cc7198c3368e4b0bdd198e379866323e9497e0e285eea49f071412752458de6497a81cd0370aba052c2b686e502b605ac916846d248a12c4927867f0d161bec197823f0ace))) (q (ReplayFast.packedGroup 6 0x45c291dc51d0a663332727c64715592bce37393848477090c11d871d15e615bc2df9257269a116426483911be12bce5798243162e116a61fc57b187d2c5e2b9845f073a2c5a579c2430ad6132458b8459048615ac11d84c90e3a1a8c3e38c1f26e218fc321844b15e62aec1f0923b0a362b9a11dd3690476393c22e929b25e949c636685d90d3908ee31f8e4f048649c411d937d14c94a762c1857b1aad49c67279369253a4c9a750c22522a939f635185731ef9393e9b4845b0c7e090c9b48e4f0ae61a8c39192709c9f4da4121857322c21a8c9c3935b0656300c11d92a91c9e39f49c14e4f8ae60f3c2448e4f048e06f47505387a53a295a9c2c2931db549c660f9270a707147429984e5086a131c6645381884a107c20990eea6ff160c6a84e7d865611d473e537d86564bf29bdc5211aa14de62b584c909ca376c9bbc39100a20f6a9bac0cb23054dce2ea81b90bdd4dc61e7936f899215ac272536d8baa06f42f7536b8d961a729b4c2430ad613240ad8560a6cf032c6ed53658c822ed29b1c64119f94d862b584c926bf014c9aec04f09d534168d2814b1a094a4e94982248e7b1cf436b466f8c960994337532d85260c92121c243253a4cb2949c5d525254d6e94e932aa6b309e474e535780a60f729aac64313514d4e32686b10e014d463218af0a69f009c112534d8966116a938d27108b54d2e3238d90a6931c8c334527188be00840429270a68f19fc3418618972f13fc8064acd896a1702121cacd0ada090c38b815b06ba158434685ec8487090c5cb931aa62331ec551c6431545350e3218d429917162c2f783d31915343e132867095b32b6468786471a6d2b6656c8c138c7e2b725cbcacd0ada304c566932d172e1c7422591790d1645c4236865f26214d163218a5aa68726843218a1a972f090c566932d0ada4b945cb933f268314b42948a14a67f29bc32189b2a67b2b3c11b8368a677266c99cc64313892e5e2b686e7172d4cde36682dea66b06a42f753338d8246625cbc3c5096245c434c86a1078a12248b8858b0d2e1a2c0258b96a65f194c994c63f265d194e9948a628ca3194c32880b322c94cb6121932d2663298c997c64713614cb6121932b8c7e4ca632189ac8b8b12cc2e253278c862bfa992c64315e54c8e34d8324a64312c4334531f9442190451c531d8d7a17c2971c6ab25c54c6e51c864313490236025808ca633190c98bc64113454c560c485c2a62706bc567c28105452b369738243159a2b3a779c39d1de52b369738acc95a319043218ad0a6231c74334530f83523e0a566c24315994c3628b85291aa129de321864114ed4c2e0fb866a9a1f18fc3218ad895fb2b34567cafd0c8e19145674afd95fa192468753098c9228a268bcb030c92345a566c6410c7e190c5664b3d8c8e2bd253fca7f0c922cf2983c04b010d4c0e3209302a60b127491853038c7e33d2980c279048d4bfe1328246a5fb09e48795275867a49d297dd2f91afa191468452f98c8218fc68352f7a5aa3642969d2d314c54bd6320863f1a214bce12392f18496070c043439f873e176a977c64116694bb610792cf8b8e093a121d2cf04864b9a975c39108b14b9e94d8458a5cb135c0ae85608f5b1a3c3d652e38c4a1b5a970c35b0d9217b28cbd19709bd4b7e3208a62a5b718fc3228cf6a5b333d43208d36a44b4b5c91252cf84864b3c96bc63f25a54b563228d16a5a7191451452cf848648969128a629abf35fc2898d5ea5831b2c30c5211a4222da43228b3ca57f0e5c22c52bd9aaa4ae631f8d50a4d718fc912c64114494846320863f167511de21a80470879090e121921108be0e7c23b4809901221c2879c1c5048d393e934858a88ef0e44935424384860cac72784771cf9393e121832b1c9e12cc95e83749c9f4894121832b257a484422f83912572009401080eb21e6393a95ec16102ca0c8295cc32b08e239f2957c517148143ce31f90f29c9f090c908845f004a0084075845f073a0cac3738de722c2393c0b5816f22aa1a3c288926c9c9f1b9c1958de708be0e441ce9161063a0c84343868f02c205a495485111c9e4aba95bc4bd1f0d4ad631f8d7ea55f361428b8d5486470c8c0b5831ca4230cac121856d02b64842954c32b0dce11c4333824aa5071c9413d8670a4af15cc23684e50996132422f4c1f8dce307a750d10909c93a060b1850e9b0f1b8c363869c9ab70cbc9414d49a21231462b992a88477088411d8c0322123142649cc8f19b214e44c04c8f8a6614dc4a34c51847615cc2728c4b8722117a61fc57d1a91300e010845e962f0e44272467d85d60b6211fc0bd01c508ee2b986e50d4630fc264856102b608fc904814b08aa084411587c7034a065c72f8d730d4e453411d87230e3a495c33e863f162e323c6228cd91afe36048bd8c03067218a43ca8d7b10e23a8430e4b178c7e312c3eac63f14c919f633e8c931b0a311c6be8cdd1b0e18ac8bd467d94de14cc50d423b899215cc2b0815b0f8e1a8c372822b1cbe1a9c0cb81a51ae630fc11f814b04221bec58b823b0cfa495c3ea863f14ca285c2998d81191e311419c8c030f2a19ac4388ea08fab29bc50d89f518061f3442c86d70c5614cc6be467d8ae61afc32f866f08da1392301c5330a42355211fc4c90ae615840ad816b24721a8c8a9814b0dca08442208ee31ab6) (q (ReplayFast.packedGroup 6 0x4a76083814697472e8c6334d6ba53a4e8c6b54ca5a88232929ddc4d107414e1e36793baa51708ac1264f9f86724a2c95d4f4b8a6e33ca62ecc5d0a2e14b462f4aad8b2203b2550d38715ed046608c8fb31e963e7a1bbd1d101a50d265568641154102be1bb80af06915136324864318d92d163658b44a89705cc18f54498de619aa8ebc6e523ad2a0619e83391501503e19c830ca3af4efc7694b0f866e2c3a769c4cf1da50db60299170815f475c057823106d9214601c88509ac70a3415a4d4d9a9a503c6b14c11872200a2605cc0b182214b46134c0b8a52302aa23c0f7001e1e7aa22c0b301ed4e4e079808aa5d34ba416f4ba3a72614cc5d147b98f720a8aa09c69b0d32504aa21c7cb109a15241864d9982220b7a583cd99160d369635a8da4a883316419b8bf2a87f0ce41b5543d816e45923f4cacf0fd236925d1cb9f174614a45d45385896e19c28c2c21723094b1e36693bf0d392e6e9638b9a96e70ce45b95383a70a4e0a605c533181536666cc821718b150ee3678b44a87317bc34c82b2a86f2ae42948ab2a86b0a3c1488028a77f0a549df52ab809a4aaaa19c171028d4efe14b8028980b30144a0853719753016298852912892e6e602834117354e8e2be8d4ca46f4e8c91b93bf1a6150c675c82b9051e00a2a17c6cf09a60a5c34e4b7b8e062dec38053a1a86250bc9d0512782e616940b89126a73b04140a04b7ba53e0ce45be857b16f54e5636791a6992b042416c4c7d8d360b6a5bcc339067a2de2633d39d17852dde2948b7698c331846338c7d0a4e3252630d3950a5a14a4630543199de351c2938d88a85f14b42948ce0970b4a7c5c28702a7930ce418553b7866e24c24bdd3c912f6160c4b751f5a3ea4eda4bfc97f17f315e44bc4b8d97f20d045c652c7867a2e1619c8b848e0f0ce418592c70e0d50b63d3886ca85702fc060869ca30b4aec19c9184a8530a0c1408b7c9d1f3a3c45440c5818a1432a13c599022214429cbc6d711524e5aa0ec5950b81392e7258f6a9a47348c28b853112e9506ea0e941b0a5e1464667513f97a644fa476d4270a5a14c44765427956614e44785425a84a14b42988948a84b32fc29c896692bf14b429c895ea847508c28b853111e5508e56a852511e1348e691852512cd3336a11852d0a2e3332a11ccbf0a42348a62ecc5d0a4231c268dcd1b0a5a145c6624d1b9a36148465c54218542137aa0fc6cb0c35507669289690a463302a0dc94b0a2a25da575cadf15d6146447e54198a1a05c428354178d1a1392a0ac1e705bd504e1d087aca8230e3c1fe540f888e3402a06c2f71891502e2bb8e78a8134f941595407867a0da29fec3ab27f93b8e2cb8ee2a80b21b494f54039e6e1c0aa00c33d10124a7a9ffc6bf1f114ff61d48cb2a7f726042928d50a7ef14749fb53f98a6e258a9fbc53712e14fd698693f38a3a347a9f8c6cb0d3a471e2eb91c684270f0c10953b18bb24ec29f7c5171ab14fb62928988a7d70ef42754d05897a153e42b8855103a442c682854ea7d30bac96153e7896246aa961c72525854f960db81c700514f8e36681eb0bae0fcc30f53e185021ad43d553df85fa31229eec3f508694ebe36793aea7b7190c64c53d995fe190c6c853d780de10ea9eac1731dc52c0e323863f1605304e3238c12a7a714c428b896e8d771ad435d8d58a64b4c946be482b850220aa9e8c5831cf12da614080cf054929f653e864316d14f3e14d8ea0a79b0bec36d53cb9cf2461c56753c98af615f44b653c7a32237fe6ff82a4a78b0bec3f753c3963210029e0c04901d14ede9db8cb70a3e25029dcd3b9198e14644a253bf8a6a33029dec52f165d031e0638112a777134434e53b98a2a14bc4b753b78a3614d44af53b59d6645c29d6c5d127594ece1fa843ca76307a430f53af85e2469a9d6c3f525812b7636683f50c3d2a1e3218a8694ff29fc324864115b929fe67b8643158929de53b8a7ea75704248934af5803e009c1ec4ac995920892565cacb15e94ea60e5858aa74f0efc2b353a3a74648da9d2c5290a5a14c44a253a38a5614bc66f53a19a6614cc661539f9a6614dc4b5539d97c2149c5d45351a6a235d29cdc2810d5e0b1a9ccc163223d4e569ca8c74a72f1aac5b65049a0922ccc5b18527168d41269cb90490a662caa9cbcb2f0a5a2d029cac53318b94e4e5de852d174548de4c3894b0a4e25a285bd395246e42dc9c95395a7324e5c9ca53999a3a34c42908cbaa72f145c2968cc6a72b337c28a8d56a727349428d8cc0a72314dc2998900a71f14745964b5b96b6240428f8b2c96b714d428d890696972d2c5ad857916a12d2e2be857b16954e2e9c589090a4a2d329c6c37b03fa0df29c5c5370a3a241a9c4c7ad063d4e1e47e851f15d54e1629b851d0a66250a9c1d3830a4a14e46635383928a14844b7507fa0fe43a42d79080a0ff16ac2d4907e8f5b0a6414d802886a31eb41a84d1992ea111c4a84d1788be121a1a8c71b06a217b2582c6a10dce0a642ea869c95a72c14320864315a52c1658286491a312b465688d16a6fb1b340f585d10c353cee79d87029597190c3208acaa6e30f24762536985260d6c18f535ba4a210e2993c237159d472636291c8a63b1c5498e4d098d521abc5f8424384864da422d4b1799fe19146ae424384864da458b4af59a12192457a52a9879e) (ReplayFast.packedGroup 6 0x258a0cacc132a5e54cc3048195121e19fc34294192a661a1c37b86ef259a14140b985a305c634fa966c90f0cfe1a14a0c95330dee1bbc285811102de547c69fd53b09ba34fc21692cd2a7d34fe3779470921f19fc342816702c6142a0cad5330c1254ac0ca953c8c131a843048daf0a6214a4a9c86251301182635086a31b5e067431293f91a550676696853712c906560ca81e707c6075c35086ef0d3e1a8c352890f168e34e45e18d3f12d20a042e686b90236049c16587c51b5e1e0c0ce86090bce192c6d684310cd1243e26e8daf033b06540ce81e70d421bbc34f86a30d4a5504216842f0ce209e40fb8af71b7a3ad4093890f035e263aaa0c6f70d3e1a8c77c8ebb2a7e09f41238f15045e2bdaa9fc69f0d4a0c0c796553daa6619fc34386ef0d0a07bc088850b02e6168c6e781f7236154ee34f86a3147554e62948531130554de51d9535819e271aa99c67f0d0a0fd4a0c529185e24a42a98c33d1cf554b633f8685020e54b4285552f982619fc342952f020e142aa97d52b00de032c282952d82ce0502a95c6850cfe5062609c69f1492304c2968a13182614c4294952b2a5a36bc4b7552d830a2902a95c5290dea369c5204c138d421bbc3518d1f0c5632dca95867104f2304aa95c6a30d42347c258864519e136be37a86ef096a36bc6d354a38a6225c24bfc03d294525ee4bd897f131154a636682e2a5ff0bdc961435182ce05841a84559866e43b41b4821125fd0e761ce855908bd549e5ec952582da157a421c01f1085548e0e78f82aa43032c6ce543ba87600a2a8fc6c70b4617b2a8ec207041201bc181544b82da512aa47c4c728814c7635186e5291d45f698e817322f9546e2bd8f6a9b5723544e98a1105e236aaa8cc0410111545e9c98391011554562638ca2aa2736842b7951180a21392a87c341050e0c2aa86c04f0dba038c0ae831eaa171ebc1374a8d85ce2a32a84d0c90bfa429aa83c25f03c531f63468c7c9eb71b2c9d894c70051303e27d9488981300cc1c384671eb6541a10bc2171812111c6075507813a018aa82c0ad0c9d540e17581eb040d54062b984ec9e6f3cdc75854ff94de111c5294f4d82523d32a7ec02301c553ee05b80f6a9f302dc0a854f788da4baaa7ac16d0b8553ce27d853ca9e310b491354ef805a0182787c01d1e1d0c36143830ca9db1ce43de515b8bd6533a787c02507b5353e0138025053a1ff207acd4f01e900de01b807e8eb31d7c3ac4d8d94b2237c0bc8a08909702b442547f98086456a3bec04301d1161e6bd8d350a5236321f4c397080100662fd8f0f0f3a1df431640138ff20fa400980190b0d4c161289304a9d728040bc88d691cb283c52f817911c9228e20688a2a9d3015c02c82caa9cf0cbc13b8246a9cb3c24102472d869619c2261d21f0e5a130ca2254e3865e0bf496154e18ad2164c2b054df825e537605d8112a9b704240a354d9814e205403154bb85e209f4a5d54d7830a369aa6ac5990a15534e24584a6a9a305c428654cf80a6075254bc2fb0392533415986f3152e17baa66c6990bdd530e17c94c2a99750d401480d505694d2625a9348a9930ca415c53b380de4ecaa63c5d707ee187aa62c4b5087d530e0e49373224617bc15b839500a2035401454c181ee0b2a730ce610e0952fe34d868f0a1523c6a5f88f50a5223c257bcadf15ee14ac47e54bf8a6e14c456b4aeba8462baa410c58902a247f441054bd8df2139aa5dc18306a603e2a5bc32d296d26ae4d58a04a68b06a4a5c522b89a614324d5d22b268a26aa190c327258a0c82915d22b0dfa0714a5cc5ef0ba2372e32f8dca85cb0b948ce54b785ca2a3213dc32f04f61c941be54b5a712030c01447e98d6a1fa2a59c54b20cd39ee35a8e7b23254bde97a92f69cff015473f5457805e02d4052815128ae018201fc463007d52c627c94449e2f126478b54af891a13ec78b54ad89260e241f354ab885a2e1a4f7c42108ce27baa54c5ab05a5529e2388087294b008422c4769805e1da2a51c385080e528626e83aea39715ac8e5549f8e2e17b2a4ec6b31cf60a22a4dd18704cd1f6624d818f0fb15266141830ca92f15cc2725495800a03da682c57b1a09524e34c868b05bd5246141872ea91f15ac37d548d8e4a09ec335548b810e093a004c48d0011522608b9444a81b0cb4a0642138ae6084a7b7c6e31edd486638e8826a42f027c90b4aad8ad22ab26b1c3291ac53ab62b78eac901b046c4064f6980b23da2785c05724311f6630087d91e15107620e803300c1397603a8e5ca90f12cc22c548584f2070410754838ade1722a40c05122da0392a3fc5d707f151f602180709bf30cc46fc547b82e6170a9ead3d50e1951e68b893731d6551de19886faa8eb01441ec4c1b98361b5aa39c7190dc61bea6ffcdff287d51c632f86689d2f174474b529180de04240a24d2fa52232fc2998d2ea8df043c1fd850ca8db043c16f546b85ba07cc171543ba77e50eaa34c10105bd519e0848ca30d36373aa32c1f505bd518e346868f019151861e993a8a8bf1b340f59276a8bb174c1e09170a8b7162c2f785d307b151361ea93a8869351341a454598d321a2c16e5457a3fa1d12a2ac52d0a2e3342a29c6130d3951468cf82a714ed513e2bb85c292230ce448854418d9e042428648459f0617440f593a3039621129d1c6cd0c3d)))) (q (q (ReplayFast.packedGroup 6 0x3ece1af865e994b12c464ec3c7189f01b421f4c2985664674600c04f01c92e6e5cd88f70c9225525cdc64703431914477419f859e05cc0b792dd0d8e067c263850a833f0b3c96e87170c2a387c0cf8023003e46ec0b78165173606840fb81f9028e039415b41a18c2a2fa470f81a12376209c2f78afc97ff14c429b8d2a97d309e49684b9b859e4b7438b86151c3e068400f91bb02de05945cd806f028e07dc41385ef010e092457e4b9b87e24b7438b8615173607e488c86709737387c011801f01d20b3c96e835702de059418181191727235446d852911c52dfe575865e953b31dc19c8c28950724f4541864715232fa464e8337189d2a0e3238a8195022e541a08c0095030cf419c8b7e927b24f45418a9306822aba49eca8115220cdc54e492792224edc49e49119222249a5c6cfb3024241325becb9b19492dde5c6833916fa0cf45bb4b8d971a14a45c9834117fd40be0908127025240ba191c32b06452bde6dc83651b8123c64788af69c33041c0a249a5803e021c124499b91962694067899a9b5704447634aeb8e2e547a167c6150cbe1c5cabd86150802009c0f783ff0cbe1b242f6817102ce0b3c03782f1028d0b3eabd8615080200841ff82cf2256209c04342cfaaf6185432f8401004e07bc36485ed02ce05c441c839b22e2008401282cf03e607d4a35828b01c60464470863f11b90b3eabd86150cbe100401381ef0d9217b40b3859b059d1cee39d904708ce402a39dc46b08c64022167c6150802009c0f783ff10721cec167866503f210fa167d19b057a008401284030ce20924218820f059e0b9c58c80e30d462bac70c8195231a36ac28b88e29c33386481e8de0aaf71854abd957d8e2e197aabdc6152a3e197a3f2c0ab0fc938161c28e04aaf313ec07d5577891a16bc20684aaaaeb014c1ef4e71813a39c2ab9c04901d555c602880eaaadf09846194f7782061442776c0a9084e12ac22780609dc33b842fd85fd1eed3b8677685f91dc155b607f80c8aad705c40b680c8a5634ac425354ff809a53fa7b0cf61081e10a46e4556987220f72ab3c01707cd55960c285c08b7716ec25b4913830a170a488c911122548d691a89c8aac711f425b4b7d86720cf45be4c8791ba19144694c2f8bce32f25b9c33d16e52f165e28c2f066e31fa61ccc3917a20cdc6434ac38c922b0aab0d3e5056d37966f283d6aabf11cc2ab8f00aabb009c1ee5137898e4daa437c86f226d20ae357882aaab707ac1065559885a1862aabc3c91bd637c2aaac3c91535554e2b78dba9e6f3cdc73c555184f2075281ec233046240f2aa7c2790cd5553613e8e9caa971a3c34c86189bff0a0c6ff554984123e0c0f751ef8d1e47baaa3cff90bce4012aa2c35b2659550e37882c2aa830cbc5fe553b8de648b2a9ac4b10df21bcc1e284890b1649a44134f1b9e3622a2a99c027004a0a721f7c1eb04f2081c10482f11e1209241f7822aa20715cc1e791031ae5549e26a9526849b021c12654038baa06f46b952d18662070412352cd8672500ca1f4f619bb23d847c24347a5a20d1a8bfc6ef0ce13d862088f72905b05946e745e9905a3d8433c85e89c171abc9118ace9b5f47c440849ed9c1652b2150c6f5121e39da0cac6a3032a54d4a9d85390a6e28446d78a32832b27b496681950d461a943508ee90d3e235447191cf119a137426d953311be173435586d722fe215c150882d0bd154d634f86a50a6254d2966c6a311ae4b342988a2eaa7f191459c49ab9356297aa97c6471a3d535e8f887e6a48b10ec388843c883b02a420e49ed8dea1bdc922952f29ae27b2a97c18927bd27b6922952b13d91f563ea8a6ea9eb18fc50d49edaa5e491437a86870dee1bbc4f6831f030a53d24f6d2cd2a5e491433f89ed2a7e166c8ed49ed8d463174a97954105e23ca419c89ecaa831a8c62e819516f23d4aa9fc69f0d46359ca2a8d26aa7b0bc479e552fa48a1bd4377818528f54b3634f8a48a48b065492292ccaa5b1abc60d52cd8d461a7c85b80cb0dee243c9ef8ea918c219fc342952d020e3c8c285836502e63d4a922c195022a100c0378dd9005e01943a1920f248a058ca228e58a48b01bc0ca8ea90196050408381711f1616ac5204c13a48a1a8c35092cd182614b4a9752cd8d3e297492285272a7549169228c1325994916350869f0d46319e66c92451979304e3518a2b8c7e34ba0cacc13032a319c515953d0d421a8c697863f142d54b6083952d121e080c0a1553d8d421a8c296862b2a5f14cc6954c6798ce304ca95c6f50dde3d7e0c28d3f8b32170a633cc13032a28ac3518c67180a304c0ca8a2b18ce1a8c7af8d3f09ba28427afc6f50dde3d762df81670b9134fe60981950d421a8c25983d71a7e04944878e989a7f0654351869f239d319e35086a30a5a34fa515c6a10d3e1a8c9668413084a10ac20f8f5f18ce48dc25983d71eb2243c5154c679eba319a7afc6a10d463d7c6e88f6d27f3011c40b4c67819619fc34f86a30d0a54b403493f929fe54bca95850b0286393417881fb18ce3b7416081731e8954be09e8f2caa5704d479654ff8d421a8c40b53f98cfe1a1428681351e5d3d7637a86ef1eba16642df4f5d8d4219fc351868509660f5c7ac8dc5145604c42db850a945712cc37a86ef0d3e170c2c89163145653fc7ae52cd8d3e287269fc5390c56) (q (ReplayFast.packedGroup 6 0x5547fd83fb07fe0f84010838f073213bc804848300e201e471b8115020e3fcc7b4900302d605cc7fa8451201a152c655421f843e05547fd825f03b6400c3a3889f2b01087e719900f05aa000c32d41e380f201d48048ff507d205ac5bf401383c6004a049c4051129004e003900b00263fcc0b18ff702e240342d685c10126103427a8945020e331a0f1c0072016004c7f981691fea01d40aa8ffb00b2058c7fb80ad02de400c12f8171201a100c3f8409380263fcc0b79003000e402c24691c48027001c805848d02aa3fec27d80131fee03f40b081651f263fd480180a90b1d004e003900b015a004c3bd87632aed004e08f81551ff655e4ac1833a800f004c7ff8007246e3e4a009d00f000e3e4c87f8ff702aa3fec12980ab0126100c2188433200e40142fe83850026078c24c879d201a1fec0b883eb09f63fca049c0071f26403c8268093043e0d2caa3858b142d087e0aa8ffb000e3e4c807904d1ff2063c132820721fe3fdc055825300b2045409a8ff304c21ebc3de900302d605cc7fa900d00ea13e4926879903c6125410f9007201217d41f0426182aa3fec129921f251a077410f82c10bea17f4801900702d60ffc70984ef01ed024e80780071f26024c1308f83223a104c8034261808e104c8039227071e47ea049d00f083e4012003d00f02aa3fec04980a51fee058c0b081651fe63fd480182c11c661fd415f8779228e001c8e98749170217d4a834093812605547fd8261200e17f420b801304be400c3a39583113f478476042619c6609823a3c16502de3fdc08e8ff284c30984804807901260b560aa8ffb0b0240342158ec10e864a1c9078e53200605bc0b58ff309f2384c07b426182aa3fec04982d5080610b4802803304c2404432d82530cca3ffa32dce3302aa3fec02c920700ea3fd40b4816b0cb509861308ae285ab0e5c0aa8ffb0b02378c6f083e1071645342fa82d5200a00cc21180630e8647fc8188ffd22c2395c267815b23790b5623692be8127024c2c0900d093212548039009072e0b542018423200a11b4a4384b685ab024c2c0900d0932401c16a87431c663b022c0c1551ff605c40b981671fe61604801465b8e8e400a0f1c09902aa3fec2fe849903c640340b881731fe60cee160900285ab47fc0ef920f013205547fd82d50bea40c410f81e31ffa063400a833b1fe60b04801816502e63fdcabd900c867705a40b88ff5201a125480483970456117c18288ae85ab483c04981551ff60cec80182d5201a05c40b38ff30b0347b47fb433b82ca05bc0b581731fee3fcc709900d1616125427783e920110b56049809902aa3fec2bb849520120e5c1f4874702d2395a0aad20d1c660552138c46d096d055694081550156029c135cff721fe3e4a0aad00103f607cc7c98ff9207a1d2c39c833b200605547f981631fee478c1388ffd045a3baa0aad00103f60cec80182551f2640f43a587392afe4034943805505aa07cc7fc912b03be483c32d889f20223fdc0b081551c2609ac8a8822f200e443c7fe433ba256483c16a816f02d6560c7f98e13200e196c07b9011172e387a0aac16302c205943fa8ff31fea384c801833b066e03dc03a81550b024932ac1c16f02d605cc7f98e1322a24032895c743241a40f68079281014e10ac76042d5a07a0b525c0c05f00ca02a421184172016401488e900685ab3fe416a92808feb058c0b08ff30e523fd216acb811f2600c415e80a700be1d0c907958120020b547f987f5113e44ac7fa558182ca05bc0b58ff72b023fcaabfc17302ce227c7fb51c59c663e4c87f8ff7023e3fcc800816903f6080c1008ff51ff63ffc7fc807500b2097c1b280ab046e4712719ce330252058c7fb465b8cb605947fb957f023a48365c08f928cb72e047c9865b00ea3fd40b08ff7023a227a32dcf932006098c906811d20023fdc0fb81f302ce3ffc8078ff9201a029c018849d0dfe202c73f875d082e108c214865b200e401480585f5223948367c9900304c6227c7fb816102ce3fd4806849d2b0600c47fc81f1241a029c7ff558382ce403424e826300ae481c0539281a5023ffaabfcb8102e6403424e816b1fea3e4c052957f1cb956061708ff4913f3e4c052900325023ffc3de87af207a4a1c44f8ff8a50307dc800520d80ea4a04906557f9f260244131825720063ffc0b2816f02d605cc7fb8ff31c26403408e81f11ff200c402f8743241e55ee27c8b0a9cbb13e472e4b97aaf618545cb9006aaf713bc013840109f6401aab7c61508014a06018957aa1ff03f45c0c1fb200103f607e8ffa83cb2c641fd40fd82ca400c0b1825f02ce05847f9900d0582384c5c0877923a643fcab7401180ae0b04008924d25024a3400a81e48023003c00880fc8fe3123c3f8557ba00207cc7fc47998f32451c07d80f70582384c0b59002aadf41347fc5447900a200490f9446a76f2c640e953a5872e074a707c7fd1c1d2e5e0b98b96a5bb00540ee52d19ffe48de10190008f53097410d87a90cb144ae0b08ff6a233041416e4ae38bf62b8cab7504d84024002571c00300222b8a823c55b08bd1d1e7f98e330e8d40f60f990009f6735b4a4c4c05a46e0b3e60293a50a7214cc4b0419f8c2a0b3c0cf8fb30801067e81e82cf02e605949998acd033d40f6167861507f63ece0138fb303dd067e1678615033e) (ReplayFast.packedGroup 6 0x51f2877d21f251a4b745c84e05881238127f4c68d23d53f8e7f18415081a101c7f24fe39fc6108420c8fe89fc743bc2138fe29ebf1a2c34c86911ebd4b462b884af078a1202902c38f24094a9e470817914154a0606f8d9ca3db47b43ce523786be17b2919c15908a1486e3e392158d1a4662906c7a7058d0dee38d837a9df7197477d5207887e20e421e51fb82da15928fac3c518a547b61e480d701ba30f48b851e7877213928f1c57128e547861e29266a3a307ac33e51c98ae2307a180c3010dc1471626390bf1be121164228ec4a34f05a495f850ea31b15bc98a4e338d4638ca2e2c7230ae217128c5c3cf1d8943ce39184b528e1431e197827721e52ff6197872517f94306aae81d4a05743048158231218d461e365850c9c9f18fc72746058b9e1934302512b849e0924195822aa223211c3eb4d1d865e4b0c0b28c4892bf3474290895e9a3b34742928531196d34764a08517128525868fa93b9197625842918d1ca1ff0bc417380e6a17f16fc9cc85c2a17b18fc55f437b86f617b284dd18b058d4266143884ca0db167490d504d8e825084426475980720ebc3ac807ea07b39ec4358871233e1f2c3cb8267287e20eca07502785ea398a144c3390511406e092884aa023049441f500f8246515a806c699052e0a549da500b924e176c8b9801f01c5402638e954ea00f0d5c5755005878a162a71ecec71d7a043c71e437b8e36059c1bd415faa4a057a801cb1907f1322e00f802301c92bd6011802715ea322c1ee4483891215b422f84829b5f12642d584f507ce36bc29e5001a9be05bca8f4c69866e0d046344f578bce01947ab83b29fff1084a549289000d3ff6092884b23a220fa3b4c0b50ed138b624a8e2c9ff7079c9ca4ff981824a9a64ac2f119293fde34d84cb099a55827fac32f263939d6a928e749fe730f40e785669f270cc40e794309ed301240434f5f96320ff2753c6f11d4d3d3626b84d5037d3c2e352943527261a7264ac6cb03d6469c64a81090d3639760b9850a971f2de45c74e539ad6362271bc723222138ce3918df49c27070c9514e03898e132ca2f4de3a8f24dcc61e8eb3275137865679187253d352e1989435057132ae1e8916685d30a2c17480db056d31c614582e91a9530ce37184c71b3a523c27280dd01ae0fdc9df91c8972f0fd40f5861c971b1bcc37c8f5e9703175c1fb861896ff0a2c1749394860f433485f830720d92c2e1fa8f2495c70cc40e08a8c925312246258484924f009401080e29223033c4e0426ba31a244429885371a390676a9c819c845f09ac813901b045e408a488d18d1aae46342958d24915f22bc4c389690a2625da457c8af27a62582457c5292465227e346869b05b922567a68b8c8feb131c62847d78d4a51da3e1c3c32a011e761e487999bd613a23b0c2f929091d1e3458c8c8e7733ec3228d508cb71dac06946178c862b922c7c2c909f2464a10ed50f255a086c10e81508b1b18fc62345818c8a2eca250c64715f107360e680e105711016378833b810a121a172c1c51f050b5608a80e702310afe4888927067a0d04494426b84d642f4119909a84d708d4118909884c311c4a52808884730cb4172421f851a53220f1c5ad0b19077628e852918e1055644f80f681fb0b040ee40f588be11642b68560812b08ac78c8224807f183c30b869c80271834a2940119e323bac192400f8b52123c7764007814a04a4030400382aa3fec003900b03c6000c01f8f9321fe3fdc008900d02e205cc0b68ff320063fd4709825f058201d40098f0b0942003a009c011201a05c47f9803f1f2643fc08f8ff6802300fc7c980030806001c8058011022a01c402390050836403a008c007201600fc7c990ff1fee16b424781e302aa3fec02c80111fe605bc0b490031fea097c03a87610e6a02540c04011800e402c24780030806078c009900702aa3fec07a816b2006097c16080110bea0ffc1f084ef201201e470140f5807e3e4c0aa8ffb01ea094c96840f59fea001c805848f03c6397201fc003000e109c8054003800e402c0f18003091e403401f85811f2500fe0aa8ffb000e402c001848f201a05cc80181711fe60b040b38ff702da384c0f185af023e003e04a80f48007001c80581e301fa3fdc001900302de05ac0b98ff31c26403408f84f901ee1dec3b187c28007001c80581e3007e000c7c9800f01fa3fdc0aa8ffb00b2097c3b0873500223fcc0b8900d0b5a02548e28180812b0d94968401182aa3fec003900b03c6003c12f87d6801f001c80581e302aa3fec03a80951fea05a40b5816d1fe6400c80684f90021000e07e8ff7000e402c0f181551ff6087c03a8003001e3fd40b4816b1fe6400c08e91e71721087e07e8ff7000e402c0f1803f02aa3fec2c08c33201a097c80187471d821d343b1921481fb001c80581e3007e05547fd80fd02c205947c98ff5200601d412f8c3283c702a4056826a807f17d40099007000e402c0aa8ffb043e3e4c87f8ff704c210bc80790050bf616bc80881e30026401c003900b02aa3fec02c803f07d213bc11c87610f3e1d5440084a508c2458c2a3859f0b12403211cc013200e0e5c0aa8ffb04be400c0b581731cad00fe003900b02aa3fec02c90090e760e1c252880510021fac3cf803f04b2094c7fc8ffd1ffe065c11c822484c3004c80380072016))) (q (ReplayFast.packedGroup 6 0x33619886f30df20cac4db8f8d065e20b473b801b019a153407680d1071a2e34073454d98b22c6c93a918302ee1ed42e1910b28150e367c683310656033437986f9065e20b473b836120822e3418140d18d5e0cf45878bc518860a0425e918323461ed43dd872f0f1a172c2ef84df24fe2a02066c32b136e1bcc37c8e771f1a006c2778331045a032c6d089f9067a1ad44fb80cd0e0621ac4368871233e1e9c3cb836b02ee170c6d3857729922c4a066c6f30c9603342bb94ef1e85033619586f90de616fc19884b51626244c3ca401b81da20b419889b71f1a006c19589ca80371bcc37c8e7713c646cc2bb89b50036526c4f0401b936a169c0658da105060ce44eb887b10f227844e986a91eca14c425e80cd01a221ac43688710f56467c3e5881d0f2e0a8c2a6943f25920e3400d51b38de61be42df85c302ee46cc0658da113c2274c29684b5139d46ce6ff89b4a34b16646d550339f4204848194f9b823e3e6a773c36b236622a2635ca3d0a5a287a0e8c1d122e1315619c8dff06d61f6c88591a5138d2c5691a8a3c96272c542968b12989b009401080ea96e3313431f8c5493fb043c064482d905a1b3c37c86f30b3204442df85c31d8e52fc287816509a20b8c99a930a905b1be437985990222170ca5f882c936f1bb4197832b18d626dc7738b711f1a36840658ead13fa2834152879310be22a45074b7184fe0a041418edb16e127f66358f8d1dce27f2a92d42f1db6038ca9293beaa4f318c31f8c6493fb0cbc50689fd24be281a4fec62b0c8a27ec45389fc9dcf3b9c635515d87f63e024dbc331065e26da773d3211b424e6419886f90de60e54a93915d017617246d38c3d1dcd549e34584c729a954961c7948eaa271bdc3768f830ba20f04a15919498d70cbca898599234231ac3208c7aaa27166437c86f30b7e0cbc7c684b52a25074661e81d10b15547e25a85beaa27283429689fa93cb39d44f25453836a070c0144e759cea514c5075507a2da55c2a29c3411399513e0b3911ea66b185425a83faa643131c6f8511f898e447c6f84e778d8e165c2f681651ced4b7e0bb944e803702ac185819100352c76a9b88e2961f2c3c58e527b81964a42930c0c9238d469e8d693aa8103027c0404f4b814a3dfa73ac339066e278a60ccc190a523072731c5311e9503b62cf80ec98f3260431f8984945b258c31f896693770bcc731450998f2193463d40ed899e1be428480ed02d23b1a467c3a324cd1e564f580cf119d142673a92df06561e544dd89e90df21bcc28493332a6a27ac93089f093770cbc96f89bb13fa4c841978795137628b41a082870df2133c9f582e524f61a2c8f083fb1f02469c283527ba4be1e528d3c57701de39ea516c6f923be283a4ddd3210f2a1be48ef8e7525be151c27783371376469c2bb8591207a28b4a9a9333274140f619b8287207a39e28d3c0ed029605a493d913d266926ee96f83311376514c59c8591234d514e19886f90f2a4ccc73a86f30a12514a4ddc79525be0cc44dd85a7266639d41989453aa6a4122990d2df1cea1e5499089d10b4e4ccca9a8ba2a643274437c86f313b214269f585910b7e12bc28447958f2a4ab64ed92438c7e277a548c59123411e56921945315220cc411684ef255a18fc3ca85771cf221ac4368871233e1e9c3cb94c913851e5637c832b01da1e544f952ad899e13bc198832b0df208b44e2950713ea1e54a898560a4870cbc92147958d6a052c37c93eb0de60d04956879510e2464c38185770c964c8428454538df2477ca29863f14cd514e37c8a7123bf133c2ce945323bd2a4637986f925be547c5488a2caa3f0cbc96f89fd25be28944e8863f06622714277822d2a0e469ca89c5771cf221b443887a70f2e5322a83c33d0d6a1bcc3da919f22161f7438183690c9653be132866aa9930a0419e8da51e860dac8b782a5298f52240558253170551e604180e29ceb39d437c93eb114e167c2844e75899e1be4a3c8e7515360ee422c5479a8f21be49bc94b1899e39d212dc25f04b6427aa3cc6f924ce0f3c1e094b0a5bf4b7ca3c846128ba1be4a58c4cf08b239d2953d2a714b5142626780ed02d214223a8c2530ea152a6347850ca937526c7b247a384a21e8aa3cd2df24ce51e423084cf06561be48b692eb02bd521e88e8f80a8f34b7c230936d038a162c1e6827928ef021c8954a918b3a477c363816b0bd92a065408a90a5bf191496f54578de60b0a8d3c4cf0df203b48d3855ea8a71b1c0b4850aa37b1a3c34391bca3cb0c3418594fb23ca40c2a18c68f237b1a5434d91bc82bf057c2b254278682464a952d2a51ae92f4635786a917a135e66b58d78a843035c06e8028a38b15bc8e246058d6218127ffc0331ffd03f612f80fca837047cabc51378d4644da9f5c4552a4d00de04f8036889b124c2264f5f8d063d7a8c6c72723193fd63928ff4812712340494b818d962e028fcc5b32ac5073619881cca2b715cc9f540afa3f202ba3fcc12d0ff1066e0cd915aa81f0274a7753d38d96531a9dcc11b29613c5e27a8f16987715ac61d5399898e544a406c0b31019209600e88249da71b9476952718d9e509a4afc95f2835335e14a927099a71c749904cc5998a335c2be8cd2a72b0c9c9c45315885a12da96eceff224244928cac04f23294a3604f817e8307060c07c51eb8276) (q (ReplayFast.packedGroup 6 0x536240ac0a7102a2f1a4ecc9e51cea27e24e7cb650b062d324e4d37f1b01271e2bd857919a122b635188ac9373090c61d49b78a5a14a455c49b58a4214b456a49a3899e142a494cb510a2e2d22467c8cf1252249428b891a925314642988bce919f24645dd8525178521ee6a3852b1b1121e627d94ac90774524a7d482d805e0294091805e8fff13bc9c18cdf0a3e252a226c44d0ffe52b23f2c57109661ec20e8c1d126da3aca3f0d38312ee333c29a8d568fab13d427c905c8f771a3c34c861a8f6312148d784808f2b2c0c9ec478f8c8e19144d147318de6553a395c3cf24cd17de62886971ae5163614b82148a4f515c00d838d81321f52186c6b10af61c1212cd09b06d5026613c8098843b326c31f8ca08437087410d93bd1681087648089090a4e241210dc5350a562caa076c6f91251026637981c50719006e00d832f01da02642998a048327131c272911b291d0266076801b01320346299821c8133086c04c858d01da08b427780d10506006c37c86f7032609644ec86812346297c355853914b230cc46d41938a6603b610d858d013213bc19886f90dee1bb411680ed0326034418685f72aaa2a6c6ce88a70e621cac29b8c868e63274432289da8bef131c133919f0fba273c2fb91910e6223422fbc335098e14dc6ce84e50bee2342186c0ed0a5228443c6830d14691e3631f8a38832703b419781930a52549c92e832f114e281c322863f18d91cc6a47877909ca0e3c66b83fa89bf01bca6d4193865e03b437c8193098e55546288c5b0c823192076c21b0132163413387bb0f1a1cc400d80ed0df228545269555146612f446784de8e63006c52b863f0036296a2c6c32b00361cc43c7858d18891e3e3ca84c70656006c3988c510f1e30723cac01b06561cc46058795188a54d43c78c188f2b0cac3798645247e30723c7c641188d1cc619587310a5227aa3bcc4c71b3a523ca10838f09c91cc619586f90a66279c453955513d219144f9472baa2a05cc2fb463796e6305a2fbc0dd098e1b3ca479525071e1a648d394208437006c19886f9138214cc29489b9137a229caaa9210819b059ca8a4099819a006c198821b0da6412431b83310036086c06680990bee14dc482463784360cc4369801b019a026490e85f7968224444844099a4f60cc410d8099136916c63208b3a898b0ce4773430daa6a4c7a10dc0cb0df2367410d8099061a14a429b89d325222352186c01b01961be46ce821b01322764519929120710c26527863f14a10966315862914ae0b9452c421b8df2032c6ce801b0436285410ec52d1465086e37c80cb1b3a14a42998a108133006c1958099043614a44f8421b8df20cac04c80cb1b3a27aa04cc01b065e026406586f91b3a28140c9c52913fd033637c95208133026419b82870d5e032c00d84ef06621be41168d9d019a1f2c876830d043a54b41b58e690fbe1f6c3f0811b29f61e9c3c787730ef21dec163925b23a61dc412c8193043618dc39784db09de40c4314853d0b62127ca9d421d850e1abc19b80cd0f960c3405a90ed233e1b4c0928b93043a0b243d387df06d202ac128826f0f5e1ec43b5873502fe14a44de80d300762b3a10ec12502ee02d403b919f0196015c0779489107605043b991c10e6201bc41f9049159e00ec0c881b30e56034c2f084c52099033619b82870d5e033204cc337050e1abc277822d013203363e087dd058e0b241b594c706d102662778337050e1abc11687cb21da0c3405a809906d639a43ef811b29f61e9c3b982c724b647f412c8193043618dca2181508133006c06586f91b3a1abc2d58a3309b61f2c84c90ed0c6e296a00dc0ed09de0cc437c86f3045a169c4db8f8d1cee006c06683370f2a032c6d0882d0d5e0c2443c887b233e1f2c56790ed061a064405a85f7207a2084518809909b613748268637043917de19b887b0f960c3405a919f159e43b40c8803b0d5e0a1c3f289c71e6e17dca2149c78df21bcc0bb81250b86034c2bb87671cf6483ca4447e5866e21ec8cf8acf0f9643b40c886af0df21bcc25e84dd209a18dc2fb81770b8615dc3f28f428bef18dc3578337259a54b479b849d0bee1ea243cc6f30df239dc0658da1105a0c243578337050e29546358a3d097a137425a85c902ee54b41b587b90fba06a482685e50b9617bc533430993921abc19b887b0f9643b418689bd137e12f41848637138920b60658da1171a2c723cac01b136e033419b82870de61be4195882d1cee3e3427783310f2a271c15287b5233e442c3df92790fba43b4186920314e61ad46ff8b851cf23694964849d04ba047ca1e4795803626dc06686f30df239dc7c684ef066208b406888790f2a272469f817718aa15dca8f487b8df21bcc3ee886b06d64b7c7b248798d5e0cdca9686d702ee21542e1910b0aee3d944e44795845a13bc4db801b019a03443ca86af066e0a1c37986f91cee0cc443c85390c5621ec4f08f650aee170c0bb943f1cd21f743ef87cb0f4e479416349e196d60b945b6487b850e21ac43687cb0f4e0b1c8f282c890f308b427789b700360334068833113711e5619886f30c4a18a459885df838a153613c838d8b164db433887112255034619b82871cda0a943da919f0f7e49e43ee939b061a0dac1b48253016e047c0558b8301ed033637986f9019a131c9908599217d) (ReplayFast.packedGroup 6 0x12c41e18c52a58b49ec93f8625008a296431280450a3a291295ec647135d4a5e0b08146a4ff01bc17894db02ca059ca33527b8c5618940228a18a4f315a437d52759ed2093a91dc327069a4fa291ac7250cca4b12908c2eb04fa061c07c4d69898e14424e4c9c91ad14796a9f8b5c99bb48ec66e5127899215ac0af80bd0ac93af6351869d0dd6139a701c723188d343e03583cb087533661dc83a0997b1a8c88492c699670f2c21f804309d9317e9f98d2a987708841234c2581c249d25cbc5731686139c27283bd28412d0e2b984cb221250841e884ec8baf176434b85d72842139a599ccc90a2e32f2307c6970c1e14424a6c72318491eee30a8111230d0a96a8884e684731c8c6878368808b011411c92bd054a32543dd939125fd1eee1528239008a32540f593d3257a24cc3dd8b42926714c429689008f774e6499083db07df46840b38eb2854b01141528599008a325411c82a50da62ccc8d09425260619042968cb2854b01140f586cd054a1eec499861c854b011411c8c95059e07ac366864b0cba253459985771ed621ac8cf859f224e05cc826827f054a0a8c06581a91ef60fbc57e4b33898e36aa4a6d2970a6e2532596c6f10cd52b769cc83db264124ce4998505145b05cc171493383d6507c34b8daa8dab46542754239808a07ac1fa8b9723de197411c85990b3e449a11ccadd0d2e0fd475e40458da608e436a8045257a2cb42908b32808b1b5411c804519b249ec5968517145a2d0a36ac239008a336436a8c5f0a4a148462e8a2d126515860b585608dab0a7c11c804519b21c8c36986d512be15bc701914f09ca249c02883db10e312cc7ae46d5a616011466c82390daa07ac36682f1246a49fc19a8a2d18764794438879706d60da40bb8265040e47640828142a3cb1c0c325861b28fe187261dd45523c928b617881eb0d9a48d493c4943928618ac4b84239808a336411c935905b6508c516952f0a624842516c04519b208e416d85170a4a28b216dc4b50e46311c0b38c3a84730bc493f806f02ca05bc0a3404585d609f468e95032ab60114a5d8e42808b011417581eb0d9a4f8c11c82db03a94c2e1af870ca5ff2cbc3158b5c965b2cb43158b4e96872cac3158b4299b3336497f92bd24514bfe66c851d257a271431f8b4ea57b0b9c8e94c5f990618ac62f52979b0218ac67051e5998618ac69d494d932218ac4a64cd999b2479495e8537242325d431f8970a3cb336428e852518f144168828d590a6e25e2882c51d27d9336666c910505e201bcaad82791c9f393c8f251fd899247f266cd29725fe336450a863f247533669088cd8a5ff14cc315937aa52f49fc19a82f103d601bcaad820b04ca06a41b487dd233e0a9c065929685b70a541a982daa4f70bc40f586cd24f54a5e0b28148a4ff0bc40f5810505b149ee145810505bd49e6701914f1be203748e3945f071e4e8a4fbc59713ed49d606c8028a4c3149428b8962a4b70a4c17181691e31492e1dc9420a46b0a5ca34521d83da4e8a908c51d199147f635186e526c220da8f2d3db1551474e0f586cd235f0a2c9744239851608e48d780bb05bd2b760f58adca367079c0db820a85d3071c17451afa7ca52da8d3d29f0cde501a8c8cff926d5456626893f0a27f071c88bd16b1ac642fe05e80e487030bf41c050bd851a0bdc6fc509b99da190c560432d865a0594a06432d865a4bfa759c723096615c42e44d5b998a15ec2c18cc698d303c4a4e4bf581e2160c73d4bab84ee53946ad43818e4e0e025c4c5710fad2dce5cf8531122928467598a108c6f18dc5c4863718d22fd231bc637066e2dcc5d5504d852605c40b6801180220b8a820c2fd1a39244e38b859b122540f626393f099cb4424273444d8a961132599cb3312021494596494799ca251c2928cc8a0731af44fb4f1da71e2cba66dc1e91e39332e66d851d199540c6a9990029c071a5c7014edf99160ae2759ca1d0a2e284a757d4f519c932ce6598531127d310e3528c4299c70a3417c8df8995f338c6574e778c8633b273ad4f5142d2aee73a8aba980744fc0428c030f6139d632390bc9cdb39b4657863f196139b63228ce38c82338a2f8c1730be139a617c84489bff33049fe8ce48fff0354a0447e18ffe1f826ebc5930e32170a69fc59d0a15337e1de949690533da4071882901cd335e34d94a8999f15d437d4ca18d36453a635c56b1bad31967c4868d229d316e24683e685930a0435a833d253e21ac4369401233e1e9c2c282c896272c4c82f4c558d360ad2623c56f0b7d31168c0830298870ca471b4c3b8ade369a55dcce30c862aea619c27d27092c261438283161130761e78573222d30661e491790de237b2582c6a10dce2c146a24c178e3a377a5e8c35f15d52f3e0b98edf06c12eee377866a96a729345208b4b8b06297a4e7cb4b139e2d4a5c6c6ef0dea16fa5c2c4e70dd600fa5c1c04700e12db65c18f7b16d92e0e7c183dc96db3e0c1ed4b518d9e14347c086930d3622ba5a4c6ad17a12cee2b784ec9637442427548afa70e50ea135c26b115d2c4e27c84fb21c9126e02d849b24952c3ea1084e88767137401e83b296071b9434e8a7389ae29ca55cc44509a24a5a539c4d50051281634b926093ef1c648ed81650b8527ae23f8bd482ab04840aa49e986623aba4f2c4f929f5278612980a722b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3b14369872504fa19c43888f8303920c9c00886691a9e2842334c9b70c8634ba2ddc66929e21872193ca2b05ca28ac7c18ec500a61b4c3509303064e3df475384790b760f649ef8c4903e64f4c4af53038a5a1c945158f83039209f42999303199a190c4da530394563b1433887110022353c91bcd2f14e7190c56b415f8ad2057a0acca7302b22f626a7c6cb1f063b1402986a10eee0f649e98d4f03ea02bca8b4e6d8a4214b468f4c678662319a695c7230eed319e35281c119c60be45f49431056528ae51586d31a5639b46334d2b8a5a14cc69b8d2b22330fbc9814a2b8c5628ac736c3ef1cd9196631f86589f2314e42968962808b471c30d4011808a00449de8f9107921b2438b900d0b160d7ca3581710bd93e4600880451f2215360e287170a993e4602293bd1f22446400886c90dc61a84a26945d26e64efc014910927221a7491b85eb09d24e8c9ec5237a6e6089438b86c90b164f6cab59236a7b7138c05e8f6f2a8a0cca88cc04500224ef436486e3289a4464a2e9373277e4dfc08093d986be51aa927c0e50176493a9dec01112ae4f6a9c8c2eb25a30d54744827d02ce03e2967d2cf041149c604c92fc92af1c644ab524f86be0b7288cc2f10d9217bc34c835f22314846a1580e49e4b1744792838f24ed3e4e2698cb49f2307242fb93d89a2719246784ce78c9225425e9c5171aa52d460e48a8c96033e0c55ed373039600a221ad1090f1d0b561e284af25a207b68b08434820b174c2ea8c24802301140f680111d3a12d480681050e4651c2082cde30d9a3e0c0f581fd27e500460f68723002248b4022810503da15bc16a80110966021c13c8099249d21a66128f928f1f50848a74011820a01140f680110e4651c4a2e878e85ab00741ea82d516a1004602281ed020a12cc9ec801128ba21a4a26937322121e3c014914f0e4608942598459284251f405e8abd0cbe0d64335833303e23e447194abda7264cb41998e3280234dcca2e944d00524efc88488690bde1a443458e3306660d64008914e908b4c6468986491601004605d80bd00211e3e2e8878f28bd1b56673864315790b56a2e86a122e21a5c348868b0da9041602281ed0e46177c02281ed0e4649c402281ed108a25349088723236201140e593d903e207fc0fe8bd3281645c4a838105277a0b649c8816505a9502e34c868b187a4fce08582de97a704445e95211a42207b4391804524e32114a385211808a162c0f686d3108a2534a2d80470bde4f64a838393223a49c490882f112bd48460829459277a059408c9390820b1b4c082895e90d30d4c90848458d9a3b142e881eb108a0efc4349276a77b061409f4bd38d9e12cc9de48699f061c8c9f9867124d23b1402985d10d4221a48eb8bd30fc94fce2e884b3072621a41fb927083db4f6c0f680451bc600749b9910907924fcc0809123274613a29f9d3db03da01148068de3004a4dc41e4801d26e64424646868b0b1651ac72e93f2a7eb01bc178820ea7b701140f693db27ea4ff69338279013207145ea824ea7eb07b402293db27c54fce2c58ec9040245c42c58ec90d1651929f6c5290a2e33ea977d2ef1389309e219814902c60512611cc230a3a309a699cd330a3a349a9f4c5290a2e320667d86411aa907760ee8c810a2e31d29f1cacb0a5229fa957d2af14654f6e1e28def0962174c93387bba8c2021424141ed83da1eec02293730da630149c1945d289a442465a8028a7b34dcc173828b0392448c2f782b70ba63094a3a53bd872608542869171071e21a265ac6cf28dd30ce3928c328f7701149b982f10f765174a26910928424efc0148101277a0322561cac319694ef60b081428f77011436981ed0f760e4c85b8109288208541fd838f22e121a68b888690bdd4e8e05d80e3009e2d429cdc6cf098e3af25a8c58b0bde0f5461e47bb96a21eec9c1539191a218a446f53879336190c8c7537f8d4230f470791709bd70f3c6f58c508f7707b4022937328c21eec0879261805230f48d2c3bf22e132f632f866c96a301145a886d3216e3256a2e83cf183a45c42ea942096a301140f681090f771a8410a9171077e0f4c9b983fb16a108562e9915c83db1b4c0228ec51f061eec9c180530ba21b3485b945d24ee4efc0f68cbd00524424a10921304291eee36980451d8a3e0c02985d10d42469464a87bb28ba131c8eb8457258e1ba49c2807103d63e428d2cec5079e325460247bb87b20e4c9e987bb170126b68b9942a92af1b241af859b0bd91e3e26391a4808b1e3c4ab804526b20fbc4d64d21a4c2528c68f49ad944a19244d64965a6fe3484292896498871b9c621537f8a62145c4b9527b896a32be8c0883918a51e3e4ab804526b20fbc3c74045a4f60114314895707de32ba022c04524f629824a6c65f12994d6e1f4935b09114dae45392f8a63f19044aa4d8b95f6190c6c54c29851630a4962d173285d49fe28e85291a41255e4ab927f14ad492e68386411af9376e6ed924b26dd49fe962895727ee4b1493f89570a6e323c26387c712aa19044c652c5a63e255c789527f92ae295c4ab93f5258a18a44ab86d317fe319c93f9335930214a44b1531fa58a18a44ab927f142d4b164ab804514c1255e312804514b24b1493d8625008a255c0ce4a278c8a289a4abc5370a3a25cc453864512ad39560a58e54a5ff) (q (ReplayFast.packedGroup 6 0x7a430a9245225503fe613809900de12c4903834904f20264037923f0de6327c0da81a9096219b432586ef0dd200446138b490ec24d6417b8c6f0106272ca2980ff03ba46046298b5708ea05040ac8177101234cc49488d70a5250a43dc480996f62ddc40449cb8962272a64fd20b041131be13c91f698bf092c0da822a984f0d2413c801b184e31765e28c4984564bca513c625144d309e1a4809900360b4413c8c21896232f2168c06f0ec209e49d983f509624f5c92282d12ae2384c1278c2703e63d6a17bd35904f20cbca4692831a3a1c949f382f7173a2f1411586e7069e09ec91a81671e32090c34d868708a2333a5e2c01f036a522a5cec32f25e2539a1ddc35d02af0cac012801d02ae4e220e8c1d106620eea46bcc390a2e2f122c3c65f29190eee0e7882b01aa0ae21a4c58706920eec04c8b2b18422b2c04c83490b0e2e74646869717a647b429b851d11ad2f4e5e98aea984312d42cd8e0297a71b1c0b78c20973b02641dd8b9d0b0d16fe31289708b0f0d2438b83bb01324cbc2c384b517a63a746f1927b003a166c2df92070b821be40ff820302ca058c0b088ab28c617b2610c5a30a15135e14d835d02ae0c92241c4d70b4248ca1e2c4b1200a0f146f7882724d2174c2414bd3896a165c53681650b812ef65cf862524fe2f4c6964b9fa61a317a569c35d15d52ad648e8531177920ae34c828f05224ed20cec19d0c4a2ac21a4c099077643cc1a445499b1e18fc6cb4349877602641a4858716562b4a1a4c0990776161c59580110da62e7c6468de326e60f246f6879d23da172c34c91230b164dbc37c80bd03523a846e5830306c22ad41a48acb14ee0cf429b882b279641ac2a488d8973f02641dd8587173b2bf4595c4b1114e15cc1e1935b0425161e2c393e2961735042948d828b0f0eec2c34adda57a363a55fc15d279d161e04c87bb0da62b6429485870c4a4c922c3d2bd0b0d2ad600889d10c82277a3ddc4b11bc60f1401287ba95632ffc99a4aab80de0bf4542c27d041e46ec1064a6987960ee4a1a49e38d960fd4263941893ab31bc19b8c2093a71a6ca0c49cd82e605bc28749cb876e0fcc21c43bb877626be74b932e906b0a341948449106a05ac8b54835851a0ca422491690639175e596866d09ce13b42eb868d2ab11e3e1478ede877702643c7928514ee026420185f50f1e17743168835241e378c0588f8303523b141dd83cd27aa4a149b88011135e272c3578281159e1ed48cf910b0f7e29fc3ee85310a2e14a4a6081d70c524abc5008a171495272e2e889d313be26744e689e30a2e46144ea89cb0d96134c5824a17896a1c8c8d349af8f1e0264942937104fa3a749f148458aee3cda3c7c78f15f908e625a82388f1f02640af8ad901321b4c25885310f1e0fbc9d98b928f1f145c29483ef14811cae4ed8647133918a63658b0a82bf12c41e182131bd207b204cc0990e56057c31493428e57057c04c89af0c53004409ac33117d2070413c9107049e082410382f91e11026604c872b0c5204d473a472b826a18dc3958deb01311cae55d8135813204d40af878f0c531cac9fe4135813204d40af8629289a4dcc884884518a2026209ac6290c56057c6c541038206085204cca8514d2026439185df1ce902665348a8502be00443698a190c4a09e450b925f0132499c0e292fd049e441c3888207041246a41818135042a42da542c15f0c5214b451b4a69a68626be314815f135e190c5344943974e190c54247d7993e190c555478f8c5218ac53043278c822ca20afc15f05ca0c9a3bbc641173916ee1108322864f0c9c73a415f8b760c9c0af918b0c6f18dc5588641157d18de3218649196116ee1938aba87070f041478c24864f0c9c172815f0d460c9c2dd856f0e46307c9ea8ab50c6e06d40e19109070600443158a8106c21e3c6f8838f0eee080421584131fb51dde54083610826432231bc15f0ade1c8c00893d50d46307c1b0827902a618dc36987771285054e3eb8be902a6022a4a1c943060644ac0f482068eef1c8c13c86710eee15bc56e8027004251da56ec3f915ba4ec4421941695bb44aca10871109d92ad6391815f0ade1a8c7fa92831d9e4d34045818728f516ee19382e50b752ace351903c94573c2410443eb8f5a0fac0144a118de24e124a1c3031e12083a2ddc62b0a66295a193c15f0b760c9c76283d528ba174495486690a4214e49b991090f1e339c47946698e4618de2cc91c48b770c9c0af85d1255214cc56543eb82ae55b21c9c4b723510e0e290853907de250c36584c715ba0fdca0c43278c56194a190c3ef15f9057e51582e514563e0c0e483210da628ac9ea815f1f0606a476280110706317485b872307de0c9c325839319862e7c6f08b2a8727148468989b48707057c55986cb14563e0c0af8ec500a614cc91b83ef07b20e4c1c782178a0e05c48c3415f94563a5c515815f0a5a145c3348217199a190c55a4217a6e61b9c7c18ec500a6174435086cb1a8a13441c785990a0d057e5158f8316de00449ea832106c23b1402985d10d4217742fa852d0c6e18b441a91f10a2e19a41f783d922da37941c983832a660e3c04593f102be0fac8618ccd156a085c87043278cd607c42dd4321864e28441908ab3997e190c5594a1185ca28aa190c72514563e0c13e916914220d3c1904a119456) (ReplayFast.packedGroup 6 0x93c041826b0dce03948c880bb289644f245fc0210106014468b41a7935e1ffc0e087d3043e0a341988eb901c202648e381a719be30923ffc9af04f21f4c4d781c1043e0cc493a428f9bf20a3c45f47d3935e1ffc3e986cb07ea4ec445fc22b17d120ae3fe805107bd1f4e4d787d30ffe1b4c9ac826a90130ea41d3894e8fff26bc19881c10ffd1f4e4d7833103821f4c3ffc279193e3c2412747d382be1f4a0f6c3c30ae612bc6f88481099207b23e9c9af03820cc45f4827924124b3a3a8c1652585185630a8df08e6330949f282ba8e270a3c6128cab286917262e4826a889344fc224456185f250d42b0470b8996502230ac3cb077230940f4d109229d069e0f481a68baf01741054587a7ee4fea2b0d4cb00465022223c6f3048d09160e4882b05f20adc06a8de28113091404443bb82265374266914e86cb0be419487ff1ac5069e11081a68133026488443578a2e290a1a4cab50a5214dc48c431b8a52145c5a6427b9796149448f4175865e09dc1c041598792499a0abc3c30ae61f1c3e18de909961334a3c8d1681ff264448f833d127102661108cda80cf41640908fcc80370d2400d833100ce03fc00880990dc61c5c45682d08133004404c834900ce006c13c8c2105a102061e4858a80370d240338279003619c4abe866c803702641a480670962006c197827904f6161a00dc09909620d249ac827900ce03fc35180110da64ff40ac88d7038606d488480810dda1be400d83a109ce0c6c8b980bb017a062ca1586d10e121c2c0ba408181fe0d2436980110132019c13c84b102b2235c0e181b522124c1c33092f3263a441c32f822b08b62f4c1dd945307720204106806f01c613a2040c0ff01320d24a2983b906ba0c1437e80670022441c0da81c304f208b420186d30606080408a815720021c4c1ab8365088e02042b0802d013a0fac7bf904a8ac3097c7dd8fb71f463ec45d882c10bad0206223809f0ac202047388f7f20aa119c82b408184be3f2c7e48fa50072119c16080810baf43bc3a94447888e404c80c8f951ca23dfa223c561202a3d2c7cb43658bae111c12a8e5104de0d943d78faf250e22fa223d0a51f82111c851436586ca1f4a2ebd017203a15861b28e510fa50fae12994d886af019c0089107069208b404c840307d60d5a223c4671ce10fae04c834926b24ff413c822d08060fac3128f1287d70fac70b8fd91f8e00e43a843eba04a27847cc4357a0421edc7e2415986920264258806727fa09e407f86a300221b4c3358b2d28921ba438b8357178a4bcc0e191090742441c273831b22e60c0ca15820d0da210cc54d4157a21213a41dc83ea80cf03fc04c815f069209e4033953b02ae31bc0ac81c10b8e327a0acc3490132019ca9d827902ae31bc94180110da64c1c404415781320d24033953b04f203fc0ab81c117d20a340e68eb9049e088401485c707e60ee421c4157869209e4033866d0ce21bc404c953b25064d649ea80ff00221b4c0ac81c3036a442418d830313c60e8401284590536055ca258561088e14dc2928c808743442418d80e300520ee458d431b8742139a0acd51d25da18546224067869202640ac806706360cbc13c8b9d178a08aa033c33100cd0c6e008815906924f541b0809926b203fc369831b03864c1c0da910918de1be400d84e70742062c071892729ba02f422c8175224e16921d0d1e728410c6e13c88092a3a1cc40f486152256021c2e38d0f0606083a0acc099069209e407f832b02b252345ce90bd069e2f1491a83a1012a093c34d8087009a3da4274415986920cac13c80ff02b2070414681cd2915056600886d3013203fc1a4827906562f142eb81c325e60e840b2816f02e6090c4e583030636472c884935927aa4dc40ac84470a6e149439d444792f6435c46988d9088e23824e5d109247a035ca1091c707e633621d0c1c322120cac0ab9453238e0fcc1dc83a108b6376ca868c6a8baf09e400886d325da093ca8e8303010e3da468786150bad272661f89c880cf09e40e0824f17d21a9464f9209286210c430e82b900ce198488849a582e224a60b785ec86af54748838246849334cc29493ee81ff0d2404c8279042e03fc38b923f04920cbc13dc357173a2f1413d83510455092600883490132085c07f93d50e2e48fc16882790cd64d64369819d00de09240da8bbd00362b4c624424984f25474883819f248a0922168c27906620b445f448d7aa3a441c4d281ee842f47849fe40ff81320d249ac86d301fe085c258819d04d64f7436583f5076e0f1c9d88029021a48aa404d20b2a39085e04c834926b2085c0ce42d1a20e0704967421781320d249ac82790da609ac00d86cb07ea2f1497981590d0a1a4c34b84d10456351403692451c2505661fa86cb042d03fe04c834926b2056407f8a27249614a496c40ff81320d2407f832b05a205649ac8b9f27d24b6a3b0c15b05ee158c34d944a85ef056c2b24159869209e404c84b10cda197c1a48099247e1bc425880ff065601bc3b089cb02b2070c3d6832328960904121848482b30264258806f069209e433682090c2a460207fc34904f203fc0ac8c5d069209e40eec65f2891056604c834901fe309c17b827918ba02641a4935900222d2403787610e62192c0ac81a903ba4fa46998c231f3e4bba0acc3490e62026403782790412))) (q (ReplayFast.packedGroup 6 0x147467e48cba8062d0c6284435a8ba10d22e2caf50fca117c0c285950b8921a639185de8eef1a9419889e9038209e471b80db29151c662b78da7026e531230bd4c30392533226dc0df05f227a2193c4b123e90b5614c85ba82af009c13c9453065630ea0a9c15302ae248c29285390a6214dc5e68ba717822f7c453856f176e55543228be482af054c00d86af02ae24ec36b885510be442c3cb82d5064e259ca128529130a136c50b899689b7006c2cb8a6d066a54b40bb8acc864f0b540a981570cd224ec357801b0dae217c3cb92a72a5a3ac419a8aeb132d0b5635781530036055c49d86d710aa442c4ba8d230ffe14744a4898505aa2564aab898c85ab37a4167897d27a2265a167c7190dc60f0c5f588ac82af054c2988a3902ae14dc29c815314b6286c2b788a72aaa4b4a0abc525148e054e0a9815705aa18fc48f89190a5a24541a486d3119e1904167891685ab054c0ab82d5064e1fd43208916864f054c16a81571236148448a851d2aae247216ac15317a6055e0a986d30a7214c40ab88cf06922dcc31f8641177e2eb4167ca9105a9055e29b853902a6055c16787f5064e15bcaaa8776864f1fd43208bb2859f14dc29c85251742555c5e441578a72054c0ab8ba5114e09ee31f936482af18fc13d415382a6055c32188ca82af055c0a986af003614c416786d710aa442c26d8869064e190c30b86410ae22b12434c5310a6e29ca26dc53109b5185e47689f715c24a7c326864b275a2b6a26dc5250c862b52193c15302ae14c456c42cf8a62055c0a98aa282af054c0ab82cf064e1fd4321864111dd0c9e19391b70792190c35188f30c82147447788f517d638da193c64323710b3e0a981570c8618fc47b415782a6149429c853702ae0b3c2b783270fea555431b43278a4a14e450981530a4a14dc0ab9557059f185c3fa8aca82af14e40a9815709b60c9c357801b059e1b5c42b852502a618fc3e58c3f0c82310c67e44db8a6e14e4292815309b6055e0ab8aba89b72b943238586864f1abc00d82cf0dae21548858857233e14e419384db1d5a3684065863f23062cc45b589e3253e19345b344db8a4a308a193c01b19850b3e29c852502a62a9431f8c6302af229c57e415382ae054c0e78f831901054e167815302ae0cc435286af0036336c19386d710aa217c88587970c7e16c425991e30e46469c4c842cf82ae0b3c0e78868859f0b3c2b781530d5e006c19386d710aa217c885879709b63ab431f89911cf23ac439192de89b7054c36984db0c7e25c4290894689b70b3c0a981570662190431f89550f8e1c8c889432782a63112167c157059e054c19384db0c7e323c63c44db914e16c2193c63f0b0d054e0ab8153059f069c640415382a614c49104153859e054c0ab42cf82ae0c9c16786411cc6311c66643278a6e14e4292815709b6073c08283270c8232b226dca1526d64ae2193c1cf07922ef20abc01b064e27fc0ab84db120a190431f89331206478448544db8d5e1b5c42b919f0502382c8c181a90c7e3ba446a8f8309b63e1c46f4157927e190448181571202148448387f519b124fe357801b0ade0a048d180cb1b4213b431f8a212aa60f3c32089510a4224fa510c6d314861484320894702ae25524ffc3270da6006c5c98ccf0de215cc2ef85b18c7e4c7a193c01b0a62288c19385b113fe15c43208a2093ff14c44de85250a6228bc35786d710aa1efc14091a3023636944fb8a3c8b6314c44ff4327944614e429286af003615bc36b8857233e16c46638da12aaa1fd40659183064d331e0ac8a128b631abc00d86d710ae467c6118da1019618fc8c18b3102ae16c2511c5370a6228cc29b86af00361b5c42b919f1986331c2b986411445330e29b8cc30ae64be2673c63f1a41336e31f8ab0999f333c484938b0a66131c48084e50792336631f890a999f1abc36b8857233e460c06584ed1b3a4e0c31f83c90b0d333629b8531245d331e29b85390a4a33345978cc72a42460a666d5551b764dd49c54cc38a6e1abc36b8857233e330c6ce80cb230630aa661c5370a4a4ae2658c5d1226d320e34691da935b26b40724c81842e04d2637d30f159d319e34789d307e250d262ecee92305312638b8c1e974b18fc5d24c4783924012622c63f12712fae2578df10de62fac1ce8c46987f2b9c8678c34984f18fc9b149598c8a25624cfc643133d2a9655286471905308e31f8a42950f19045434105820a35ca610cc3d0bdd0416082910297a718fc48f4bc58c7e276a0a9c3310d461c8c2b78c1f28e60d840a94bbd86623ae47f985670d320732434d45d26da162c1ea886897630ff41cc84e493df02744f747138d361c4a1b2c28d06c908562e88214973b0d64826460f8d16183a5bdc2e7236527de36389f683c7123c0f148a3815a228a5bbc4b3225d2d262cc9564963715b49f54af58ba6469218cc31923792b5e265915a8b1f1acc2c744c38172130a55ac6e71a8900c60188f56944f015ca2349ef807227ba406c02f1019278600f8af48ed3049c3b448a3891a228a4e5ca0711ba05e452b49b7a48227024d7c0491a2d253e3918c1e91c350dc4db853315ad235e95785290a3a28ba469c05111551ffe29c852112e9069e4d78c67034d1f4e536859702de52fa0d3c9af0ffe07043e9821f051a1b9c19886a50da6069c3c782791c6e) (q (ReplayFast.packedGroup 6 0x24567f3842721e923b64768adf0a5e23f2485c02507b91f860a18f088e331c643f04561a86a158238cd3830e3113a662a84e8920f15cc243490183f247ba470c12120a5237e46f85fb0bfa435246fd0ab0bf242d2469c05107b9233e23c8a9e9197425c80f8233213d22ae012802101c921c645582ba90d3190c47e47d79ab633144e38ce0830302940c047a3a06a3faa3bbcf791fa91c6638c85350a3625da38cc9870a46355a328c713281117162e28fd3081a3f422e2c4152085158661282b48ab318fc5f34509930e03c45f044db85660ad4027913086af0fd436589d30a1a0acc15a84d318010cde46982ba864f1afc17d8452861730f49df8eda85731c8c43842a18a7214844b8427b9c12471c96341bd8d92527a0c2c27903d628ac127415382a6277c0a98643133a06f4434818483cb440c48a8d72830b09ec0f281bd030a054c36991e1174509ee3218153133907960c28deb037b054c5e2418582a62a1c9fe827b02a706140de81e5054217140a94185830a4c240c281bd13610a860f288df030a06f40f289c50d5e006c36b82812346032c42b919f159e06a44d886491452440c14341e5830a4cc40dec153037a1ddc0de818502a6136c14341bd837a08b40c2801b138a07942ee86a105420ae42b8830b129e27d2185c6af0dae217c3cb88570f96382c14091a300760cdc87687a306d10ae60c28153037a079446582868543061450541e5830a06f40f2828703ca298c51c86af00361b5c42b89c51c160a042f0884d0a2e12f45238a9114a10a1e51c823b8a52296a0f2c9c50502006c35791a3019615cc6ce87c31436148452341d18ad2375a0e7c4cf0d8e34fa0ded3fd25a606160a98185119e07943fa81bd05420c2a0dec1bd02a6061446781e50fea1abc11d801b0dae217c3cb88570f96149c14381d10572073c06d80d50ab23fcc1df9435056604e47598c0a850f054c467823b003607940de8185050e1534294852713b254b40bb8eb30d5e1b5c42f879710ae1f2c4e0832713e10a1e30b8286864f0d5c70541bd83ca233c0c28153037a0a843fa830b864e190c47041bd82a6061446781e50dce1a84357823b00361b5c42a910b0a4e338c71b830b0a1215342b08b65253e19345af86cb1d8a3e0c2e883bf07a606f455a45619c1606a429690051429142600d8153030a233c11d81e50a520c2e67182878fea13bc08a854d0d5e1b5c42f879710aa1efc8858857233e22044de8a3d23060cf4a038ee7253e19446d241e5a656233c357823b00361b5c42f8797030a054c143830b03ca3acc0bb836b0c7e2a02185c2870036054c0c288cf047614243e9830a8a13149c35786d710be1e5c42b87cb0c7e27cc2ac81a91c16270a143c153030a233c14385712a56253a143c15319c6006c0c288cf050e0c2e910863f0a52295a143c6af0dae215c8cf84c70ae6139c065918324a908ee00d86af02a60614467823b0fa6158438c8aa30dae215c32187cb15260a1c18593d50fae1422185c643152624f4557910d0c6a0c2a38cc90102a61c6411d49019c9e15860a98185119e08ec29390370572036c06a8ff3077e158215cc1cf0572240434c93a69203073c15c8d4b0d322d823ebc56d23bd1f4e2b992808b2f131ca4b423b8476267a284c01b0c861f5c95b8aa6854315c42598a91180508ee81b88690da640dc0a98185119e1fd4357801b0476153450786d710ae21548cf881d22160a842848f6b0aee165c9428c608b2f4784a30926724be0efc1fd86970d163ddc61e45098c9a18cc2848b231d6e2c82150cc7318ea0a84a8d423ba06e061429388cf0ada3dbc00d86af0dae215c42a919f0f96442c507823b0b2e276438145978c6a1934a878509162108ee2b684cf0b2e08ec7b545978c9619342848b250d963b142e88b8107a62c12284cacf03523e0c50442a1963e31fc6378508847715dc11d855e83cb165cab284b50d8e3b8c53686e305421f4c0f289cc919f4c649fe926a863715acaaa418582a60c6c46781850da6240448380df18392406480863f173d240606f87c31201233e18d8153119e246c485891d0c86190453f8517158d247606f95530c86190431b8521158d242e46793e312360c6c0a980df0c821e74485491b95fa233e0a9831b0c2e233a483c245216d233e18d81530eee233a46fc61702a51dde17c87770d2a37e238cc1c91cd10d5e0d485588637054c19083570e32237c6f5831a8e330d5c1908153120e1c643208b350a2e2cda38cc7190c822cdc2908b288e330f2438c9552920f0c6c48391ed1e39245606b80dd1879241e299852116990d5e190801b02a60d5c4838185830a3aca483ce0b0352241a1abc3570036054c190891512364ff432189b50c6d246e70581a91f0649ea1abc01b0642245435786d710ae467c8c180cb1c1606a41ab49158d5e1b5c42b919f2306032c70581a9122a235a48cccf30a3a33c248ac64112160f2484484e89217242c299852119f5242e654851d1959241e2fb86d3200a42da482c5330a42354a46fc8690b890d5e8a786970bdd0c86190835686370c6c59f851d16810d5e31f8b9f11be0d5c3208cf5120712bc2b887231eb9237e7368b3285ab0b54a10432191be0c8446f93591cea148461148df91be240631f88ef91de35442998cc891df148473a48df82be233e31f86411a0e) (ReplayFast.packedGroup 6 0xd8401582f905f61a9408983f303820cc413c824f26b23c241a18e3725ed0876196802b05f6004c0a98b7d05f2087418f8d89044208445f48b06863f0cb401582fb02a624cc10e832d00560bec009815316fa0be418f83f317d208440a988e302f20dac3ee87cb2a1e156218fc32d00560bec009815316e10876196802b05f60872110cc5913322fcc0bc87c921d90266506817914b9004e009809919020cb40a9802b05f6088418f83cda5ea4b5218fc15325ea3642110c0990442070410f831f184a004c14686e700560bec352860d114e0f34109460d8132004c09a431f8132070410f832904f2093c024822100260a34373802b05f20bec35288ab217e03942ed831f28561b4432f8613133d0f363688ef281330a3419483f326e61cc2009c02b05f60a3419486e705f21a941e6860d038209e49ac8221043e093c02486130cda09ac04c80130412057c2e3466d86520a344c386cb07ea3fe4a2585108c2719b42588f688c1b3a5c1f9c32d02a600ac17d8794879b0a34373802b05f21a941e683f3038209e4110912b043e3c2402482090c26004c306809924210fce1968329051a0c740a9802b05f645a47c18794879b00ac17c8329051a261c37382fb0d4a0f340e082790442087c596824f129e3c24024820928960fcc38c43cd80560bec1968153079a310c5684731844a0c721e6c3cd0e6200ac17c82fb0e311cc601582fb065a0a340a986e719621e521e6c02b05f20bec602432383924014198926726da0f34043928a844308841468322843b054c10e46698c8a2572328c6510252047c7d446519f6a0484827431d863a05ac8aa4615823a41822acc55917dd159e8b08aee86af12cc89795690f610c9e28a8a3a80571f8c01586170cd10ac63238aec805700ac15882b7839217bc34c82b685631f8c334408181023f6420b90dc8103108c2048fda80570c9c01586f90de60ac432880510e62159c3c780810bde4dcc0728357017610bc30a8f8104d51e3e015865106621bcc3988327065a0ca41b086f91b662a0c3c7834b085e19c40fc90cd031654246c690768f1f0cb4015832906621cc42b386f91b662a0c0c5836110d23f3409490768e631f8c01583270562194402886690e174dcc03883568e0722ac4694669865a00ac19880668ca300ac158858b06620cb43f18066864f00ac3798327065a0cc474b80668c2b0d2c7ae45678de644b2274c4e906820cf45fb44e996ea0ce45c5444982a62b421ddcf091f1d0ea631f8d74874b0e9461c43a78d6a1c0c906886c874b2e3c1a08b7917f50e0e0f8866a866f4e041c190f5081a43c2015c02b066e338c41a43838832101c87d4337851e0cda154c15316f90a4614882a91a710cde19b8a97265d0d5e0f7820a866f0cb419b81c900cd0cde15986990bde044c3ca42a9874a0ea46884291874e0ea467c406782a61e52015c02b00ce0a346fc844880cf0a441ab86e126b2019c0e4943880cf019c1548113865a054a033c35700560a4419b81c9052200ac1ab8337038e0cb41b0811302a62df403381ff1d390cde25a8337189e21c207ac0f508a10d5e3f18383038e07040158357051a445a1abc357070607041968361039200ac54190cd11e20674321934a86af0e0c0e081c7039200ac148811306ae09aa089c4db104a319c089438380560a44159878f066e21c403686990d1e083c10581ef07064f34135438387ea4b0433284388553263c32388fc80570a441dd81b7038e00ac884861480570eec0e0883505220eec19681b70382071c3f1802b03fe0aa415a84e922120e0a274c3bb03820a440db81c70fc600ac0ff82a9056a036439884c7114e0ee41f8936f28321a2c22d93ba85531a6c15484e909ce10cc939402b8ace0ad43528c252212337c1dc8955011a00ac21d438381b2044c1b0818b184a0ee49b784e50b4a1bc4896815310d22df449f83832102147ca754567855229a427443bb85220acc34d87c70776142613c92ec87770a44159869b0d3232343e38afc870716946ab893f0a12417a148c93d05220a346fc883485235214148838303920cdc2c543838fc60cb41488e7502a623b46a1852f10d10aee372927885230a4415d8ca105690aee148856f065a0d8406c80e10cd213942b3838307b60aec1c783910776022c3288e1b02a60d8473a897d16fa148c6a690ca8ca3058ca2785c51ce90eee148856f01b219a42728567065a19441dd88950fc6054c4be43838706301a334c69b0e15194633482908acf0ef43284291936a0a4215dd379224d0a4614887e318090a46196818b0fc6159c15d82b509d2071c34d868f052250d41c7941910d2044c4cb456781c203642b381b703924f9488489bc8acf0384159869b286a159c4deccdf15f921a60a988688acf1a641c18566936b24f4a42499f87f627324cbc93d023126563228952930f05a40b7831e90d321a44ca497d932a19044ad4967a59635c24acc1ff067d25561dc83f108752526298898890f71914686460f90f626621f9c60f123500ae1f983e907361b44015869c927f35ac7298d790af2359a49ece4300e2010c15d493b96321432499d2b51b09026e88d8f8e8057022c01580af03e2026a491c54b1fd9245648a842b083e10947f247a3a06a43443d1491da39e14bc29c8a3a92372d148ac8028922b245421084191fdd)))) (q (q (ReplayFast.packedGroup 6 0x271473e86a322a62fc46848c570dae382c7d38857019617846ce90991aca3fd42608d76850f4ca44e2828713be1abc3148fa6869f18fc009834e8c5305d48af434f93be14a499489c51152215c3e5919f1c16460c0d494e70422543c4fa8e7d22be0d3ca7146178afa28fa309c843299d18363a280648c07442c3df858e8b3b3da494545618f82467c2f28ace8a530cec912450985d6347226fc4e7054a139478780e2879b17741e644db85e2137a261c0251f25097e160825e8873132c66f43d58e8e30621e2c4c71cb90f06a898ec48737004ca8e439580ae130a1c1c013106d0dee3518b8486cb02b43f841038ba2040a1abc0491051097e12f90ee8063108c018402b8056147429b8974869b180c66e4347898e2c3a18fc56f03260c7a19dd3fd051f0a3c3219308866307ac314430b87aa0f0418542b7856e14742998cd0856f0adc67043238d4217bc34886fa85f7131c6ce82a505f50c7e6d09399098e0bee4938cb501c50be61a6822a85cf167474442bb85da03e4098867c856f14846ac42b586aa1b241bd42b3802629da155d19f26e90a3e98b89b0848b0914299938e84eb0d1c47d4245969a148459740c58d8e03146c3421f8a52252210ec727057507365458649176907267f184391ce9071e3fe8088834f30f458140db834e2a8206ac0d501b600a2044d143164d012e025808883831a645024135826a342a0ddcd5f1a7106de0e68331056606ec2b041a7834e14dc28e88f2834f23d42928ae4826b144c68041138e2e0f12082ca5d1476144c524402b9aaa14944c2401380560ca4146801315c6087454640af9a620eac6854013820a004a015c0af005604148e98012820b4f5401540d9809a4a2a057c02b05ce004c196870d0e2e19745e7402b8056466c01593c5002500ae057802b15c60ca454681b7051a1cc2057c1c100261c5c09a81c100560ca400987170dce22b414680af0e620c8c0138364815f0a34194821d043d00ae0e086a501b2004c57182e7051604141478113034e06dc0e381c9056a00ac8df80ae8057004c14582e7056a071c367832d0d4a26b426d802b0dd2373c13a838283931bb496282aa834f004c367828b05ce07043528d93151a46bc37686f903ce18340d389ad11560912089c01305160b9c0e081c916a217bca3082b70dda174c2ea8113063e0392147c0d9020a07044a687c6820b036400981c1020a2b8c1ab424580a226ba0d3c39b002504160e4810481b3069c14780d90f2a0be430b81c1048a448a17cc0d905f6069c06c82f90f290bee30b879485f307040e48c4728c21c2a155c6f9115e00a41cf83950675069e0e082e7034e1c5c09ad23f0269069e17c86e30382069c0e481fd05561c5c456882705f5069e0d3835781b21e52156cb830411069e15694cd034d0ab60e08c470d8e17bc8918697223650620d3c1c1188e17bc7af80d905f2311c082946105ce1c5c2f7868b134a448c5c185d52a921a5c37186a5034e28746108f8f0192233c156866685a307d416c402ba35e00aa0e0c2d106ae00ac8cd81c0873703541cd43b7852237fa1abd3c503830b4406c8ad103820cc4284432399161cc217dc91d1ce90b4617d82e705a10bee17d8322868734e42958d7e8647036456842e990861ff42ed41a782d605b42f640e180523fe405d850a81b303641968ae302a503660d380e10c2e0362089c0d516fe079c1cd40d981c203640e48113020a311c369894d1809044e070811322450ae68df8d168227044c07080d90c2e09160e482e71b26014414586c9020a493a06cc0e1224603840e4811305ce364c06c80df048a0144a2d40d981c2072408982e71b26014415c8b510de61b4c06c948101ca02ec2f7865f28e24d24a43826a81b303840e4811305ce364c02880d918410ae6070912302261b2407081c905ce364c5a886ed05161a9402887fd0572037c12283d88573044c14580e116a21bb436481c905ce364c028924f0d4a014406c84e1187a1a72070c1a701c108760db873081c3044c008821d15fa0ae417487d3165615cc367828b0d4a0c8c07080d928fa02141a183bd090e0cfc77b434396f600a2191cad706850ba615c8afd02260874174835706461a9437586f918510c8e367828b0d4a0c8c8ce8d9306861bb40e38ef70ffa0cea191c8ab19161c0c191831f1a2e012407243578d9e12c465283570d4a19b21abc7b105161a940428489076e0d0c645832318950d0e352919d1b261bb496293e485d30ae4089821d05d22dfc0f38085015e364c54680d50dda0e6a15ccafd022608741ab857316560ae49c180df1fee0d0a1abcafd02261b4c3e385710c260ba41ab47c784d642dc2588cae8f1f12cc2b88f5c86af49ec04283568cdb1bac37c89ad233902be0db86a518e22dfc08481f103ea0594057813f258a0e6a309cce71a450e6e367828b0d4a0ba4638810902e622bc7fc802907361442306ced3073e52c22acc665040d0fce36982a1128d0d0ea5e919c86472c6c2ed8ed2863f0074060810f196a38f4154c1731b9d08860428906839f167436391df039e1bc4494421d865a0b9c0a940138442087474b8013064604d2110c32d00560bec10e81531d2e08844a68ad0844300ac17d832d02a62b4401582fb043a072417c8c47020a301210ec32d043a004c01582fb0551087610e832d0026) (q (ReplayFast.packedGroup 6 0x1d460228f688c3b34644b64453880642a41c384d9023613bc54d8847203e00e423383af0fce1d7c8f8874d295a503c85584311f850ed608d85a512f642c21d6c04502564dbc22d412b808a4c541d684331e9204aa1d6c045096d04ae85987e30c3a237c00d8954808b3b5476b83b5087204ac85583ad0786014427083cf223a53c48a688ad0a4e0e0c105834b01ae081c3328044875b10e476a8ed72152525c9b7868d0d36131c2299003276e10047e192850ea205c40b790b118fa0eb23a8c68d08a6131c7f4893f0ea241ca49fc16702ca42c41d6c5ed127e0a1c227412b88c2136408d812b20e625dc8548407070a36bc858817302da05c416c906720a602dc27d80f70ee61dec3998771075925de095907309b2046c23690ad071225dc4ff8fc3082a27a24ffc12d069527b620a89de92ef11b4856812b20e61364829897309f60e2408d8daf295a42c43fb914702da129ea7d90668257046c253847b078611b41e7901f215a25dc8a5812b1f86414c20a84fb13bf27b4a07497786963f0c20a8e74894f046c854816702c2058c858906720a613e441d8f16876b129c23084d9023610e44bb90a90b2e525c4ef840313fe10c47e18033140a04ac0b8816f20e642c463e85ab000e1d143a487330e6e0ed41438544940b3f0c019811b20a63fa40a3816702c242c483384f929f61dcc3bd87330ee228241da49ff887225dc85484a70b2e277c201949708c2136408d90ab070a27fc8298fe909f6281485884990fce20441d6c3ad14130a1c2a04a0582ce3aaa4ffc11b025627f683989e99b5e267a4efc3f92156101c50989d389f613d4829899f82e242c24bbc439094e035c06e83c3079e25dc88e914d0cc201124bbd0ab1cea25ce20990b28b7f25cc2df89768ea3100c23084d90066001c3a28733075e0e1c92b90ac894f12c42b9947d0de63b5476b8f708237267c839811b094d113600988e082371134857811b096a267c839811528fa274a08dc44d215e04541a5899f20e6046c81f804300261d44470c0e701c6030427247518df21d440c5411b933e046c839444d889a267c839811511c23c24009835713a740fc08dc11b139b058c82948e1933e41cc253c163094d11364e6844d094f23847e1444d933e41cc0b390b102c2419c4e69053094e42a480f8115008e01c40098403085e046c27c90ab207e039c1e191cb1e0242b4232844c939b267c4e4c16320e5271e05192b100fd27062138fc2894f129c4dec41b216526d60b09072894f129c80f480382c2419a253c46b0146267c8398803094e26c624789af82ce42c2401c80324ca21424cfc9af133d1d662358758935f26bc092903e935f04a47e18115008602ec4d6c01301c51d9600980e681f3428483990a701f21d924d2d00f20cd267e08f90528c5f004c075462d8c5a24943174999891642b24cbc46108ca4bac856498f89de52b24c3c5a92161261621290b292fb10ac859497582da419a4b3d169213d25762d590b086f338c471786fa85f30be41bc49598036382a480c01110cd186630c89010cca3f8a3d4c57f0f51255668a86411b2925361758dfc92933ba41438b1c8137026c48a49478ab6115a064c6970d32032249ec2f1050d24ce00992589253007ca7e492580220a1a3ecce1f004e55ba2fcc3e30bf207e40ff88df213a42cc3ec90da8bf33f5c2fc8fd4923b151c2d2491980524efca0a4821816a152c410490ba6fa054a483c6b5058e50b48c9462585020cf49e344c586721894262917b0c8e4434433873d01564c12482c2ff1a3923f636b88a90d5633aa3eac719191a09aa2e2c5c51439041646b810486931f541a48bc30a562f82307c21f0c1d23ee3d68324826b04d467c48f599d233bc3268cec91a745c42e9845881b3014c06c444f889e27246b04895823e04847df435386a610242118fb88fe306bc3f84869a0620fe23f8c01316191f561a489248e633dec5ea4499a41e47c427f84992ace4542227c9c912cd0e8681783a1023604947d143a1a05e3e6c7ce43558faa2c4a1a9d085082e3eda093d033024e046c7d442ef803a242a15ac66522f90866802833a841f0bac968886883cf17dc19d41dda2060cea0c3d223054d01b6036954d030d01b6177826b030e083c03682eb03ba1b2415a8355089e1be41d081e7052e02ec16e41dd86a60bac0ee41e780da33940f3821909cd083e13e820e84331a34398420f86a60bac10682ef04d60bac5fe82eb112a227c0f382190fe2083a44ac2eb02c603e20c3c35305d6371c0c38894919f008c00e81d4915f42ac24c90b0912b466c38c48718022443230bd3bf005222bc909865c86df0cbc1b792f287e315ec30b4319a91e0fc4a10424b8632092a3e4c6cf0f91197614b865c90d30d4c0ee4837a6e6518493048358c9a2712414c6cd1d8a07ac79241e583ca0cea412d1710bde014c45747f183aa533c9ae47d3982212123e4c29728d917864938ad683bb09f42f081dd25851f1e779845c85f3092c127819705f11cc634d92e88e070a5c05d87028e1b0e2c91384868e17397c126415782ae00a2381c1eb266d1bb69f689188cfb0a547fd466d9c6e2564695465d89a627f2314c9051995178607c816323a1113e14a81e725d10816123920904090d3e2278ec0843f087c9cf428782a6006c009863f069e14a499482870ae6) (ReplayFast.packedGroup 6 0x1bca3a434f8026313213ac0050b4e02a43a8846b094904ae206924913a652b2058d0ab081a123400285a701620e4421c90ad17aa407c0518465069e12947e1880504ea49244c740b189b242ac20680b104ea3f0c054812b0152103424680050b4e1d44252901f08c20eb213ac4d921561034246849f000a169c08d89d3142614f437083c30792204485991f1295a0fb485685f50b7e3c0409b941c81631364855840d091a127c00285a7023613bc29e88110f4247c440294ad215a09d42c880b084eb3a042e040b188ae3c0c230901f01461292022c051000a0e3c0588fc3085e01c472d8045215e26145a48a12808b02c47e1842f071e0144038812d005a011400281d30b32447a058c0b1203e00b4028811b1daa3b5c02e8755215e53c488e86cb008a13841e0846118a209d4116838304150f06016804509c24474a7886cb00a2001476b92050e460f0461847558162407c1a7846108ca4afc856434f8236109ca07874d0ec61d2439a809d000a169c252928d136241ca058c11b0e2242bc0588fc30152109c1a7875081631c448578051005a3da42178071008a32544c28e74805b0e3c02880050b4e046c01180b10176414c016901f237e3da438890af08a6396c07b877b0ec61d447e18071172e0f7417283fa8ea31c448578f69000a169c0548427094d114e08d8403085e3f0c0548452805b02ec82980bd20ce0e3c33a842f085a3f0c859802d215d19d605d9053016200142d3811b1cb603dc90f91470f161d24946907322963f0c4be940e8baf17445a2412b825620121a2c0050b4e046c1a244a788c211d44cc84a4841b027408d92a1281d078e4e090ae805b00b408d84290012503c23084650e8642b40ef94f90a8e3c0201cc17f09f60f9c3c34009a81e02744ee4005800a078c00484711ed100260048039041a3f0c0378764876b01bc135420d8012100c80f811b281e1d0c907805d000a0ed42538023003a009405d80bd20a6419ca7d84ef0bae004c106867511a6554233ac0090806046c02e83b508c239c411681d5250a3b22253c0390bae004c8ec4005800a129c80f461d8176004cab94005807200148e683b51f8642a4856811b13dd129e0248039000a02ec3174005a15a0ed48548009080642cc00280490086013c80f8fc3212e179c60443b18cca4282002d05303c6002401c800509de13e427d90b1215610c41d88167028d0ec6455826b0dbe1002002d053215a129c08d80090806078c21890ab295a1fdc8a394fb20ce0ed48548039217e04dc839941b01ee0af400283b10b13118423385c7203d0ec60048403295a1fdc39b87f30e660ed4854838702360ec4143854302da2572253d053076a42a400484030072046c7e18033089a1d0c90794fb20ce4a5c85f444d9f86046c03243b583c60024201811b086610b47e190ab076a414c27d94f7215a277c388901e83c742bc22685af20e6078c4d7444d83c642c40b3844c88d7119480f444d8012113423543e7a3e2483c1f3801701ed11ae0f190b1286611aa229c46108ea42b4245885a83c742bc2d4857703c642a402880090072046c22990732266414c27c8589094e3f0c21781370a1e25ba253c4030236129a2c4c11b241e279440144a781521d0c7604453801200e4229876502ee3aaa235c11b11b5114e0f190a9076b00e405d804483c742bc00484030072046c1da90b10b52123c229907303c6414c8e68fc3068b10743a68763017e1f420f1c0ad091e16a408d84f9094e078c1a2906713ca1dec3b1846a868b046c05f84a502d6201451390a7243e0d1407d44a7815a1d54403846b817e1292229c803076a42c4857816320a613e424785a902362794081877b21561dd42c485470a96458485643b5876a10fe0b39072876b0e8c0048039076a414c8e6843e876b00241da8fc3089b01bc01c8764876b03bc0bb803900ba051c3b2412b9f86046c41141039076024a05fc46108d604aa004c00921520ed47e184211cea00e400480bf180a42dc76b858b22e24ea49b986990d16040c9bf43b5807202fc60290b7001204b41da821522e10ed673a800902fb42a406ac41f216502fe74280be818b16ac33a8006817f00e401bcf5512c100260048051007218ba004c0bf215600e408d8ed50046009406080bb017a45b4177905320ce11841da84ef0f9253ec3b9877b243e451c93287630f16085428780c50a1a15dc3608ba3180a4e8406a904900123f0c8a59073114642bc23d901f006e027c9e5817c80131d2408d84150012503c857847b203d0ed605d9053017e42ac27d8973142502fe02880391daa3b5c40b8045017e446c2e88b4528561afc85b4045802655c201cc039215e01144c28a150072037c85743ad8236503c3a48735075a13ec829816320e616bc94643ad8236503c3a487370e86483c4f6853d215a16bc2d490732162058c4a384a720a5011602280392302011401c8c53008a00e485783c317aa10bc80f8fc3023600b41d6800f21610eb60b39432808b0114294412b9ed2407a06fc5af0b5226bc8394045807215cc1e18cb3089900e602284b7025642a41d690ad070e011426c811b08060ed406f8f69203e00e423383af0fce1d7c8f8874d281e3f0c21887f9215621e482943b582560eb4856845326de42a4022811b076a1fbc30e8751203e119c4a9851d12b5))) (q (ReplayFast.packedGroup 6 0x4b748334009a15a001481f8fc3005e046c004800f215d017e002903f02c605a44d290728013001481f8fc3005e046c02f8009096e100c05080608013001481f802f02361184238846d203e42a4210800880bf12cc002903f1f8600bc08d805f01431d0c8f894f7215201f678b92bf21550116859807d1f860114105407d845a005c03d80050866011c03e88cb09662b241eb884303d101f603e81ff1c7d01f611680170ab207fc06190a0808b10ac0518fc303fe42840508005207e00d4022874f00fa08b4061c23112cd011600b80a31f8607fc219804502c205ac07c407f82da42c2022c1df01463f0c0ff90a10142001481f803520ce02d4022822d036a01f43ab873904de09440a7909f060a08aa022c005207e419c8f8801701463f0c0ff90a10142004c2198053006a046c061846100fe1d4c3b587a5224a136486085dd0089030e009819b03fe0d2c21980530c2612dc0dc843507b237941c790ad215652b427a90b102ce05cc07c40a3800a40fc01a811b001219243db4017a15e028c002903f006a046c06190a90832137442887590ea6005c32d40c3a15e001481f8035018642b4232848b130a271a061c181071e42bc002903f006a046c0618151216216a424789c71dda11847e19163008e10bc8a041518302030c857800502ce41cc2d7820d1f86011c217807102a2050a0c0d0af21561234002903f006a10344cb89c68187001406181811f86040c4c290ae8187100c0db92bf08060e2c27783e107220014230846d08e611d480f81bf20a6078c0618d9d008e2c041ee41bf800a40fc08d94450ee60584932912920e506de1c88e5707150606201838b084e42bc88a846d0ab62ab425b41518a0a0e2a09bc005207e52243b9926508d244a2095c005105a40fa081c391008e10cc8a240e5800a40fc05a905301ca3f0c052880d0ed21e04854815101f7151c88a40e582ee00140a19053207e02d408d834b215220fc3b3920f181e53ec85584ef274903160558ea2818342cc02385a7215e0f741ec85dd08c2128c40287a5008b006c318402d805a0e3c022842f07f10116857802d071e01141c590ad017e3f0c0548005207e00bc2d3811b2272206440240bf88c211941ec804d203d01168578fc30152001481f802f0236100c03087430e92483c39a85a7000a40fc02190b10b824ee44e640438236059c0bf9072805b001481f90a9215e011482980b3005a3ff4839402d805a011482990a9215e1064002903f09ba0e2c65b90ad09f2118c8588ca70b6a1202016cc532152001481f84dd023642cc370801b12d10016002804320a600b4022c16302e21702016c0452156010c82980bb005a001476a8ed7018203141fc914d2642140c8e680be818b0114855802d000a0e646f8834e818312d400240bfa32a082a021c045215600b485480050b4e046c0218025017a419c05f80c11f8600cc06290af089a1d0c3a4920f0e6a53ec4f28e5b216212bc2db8f6920e64a3480f40c581823f0c02180bd20ce0114855802d2152046c76a8ed7068a10742488743216a483c5ab84ef29f503060218005005a03046f88765018a01bc02290ab000a00b405e80250cea0fe480f8aad0ace3da2062c0050086030401280ef008a42ac21881d3229a535205fc02d02f9010e01690a901aa03bc02290ab005a001476a8ed7017e03147e180430026038c075856f26421394346869b00de400a062d073005a42a400285a70236017405881470e921cd4946901f009246fc7b480e501c610e438981b6817f26bc05f9067000a169c08d84f913ca1dec8a387710e9214f426c80c51f8604dc3b240c5805a42a4002811b1dae1074a0790af203e16f48df8f69171255ca05fc16102da42c427c8045215600b485480050b4e046c83985c1017e3f0c01980b1018a1d0c3a4920f0e6a03ec0c082bd06c6054a05fc0430862284c990862e816300cc0034045805a42a400285a70236101c02284d90162414c27d94f31022483c24c94fb12ea42c2058c045005a13648548385080e046c0b189fc808b011480f80b10c3a414a058c529000a00b4854840707c6046c27d80b1142612bc857843702061d94833813702da1702058c0ef07c60f0400240458a5200b4854840707c6001402290af095e0fb401690a9080e046c8e68fc3281e1d0c8f88f17133d011601690a9080e00142d3848d017e028c1a284a51f8620148e69249295e414a016c0050b4e046c028804513d6138c2b4901f005a42ac09580b1215a4454aaf90af2162170445780a309ea44cc82983e7173104ae00280450ae2138c20180132a0d00b600280450ae2138c37c8051071e00b41ef9571025650e2058c04513d6407c00284e30b4e046c24980b11f8647343b29053026e41cc04f80388163124c02289eb203e001408d940f13da1d3427a8763216209d42d990ae808b046c02290ab016242bc388901f037e42b41d68fc313a627b21d6c3ad008a42ac05890af000a10cc4ff83eda0a613ec50983c18b32143a1d6c045070725cc85541bf816253dc857412b837e03aa058c0452156046c246840d01620e0c4028801250e04ac85683ad203e503c7e191cd20a613ec1f343ad88ea3da21c1c045215602c41a7840d091a127c00285a707063f0c05484a508c210f4a3a4383808a42ac058834f0eca04dc83988a308c2) (q (ReplayFast.packedGroup 6 0x40fc0498fc3006a419c01c8009215a01e400390a90016125401680931f86001481f84dd070e046c20184311b5e42aa01cc169007100d605a854b2022448477f402d800e42a40058577001242b4002903f006a13bc0168fc30082010c85583f907fe0e6401c8f050dbe13740b4906708a2152c68d8d28808713d4005404188620112016c00b005a010c020404589ea42aa021c403000a40fc9dc804320a50106003805d0081010e00490ad02d252cc02f40419f8642a40058177000a40fc08d81490b56137421089451676250201ac03520a6010c8508665216a098c020404384aa01060b790a6806b025c00490ad000e42a41c38005207e00f403c811b01665224424802d1f8604dc80f80352142094484f82070482494201ac18d03fe425c0c8909f047a0892016d1470e9204aa003c04120a6001481f800b006a522490f878b023600b4048817f0b4e001c2018009215a04dc80f847b096d00b6005804120a600d4002903f01660024856849500f2046c6069165013e00b201ac4ef09fe00d2020c009215a002c24a8005207e16ac02081691042419a020c4ef09ea00d6a7890aa800f002c08d85ab000e05fc04f80ab005b407c85082792555001e3c492650e22001481f800b0b56001c7e1901f242e10cc0228a14800f00bc003928905a5002e0bb8009215a001481f90b10016124c24590ab215e00d40168fc3005e001c3a1920f008242a42168b87071e414c72d9488808305dc8588009215a002c24990ab091642bc01a8005207e00b47e1802f000e1d1439984dd070e0ebc221900f12e900b60bb90b1001242b400584932156122c8578005086200b485481710073001481f84dd02ee0024856811b20a6050c0598f090142407a01ac005080625f47e1817d005b00b41a5400ba16205dc005897d1f8600d485780170082407a01ac00b12fa3f0c20190b102ee001401a80e5215100d606a800b806a42d403f90a7216200248568079000a40fc0058fc3005e029400380f90e92095412d87352142012c021816d203e16bc833823d215e1da495590a8801700d485a807f214e42c40bb8009215a001481f80d30016031412a90a103fe05b40b8909720ce050c05a8039069642cc85485e7070e40441d9875f0edd00e6002903f216200d485a80d302da419c05a817120a605dc08d90af002e16bc7fe901f007242a403e90aa801742c40bb8009215a001481f800b00b642ac08190af002e407c03e90a909ba118c051410380b642ac02b90530a0a001481f94ab08620fe48548f0509ba22c2069c0ad0156034a062c035216a01fc8538009215a01e43cf87870236031442580d3a1421994857404b8236005c06283b0806b01fc85390b102ee00248568079000a40fc08d864b04c6012c85480d3203e00d404f8017020603e47e1834b028652ac855805b0712126c24b85f90f0e031485040f980aa03e2081c005207e034c80f809f009642a403f90a704c642c400490ad00f2100c0818fc300aa105492690ab101a2e1c82941038806034c80f8017000a012c85490b102ee03960238071028652ac1c140d3809642a4858817701a6040c7e1804101c9040e21380e481a701fc8538263001242b403c8005207e034c7e18055005e029407cd1c3000d034e02590a900fe429c13190b102ee001403e90ab00b6034c072c711215d034e00490ad00f202b42d795050ec6030e2538bd480fb10bc5c387e0809701fc8538263001242b403c8005207e046c26e80931f86012c00580a1203e035403e80a3801242b41c38005207e00f408d83af0fda1db406940a188ce218a025c0d5001242b403c807f214e098c0498fc3000a40fc26e83a321620284056809f015642bc80f90a12166012c3f391f11c0a42ac21881ff23f2425c2c584ed185d012e00490ad070e001481f84dd007a0ecc1d785e708c2012c84b40a1801242b403c826301263f0c1c38005207e137401e924d0fd616241d7409380aa108405291c3016101fe0b990b080fb11842e34041800a100c20c840d1e1242a4855802d970e050a007d1fb0b490026049800f203e0024020807f216201f48338005207e046c043847108ea540485790a9083216a426e80a10a7a151427786d3005a0412050c005207e02d408d8813238220fa049c00f203e0024020807f2162001481f90ab09ea021c230847108ea42bc854809329ae25fa004c07f2162003c80f84410012529c857407f801e407c0508475215201fc21f40a1a94a003c04ec087203d01fe002903f00fa419c05a8ffd013a42ba03ec07f001e407c220807d215e00242d4848f000a40fc2e3846108ea42a420c80a1094a201490f93b902d2414a050c07d215e02b44da40099f8602a4004407d801e407c220847100fa42c42e38fc3001202944da407d8ab64752007c00f20e601f48588975001e41cc03e90b1002e02760b880e4801f1104007809d135d003e05080170862003c8b040a1800a005c08190a9139a42ac002903f135e4ee48a48f1680fb110404e8005207e00d408d809f0b56219400b817f08c2040c3c590a9249201f2007c005207e4afc23690a909ba0e5c8a683e1071601ec267800f0142268a04ecfc3013a0022050d0b1000a40fc85484dd1ef62ddc2258ec5180a49f46518287198234c421085ab1f8604c4839400f8a8e001481f811b0ab6) (ReplayFast.packedGroup 6 0x44aa022c4b50b3627dc81c895e80870bc4224404187de0cea01ec36d0bdd00e6454945110ad00de3588f3a806b0ccc6184031806a15b43798761002600c401a86f3007a20dc38e872508aa00e4121801f208e00dc750403d80462afa01cc0350de6090c22a904702e64e2201bc29300cd00d602e8043006a00c4372856d007a00e4017904722d201047be8045006e0d64996404380ba00c401c80350dca15b401e802f0fca1ec402186a31cfa13249b0822123fa16840cd800f23ae1b04033405d806a00c4372856d007a00e4017824313721ec4021c4b126ae47a424340398ada00e49728836807300c401a81b9044a2bd401a81cb0f5a20dc0ae8042806b00c42b680350d4217bca3086990d16175411281a702ba010c9724035806a15b401c805d02b64c8c17b405d8ada05cc0ad856280971fc45f34039806a1b942b6803d08aa090c2ad80450072007c0b988fa808b090c347804382e60c9201cc56d006a1b9401e82430ab601047be8455006200e40b3859502e6167c5ce832511f6054c34c8043008a012c1e3804724ee0fe40fb86db0b89012e2cf804502a605c42b6848924a246fc64e869924ee0fe40fb86190db604fc08c894a808b12c41fc86652a95010e0a98827008646243ca4043a2f21c62020c6f70d0e455201cc39f0dca15b401e8243073a00c47be869d052600de8bc8066806b15b401a8039006d00f63528f3080731b9418b855b0df61a941214037806a11542b680390b42165401880350ada115401c839d044a068c00f8eeb0dca00dca388173289605c49ca86f72a52397c0a986bf0f2900de01880350ada115401c839d044a068c00f86e5096211b40b9944b0b3e4e5437b83f91cbe00dc35f86cd00cd00de11281a50346008c00f8eeb0cbe00dc33540398dca03d412186851e6100de372944b073a059c0b981710b3e1bdc194869d006e1394075403798d600dc36882d904060bc43d183a111a100d62b686e5006a1bec18a8313062e2f6426484d5007a44d424384b100720f7201ec56d006200d437286fb062e0c4c18a80850073007c04a40358ada1a1417b40318ada0cac3b08031065615b43728039006a1bea01cc32b0d0e512a01ac279006a1154a29832b049e111c0419086806b00c4195829b289500c6018856d06561d82018c013048500be013802103a900b6132864b1e75005e7f086152105002e19c887080130cf479d400782da03240144005801242b40058007002e42a421690af005a046c01a8fc3000e100c002903f005e002c00b90a9085a42bc05480610e9a1d8c00494d32159005e0038403000a40fc01a8fc3005e046c3068005207e137408d80351f8600248568387000e00bc20190b30062425c39983af08c2119c983901e800f00d47e1801721521084003811b000a005c6df903f215213744a080351c31001e0039073007a00e44d7403d802e05f201cc005207e00d47e1802f0236019400490ad0072005c8548387000e41cc3a1879b1c5a200a01cc00b07f2008400b90a9001242b423084670139005e005838f1cb600d47e190b3007242bc00b90530e22407c2158005207e02cc01a8fc30236503c3a1920f01ed00e68598005207e00d47e1802f00160024856811b091602a421480610e9a1d8c01c9053170e261c2554039823600d47e190b30852001481f802f015201843a1920f288900d60058009215a001401a90af00720e3c2178e5b21661094509803d08ca02fc398901e807b002c01c842f071e396c00490ad006a42bc2458005142600f46d080c0807b010401e90b08083002c01c842f071e001c839804700e204c48298e5b142600d48578005207e046c2d493b9195a1dec7bd877119764d042a1403d800e10fa01cc035215e00248568005207e046c854803d070e106423184dd075e1fb439b90b30036037c2a24035801610c40039073000a3b5476b803529e24474023834b026200e440b821526e6246c0b394be80733dec6d084b6806b001c83989cd000a40fc85484dd001242b41c3803d001610c4003907321661f8c20f8035203e119c1d787e7241e4ee44d740358b8e540400d8cc08017001c8398163001500b6230846517aa407a00bc0071391002e82990ab09f6001481f8009215a046ca22877b0ff625cca564007800e005c80f80352152002c2308bd48017001c016800b215e16b42bb8177007217044c288b28073002c00390af0b5a02b400490ad092a01e41138007002e407c01a90a9009a00b40058577000a3b5476b803920a601040218045216a095c12e90a1236a427a021c007215e42ac2068009215a0e249248007215e010c62d4045871e446c1fc86cb0c1605bc2818f0b0d3a36ac0868b6d0f5a066414e4041800e002c85785ad015a00248568805227100e6002903f000e002c85785ad015a002485684950952201490f93b8806b001c00590af0b5a002485684950236118c4de80ad094a201c39a817e805b002c00390af0b5a02b400490ad092a001481f8403005a42a401e838708c6129440287eb294100b601690ab000e005c80f800b215e16b42298bd4805b100c0038017203e002c85785ad015a00248568389005a42a427a8c5b24922014061402d801242b41c4800b000e42bc2d680ad092a118c25288050086492462d4007805a002485680072152002c24a8079000a))))) (q (q (q (ReplayFast.packedGroup 6 0x1242938e1283030ee46df417f821e0a5c26386cf245613943758edb02fe130c3058b2c82ff131c27286eb021e1a8c22292c482ef2a6c0aec6f11375054600e865d0d9e134c087816d0a150076009801d02a2039c1e1852881330264471401d82a2043c14b8025003a008c367801301ce138c07082fb03d628b2086c895021905461788297021e373c012801d00461b3c0b980e0806b1c5c00986e30aea00d20a7c9490287388471186fa825713bc5a9857d025504367d5812920a1037e7c794111229036eaba8ec881af0434787402b81be00ac17e80db0a42035c051802b01be46340c4817102e6060c0a3806f03fe079c73a40df814601040a180df02a6035c2b786a3029e35746428d650c8a191c0618cff15d221548d0894f221615dc7b28c36829f028c020832081bf148406b80a3029e037c320863f03da0104512414f8146035c16d8a1a81af028c06d851701ae053c32283ef19ed053e31f80d78146036c28b80d7223234da0a1c15312ae028a06dc0d70146291c31f864107de33f206bc0410147235c009802b0036036c06580a3029e271406b851d0d5a050c8d181a90506079c29489f11afa10e416a8b3c81af00ac06b81511bc635720a8c02b0c8a4bfc67f414f8c7e053c05180db0196004c00d864102a2147435680a925f6468c21c8213050601fc4f8415182be33f20a7c0a323da00aa0a1c51d0d5a061c05440a381b6032c009801b069a091431f88ef03ce06a4153879310be22a415b88ef03ce4f540d480a30c51036e0a780db25f61f0c0a1414f81b6079c0a781c51595036e299851d14261e7428e853314261f0c06d414f8f8630740a1c34d0c7e050a06dc0db0a3a4bea06dcc27162d00ae00d817702fe00ac06d91050026161c0f381a927064e2c3ce80cb1e35036e020817f02ee0a840a8402b805605fc0bb814f0b0e4e0c1e486d30c86499c06d414f82fe053c0bf802b02ee0b3c02085b10c82149467e402b805605fc020815c82ff05dc31f802b0ffe054616d815082fb0cac9b4816d25c105de6918ce70da60104135415d9aba14944c6415191a21494509414f80820fca0a1d37b1ce904fe13389f0826f004c054412b8af2295208dc71d2459046695d89f0821b008c5cb82ee81232e5c2e3405d80ba0244495892d0166190c47441059d3a12d437093ff0406481a040c01306050176048892b010224c4497892d00ba01044f840818102024449540f780221b5a040c54d11d2190c496405d8c7e237431f8013003601748cf86430102032446688f711d24aec34081a9019607744cd4081802614a431f86430da6169c04088f711e200c42b985e1183a0f3c15c40818c7e2374195852904f2071493382171f06093c1df88d107f61c4407b405d8d52006c931404591c213b2016c8d1008a017438f8f8d11e6112c47c83ff0c4e0f947ba90d31bce466c17f802d1ea223fa016c8eb11ce23cc35b833d005a12cc0d0405d8ae20682022c0450ade1774082829f09be1a347c440458e3e177414f88d1120a04141eb919b04f240247c68671008a1be422583ff0f463c247098070808b3e342ee83d711a2202434f894f008a0afc1b090df00ba0dfc04083ff0c2221a2082c2791a5502561a9809480ff01fc22c40b1884202c2081c5d9243903e6178867c81ef100c1dd40f589a224ea075cbff0685039620188ec81bf010473a40d5aa863672069c6e90bbd03060628e7501a6466c06a80df01820b940e2832b04f2093c23d8cbc81830e8c06f83cf07a60efc84d82930dce1a84020803100fe20dc50f80c101ca175c41440e581ca040460240c18186215488588570e82467c00880cb21fe465c86c8cbb197e030465c40e58d42004447e885522161b5402086ab143e03943268a1a81cb008c38085770fae44f430b40d59cea035406fd3fd0c6d035673a80c501a60a4c06a85d10ba6162ca30807f24ce037c0fe81f124d2524c24381690df245aa06fc405236103568b88e7481a7466c06480d31d8a162c0d480df01aa2b0206fc01b11fa215c8cf92bb182a190c54a40d381a606a40648a1f1342035400d8e8f0c86305206ad19b1ced034e9b9919b019208a4020829f1f0652e41998637079e287c069826501aa11ec23c83230cc2037c17889a1045e40ac00888f481bf466c60240d59f0632f2069ca1913f628744f386b10672006c39e40c9a6e608ac93840c59cea250c05980ad02a62ea2061c01111510306319951a805b32240168670816b0bacaa040ad8e4a177a054c0b516c602b439280a90bbe2d742848286817f02b40549041121102d60568905015102b64e28c2b015a2d7c17280a8815b02b4054801b16c602d45ae862704f22cbc90c953e816b006c5b180a90167071460b40ad81662d8c0a985f5016602b45b1939710aa442c42e878316ca2c8c05489c50c9a18149a98641001644340eb8b3913e20cd4018925b0d9e273a059c0b30e3a0b0c5978b4d0a463d5448440b39eaa02cc1ea921b23c902ce59188cd136e062c51980e7122240ea056d2290a9a02a699c8a7a81471aac0c340a18fea0cea04ec09d03a1027e6ec8f7308163d9a04ec59302c2059464194e0812f006c5354095a11e422c2058fbe8097012c547409388c214a2048c63f125901fe018845e80fb1c6c795405fa4760a1a02ec665096a171c0388e43003e) (q (ReplayFast.packedGroup 6 0xa4c3fe8b0308b2065c86240758122017c1b18153013a0374446807500f201dc07085cb0ce619dc33c80f710ae467c3e5881d027e1a847c180d3035200f457a8553258e0c44151814100623d3444d41418026227209fc05f00ea01e403b88c72792229401888c317da155445d8af311810386048805f06c6054c04e80dd111a01e403b863d0c86192c07088c7113204fc42b80c2827f034c02f807500f201dc3e5881d1ba62294195803111862fb42a888bb1c662312070c09100be0d8c48540dd80f201dc3318892813b024402f836302a62f44015405f8122017c04e801b01ba038494c88a081bb024402f887f050e18fc06188c91df60372070c09100be030c008809d10fe231c77d80e0813b024400d887f23561c942ef813f00e601dc04e808d22d2408a04ec87f26e61c942ef809d00f201dc57a845f044a431209fc09100f201cc00d833b0b1611b4955902c81c31b5c355888c81bb4b8c446409d8122017c04e80c301ba224a04ec87f013a1c9403c807300ee177c8d5937301c2089481182612189038600d8090813b0244143805f01390376048887f05ce00aa04ec8a10d5e006c36b809080bf21fc42b809d0026222c02f88770f96480c43e405f80be024205ac641116d027604e87250bbe02d2066c557048502d619d87250d423b9404880b5019a006c03c8073205a11fc94940cd8122006c03c8077218902d694d807e813b21f400988570f96480c43b4091813a024443a409d816a0274444888f0c7e0104445409d9126223c04e888700ea01e42a8881f0f0a224403b80e0816b3d44448409d819a02d4448889310fa1c54195931d016a224c04e8889110214ac4398f271121033605a8893013a222406688810a26073c44140cd802621dc9b380cc816b037405a40e18cc6112c44640b580ea01e403b887d111e02d43e787850c7e198c445888d1f06548c0d4862310ed02d605a807500ee21f46e9887e81bb037444788910c8218fc05988b681bb0cac44880d30ada379a06cc0cf1465034e9098e64819b35b490140b58db22242048c643111d0226111819e810f1a8c602407d919a099c02e4053827e02a201fc081031641ec04c8287139500961a8807c8043131c367808701a6008401f801d004a014c0448691019a3af2044c0210d46021c069803f003a009436784c72286071c222810f1c1d009654d8dbf0dd6013c76d8091098e05dc222401d803a00fc01080d302ba021c36784c70d46009405a8edb0112071c9908013201617842758279142102d6009831f031602d410083670092004404c40b59c8609b2012c01d065a0094374894d02ca02d2012c03f0042034c04386cf098e1a8c76d81c720160092024cf3f04020cfa012c0210a4e131c27591010de2012200ec0210386021c01280d901ba00742cb40dd810e009476d86cf01ba07ac08782e302d6070206ec025010e2aca06cc4c7010e1a8c0128e0901a60f6c01f802101b226b438181fd02fd036626380870d46009470480d307b636fa024c2eb04ee4c1c17c40258042131c375935f0092036401280dd04da07cc02493d301b103760fa8f5a81b31a44367939302e607846b4404987ee4e4c0b984c700421bac9af8691010e1b3c75e81b501c100fe043948f2a2a012406c83f70312523c26386a3007e4eba06cd48f0d46064c1fd86eb1e41008601080d90282012602480f90631036606c80210212021c3678527098e1a8c6df84e501ba1bac12680f51cbe50820a0c0d90042523c08480d3010e131c4218f0f071e508401483fb06f6011c9d58165028103660108109098e229c2cb884f07a20642010c0210092131c06c84e5054a033206cc0210092034c04386eb1db6278c048c0132015012645380d3010e1b3c29384c70d4636740c08dbf27361bac1e5815115660242010c0210a4e0612010c0210a4e131c35186cf01b2012456b80d3010e3b6c2ed8e5f2601036602484c7004232ac2938186804301246d080d3098e036427586eb1cea12dc01040d981a6021c293884303061b9c06c818c83071b3c35182e91db5008606980870d9e149c26386a31db60ba40108b19012100860438edb01a61b3c29384c70d463f8c038802101210126024819b010e066476d852701a606840c1808703323b6c0cd85d922b906860c285da8337021c0cc81830d9e1a8c07a41998306064426386eb09c9064604386cf098e1434763838f07f600740c4c1732725007626386a3003a09ea0c1c18300a203320c3c6e70319060e9b781770a5215cc45f4177821e26b2069c0d3038a05dc087830b0b1505de04380d31db6056410a415d810e1b3c26386a302ba05dc084902705ea0b7c37491ad0ef105de0ae8d9d098e0a940bb80cd8026007407140918bb6022400f870a810f021c06682950526149c0c381890212165c17894db012216740c181ff0495063613c8071193d06260c3828b052e0a5414980e3031214a20c3cdbf010f061c14a8297031a00a41de8086831b0a541498527251609e462f4187852a0a4c29380d8819b0a4c14a80cd030e062629384c7010632ac027928a830f008429380d9068e36fc36e859c819b1a5429386a3030e37d40c480cd0315062634a8527030e22b414982eb237a0dbcaa04187852e0a2c0c38da10b72545407141878e4a1bc414a87790315060e10082d08093) (ReplayFast.packedGroup 6 0x3aa46ec8111014a3b342d3874d0ec6024c29484af095a3e1208ec69f11c6004413e883080cf020434f81071e7a04740a188e30022019a0a1cdbd1d221bd437b86ef0d461a9409180e70285047679e804b0d0619fc0fc8005023a3cbc2fe861f0d3e1a8c4b28a6a823b1bd4377869f0d4610c42e44081820e020433f868702ca058c16e80668103041c0fb869f06e6020433f868702c6059417141118d3e1a8c135410784fa041c0a9801b2a79041e34f86a104f21e52074c41b1e59019e37a86a10dee1bbc34f86a30d4a039c0a7404b84fa1a8434f804b04f2019a025c111009619fc343868503d63974a9440c58bfa025a025c0e9018a1bd435086f70dde1a7c35186a504060474025828702ba041c8e6814e82bb3cf40ae81a500de18220d2c6a30d421a7c93e415d8cfe1a14a6a404b818a03a4101811d03fe1a7c53582790dea1a8434f8eb5000a3cf402c85fb1e82199479a804b03b6069472282c11e5205cc0b28f391d220dd40ae85ad0c4e35fa0d2c4ef0d46473403b411d8cfe1a1c6cc40e984fa03a4062869f034a238c08e81a9041620c408880c50d0e19fc13e80e90d3e0694471811d0352082c41882e30d0a397208ec2790cfe1a1c0da883103fa36b40888e3905c604740b28e82836b13bc35086a30d4a082c4678e2700ed069606280e904fa0694351869f04f21bd435086f70dde1a940da80110102082c4678e27029d06d676581fd1e79069606280e904fa13bc37a86f70dde1a8c35281a9041620c400881950343039c1bc40e984fa03a413c869f0d42019a0cdc051102d042e6d88dc90c023772074c0c50d0e4eba062c1f903ee031408581ee818b13bc0628023003e1a8c35280e900ed042e34386851b56044415440c5921e4a72060ce750256069473a80c5057a004c085819b0c86030453a419b81822712062c1a11cea006c0cd8153065a03144d08643138a069e9a28e0a834b02cc73a41778d5201ac42a910b10ae467c00892bb1eca45ec005817703561ea20d0ceaf0166426a0c3c17d1ea234e20bec1a1030e05f431f823a830f1e340bec187146a061c0cd806b14c621540d28a61265649ac35585cf0a621c5c91f88dd1cea05f4290906d148505f600989c3149e12f4a48817d13e50696985819a834702a442989f0830f065c0c341a192ae066a027c6bd0d92066c01a867f009e06841c691e283431af4364819b03421e52027c0350d92066c02741a1808200d2027c6bd009d066e0cb8152806b1b1c01586bd0d8e00d40dd863f24d9036e01780da806b1b1436486c70d7a42dc1358aab0d1617bc8b88def0336497c0dc8de3044a53dc26b84830069066e36286c70d1645c441c91808333191409ac6ed0269065e803802a831b213c294415790de0c32095c12b0e3a377c0fe912c82571c74335844b1ea2197a087c12b16a60fc452540b381920136059832b28960132059c69924bd01360c680b30d424db414986e7104a174c34b832b24ce09e40e2824f009a055c0878ec6816706349b680ad05ca02cc933927104f2497c0e291070d2e1a2c2e9839b0656093c1fd804d0a2205bca5a418d842e4db402080b327fa51840c641918e2e497c34c868b0322064e1ae85ec83230caca2541038e2e040a08cc119015106366a490b6831343ac2d59082830f1c5c2ef810b02a506169888187030a318410b925c830f494c63b8c7b01662a8a0c2c04124b9060e0858153267d06060b6832482171c5c390804117a2042c07b90b6821702449c880f700821b248068de302160d7c0de946b0b42401401a417f8e2e1994081c5f10be503de6f5833a81470104619406b80d61c8c3c7852880d7028c00888a917a201ac01081030fea03dc2998af90c92343207bcbd1020601ac07b86ab002222a40c08d830a6e05fa0c0c01117a201ac08187f5004222a41988ac282ff264c8f68cea820701ac010801101ee1aac454817f0a6639d40818adc82ff12846c04103898e0444222406b802203dc35586a711521b4c9d0821f1616042419883f5088a040c94a8cd70d0a1a4c0b38ab900d611dc9ce843b096220aa01ec03d109105de01e84c482bb00f41b24151807a0e520a0c03d1cfd04fe01e880a822700f460640e1807a193a06ec03d0f3d034e01e92308187190c5eb40b58dfa3d4452a409d94aa14a404e8e750e2e293c323923f135102762a68113156e190c66a409186b61b245ce81bc811707140f24079a4ae116203bc1951c4101d637786f706fa20c2039c5f50c59017e58e80111291013e02092f68087071402782fd0085013e10082af124e1b74486804f0082017c0738929221245c447086f10df201cc2e8868b1d92142c0b383c503e60b8c9c6808080e717448ae871880bf01041578929009e039c884890d124e0f3c2f5805f0d121b9422e87d51cba022a02fc2af01ce138c2f58041009e038c351942b00be0f2438c405f87920f3c35186cb098602041b88392807b00f431f888e807b223c04e809100be0d8c0a98073107a216406180f7118e1aac015888d007a024494287f5116a14b445e4073813a03744468075016a00f6048805f06c6054c366801b00f201cc03b86a11f06034c3738293007a1f1c862902d048245a2069c091003601e403b91f325ce431201ec6e50ba200f47628f830d42024402f836302a61b3400d807900ee))) (q (ReplayFast.packedGroup 6 0x25e04986a10d460f5c2598c1280f7030435086a307ae40d202ac055018201ec04986a10d46025c25983d70341025e02a8c12810f012c5dd405580aa024c25886850d421a8c33f8507096a020634f810680ab100c03d8093009610b40408055010e39347b18f1509f2029c0aa816b016e39ca043c3350cfe1a14285804b0dde19ac32584b1096a1a8434f86a3010e3e2c72c926f026a13e41d58d2502fa443412440878d0a19fc28586a3096a1a8434f809680ab19fc34280810a16024c21684b1096a021c350869f0d4602bc02a8e491e8a13e4937809f026a0eac17882871a49015633f86850102142c02586ef012619ac216808700f601547268f15014e048404f8f7f05e21f6476e4055812601ec2168081015e1bbc33f85ed0d0a142c25884b50806015402586a10d3e1a8c01980b11cb23c8c27c812124de04d40538255075601846938a330e8615fc06e40b1812610b404080af0cfe1a1428584b1096a012c350869f0d4602c472084f924de04d41d589251a4902c603d8033012610b404080af0dde19fc2f686850a1612c425a84030dea1a8435186a5014e09545e3881502821d2c11684950eb601cc06d83e91d86157c2f3844e815f19fc342850b0d4612d4350869f1ec63e2c04bc5e324dd02060258093085a01ec0b780811e3e3d8c7c58f4f178e1d2c39c87bd02c63a92040c09300f61bbc04b867f0bda02040b18e948103024c03d8097016202040b18ea8810301ec0258093096212d420180870102058c7464081806603bc0538255178e05043a584950eb601cc057813301023a7c0ca84ef07d102be350869f0d46183c0ce857f015e18c2058c42d02c63a6204bc42d0806012c0528fff1e2a04a40b78ec11e8a53b43a5408780f6024c02580971e1a03a47488087096a12c4085842d1e5a02c43a5816f0e721ef4794410b8d461a8433f869f0d0a141c083c19924dd021e06080e900f61bd435086ef0d3e1a8c2e18421082a021c7968f2f03360522074c163012d039628a8194812f19fc342850b1e72391403d80930d3e1a8c04b8121013e42dc0a38145080612c47b48df3281e1d0c90789e502c239aa04bc6a10d4612d425983d701821084796407b81261bd433f86ef0d3e1a8c3428dd5012e368c28584f9013e06546cf80e5216e01ec2e140e5832a367c04f86a10d3e1a8c25a926f1b7a04e46d485ab127a355a04bc093012e012c6dc86f70d3e1a8c352809f09de06546cf80bb2782389c6cd824f1b5a08d447880e5096a030204fc69f0d4609ac25a895e812f36f46ea80930dea1bbc34f86a3026604bc6d485c31b3e16ac0ca8a3309de13d426e90b71b9210b46e24093809645fa040c081027204bc71a40819c2204cc706407b827236f2033cdad0bce371202fc13906ad014637a86f70dde03040d0922700be13bc028819506f1017e35086a3085a205a025c04b00be030403d80670126025c913809f1b8a1994040409f812e053c1018f3500be012c04b8203244e024c07480c0812f024c033807b00be09e433280971b923db40ff8123020d025e033805f0126199403d80c1081e050c6e8409380f60472033c07b00ce07e40fb8dbc80cf024c02f804b07fe024c033805f01821a8434f80971dc209e4535862b15f5025e088809700f6006c6ec4097812601ec02f804b0d3e29ac1ff810a81271a0c33f861b268e012c02f807b0dea1a8434f86a303f207c46ee8dd91b5a006c049870d07ae0edc6e24093803601ec025805f07163734350869f29fe3bbc6e28db50bce18ec6c8407b8126017c37a804b012e1c34a7f838b090201ec13c81a4812f1a8413c8afc8127017c0608093082a3dca049c05f08560302033c05f0182012c35086830cfe1a8c352822d00ce00bc0ff935703e249dc1fe809e80cf08b402580670126025c0ae94f1034a371402f80c1036b107c6ec41a580be012c0ae94f10182068621584211ecd057604b805f01820574955809f813e068489d8dc88343102420b8dc482bb381c6fd84171b35025e0fc8203029e19fc341861f0d3e3cf43328ee1012d053e0fc805f00961a0c33f924707fd024e0a780930287080c79a4093829e019c049805f0182050c6e88f6d082e3e120a7c067012608b402f80c102463d840a1c05f29fe017c48a80c08247017c02586f52a32048c1c594ff0901048e1018f2f0406017c060840f1e79024e02f80c100961bd435086a31c02024c6fb83d70e1a12146fd839108220f740238d9a8127017c060841b1c0d0206211841b1ba1019e1168067012602040a1410781821bd435086a31eda106c2148f59020e3722040c05f0182048c040841f1eb1050e0498f730247017c025934f07f1024e02f80c10126105c20580811ecd024e049811d9bb204461018f3c820f0f5c17789e1008e1f4a049c05f08260302040c05f0d462784112406780f6017c060804b0dea1a84341867f0d3e1a8c03383d705de1c340408093082e278408381f9008e187c608801b090a29ac3328ee0820f36d41198dac80cf01ec02f80c100961bd403381070e1a101c040410780be1a8434f86a3076e006c049cecb04663c1a040cebf04663bf2033cebb04663be202fc6a10d3e1a8c35281070102019c10180930222039c02f8e110252367a088c6f50dee1bbc35186a51d52376409181a08127080c201804b023a) (q (ReplayFast.packedGroup 6 0x36e0af817d021d035606a93290de248fa06ac4b1265254ec143801100d6215c49984b109120e8c2f481a925464ca2069d32926b24f9c0af8933053e039c1438011031618fc8c792a720750346035885f0f2e4b24337800a819f157c02840c3a396014205bc25701a502d615e84e913a900261b182bd1a760024132839a8163136c039c07302ca0424178889f02ce328a057c07102be0732039c07100de02bc03982fd080613bc08a80b107ea4ecc74d9245003653dc869902921b2277c7ea40b1955601c2039c28700e502be14383630096276a056d2910181029e28a80c080cf019c06040a39fc610dc060409f8c8a25c2001c00327850276001866c812f000c07a409380063122044c0031c6d021e0018c1e8103000c333407b80061bea011cfb313e1001e0018023285e001c89e40778ada014203ac071008201940a980711bd6028c038407380962e52038c153265e0a1c0389041192501c6143819714ce01c400d828713b6298c14088a910ae2154885852900061f2c3548727065e018c10e89f300a23a4ca1383412a1e18e4a214071865a0a1c53e80c1065a09f419785390a6623341c080a880cf1ddc209842b1fa1017e140833d0f71015629a80c080a30c240208013137e017c8cd805f016a019c028805f14aa29344eb88d905020cf43128c690196015406a8a3e80cf3d5402fc05f00a30144501405f949a017c1848067009a4d5452840679882190c0648a9880bf004c4df805f0352294c95d879310be0144035815280bf017c9528d750c8602cc578405f8a52017c80285330181017e02f8885149e019c323817d14aa18fc0bb406780be01ac42a910b149e191c4d48021147e0a24290809c80a3083c02840638006472202ac0cf1461014602886d900aa014402fc287149d01566b786d90751014602886d9015a4d42028c19700a202b400d81a701862a22028c0130db22d641438b55015a4ce453c404b857a054a023c77f0eba038409f8059058900ce140833d0d5e09642d58906802b02ac0694003810e005401982010006015434f86a30d4a014458e40038d461a9402880e700961bdc02f824f00a2011c34f86a300063a74478405f8d3e015402888e3008e012c35086a300c6019c02f80711c2a179c74e80ea80e31a8c35280e680bf005402380330dea1bdc37786a30d4a0de402f91cd1d52047c72c4067802a011c01986a30d4a38a402f91cd1d32047c7264063802a012c377872c80a3018c023c033002a1bd437b86ef0182019c09d804706f2104c20f8e2b00a238a2023c067006601cc02586f700e20bf417882470422011c02a864b0dea1a1c377869f0d461a9403a8b47178606141408c130b8615dc489944b1a8e1c1c616407581ca0302039c201002901c600a9251002a00cc033813b0182015434f86a300e2000c19381948007012c70a8e1d046a000a038c69f1365019e02a8033002a012c34f86a30d4a08047848b1d00e607ec1568066808f015401980150d3e1a8c352813d0402452c0388f09008e2c74033c04b0dee093c37a86a10dde1a7c1bc8e151c3a38a400185e7046a2bfa02ac0670066005402a813d0dea1bdc3778075010201ec8f580c100ee0de2040c033002a015409e869f0d46243c135407b896a2e3203ac0150dea1a8433f86a30d0a0044492883115623e446908db723ba0302033c16700ab1a8c0be864b0d4a01542bb806700ea392c58a806300f501d603d805500660054025801102e601bc03a407b80ce030403bc5210329019e01986f50dee1bbc039801b06f1015602a80150cfe1a1403380930862141c00a869f0d460ed2039c0150d461a9409d80e680cf0154351806581a2030202ac6f50dde170a019c03300aa00540378015009619fc34f86a30d4a1a1413584ef00ee1df405d850d086245fa031c06f0029015679e80c100aa104c79740558182014420f8f2c80a3005435086a327f100ce350869f0d46024c25a84b301823cf41eb8f2d00360a4200ac09300aa005433f868529a2014425884b50d461a840404015809600546dc805500a219fc343869f0d463a7403d81731b4637040198db105c60b041a4811504be1ebc3de81671b5100ce00a8dd900aa012c377866b02e601ec01986a10cfe1a1c37b869f02ce067c6d4837d221e2bdca35801100ce326a019c051009610b48bf401580aa0144201804b00f6024c2168173002a3d1478a8e4d014e0484760874b0e72059c3de8e98802b01ec028804b00c63904090805502e63c44019840300ca1d0c90791ff00e63b445c8801501f901ce025807b1c821bbc335805502ce05b40cf8e8d1cce443c15e82e080c700cc02a805102e6100c05380630e961ce43a1920f014e01ec04980730112095404b81211c910226044826e812f012c377866b00f6015412a82511c923bd4887816d057a1ca4737408980961bbc335822d00aa1a1c37b944b011101ce39c805500e63b643de81671d0d01ce343867f05c61ce4053803300a2100c12983eb04e60d8c0398115024220c47224073814e01cc72c8f7f1ea501ce39c80a70eb60144201805500e6025c3de8f7f02ce38d204bc22d00a212c402586a10d461a9410488cf01b613bc0ca91d91c4901ee0b8805480a3014460980c1012e1054213807b09663db2028c0c1012e10ac0288092812f030404b81b51b89) (ReplayFast.packedGroup 6 0x100c0144073881e0302038c40d018101be20580c080db1044060406b882a0302034c4290181018e20b80c080bf108406040518a5e0302027c4070181013621380c08097148c060404587ca0302021c51b018100fe2b28050807b056c028403588aa0142018c56b00a1009e0c38d3a804b015c01e401f89f64182005c0950181000e02f806b0096000c01a86bd00d9001606f80c08007009438b80030d3219c4002820303fe1b6c2f7800a800b00949ea804515a6481a001c003044a01341ae818080074dcc01287170ce20244025802527aa1b8c13e804d0b46000c00f802703f2080c36d800500de03044218336800b010c01f818b000a031483c4027839210f4421401f809a007c0128085006203b41ae8026809b1c5c0c94027804e007c0b69388808b026c0604025804a0cac1ae8045009a19940bf855d0d1e512a026c6e30e2e0cac456835d009a19ac02792390065013e384919900650116009804b06ba0094049806906562b4c9ea8717009e17cc2f686650b42512c2ba8299104e11f423c912b07fe070ca0940259ea20114012806280db03dc00540458096199408182b5001200d407b804480d706447a8804880d30334237845a80cf42ec85c854b20d1019604f895080bf3d44004805f0c86006a031c1830015017e06480448047008c054404b9ea20104024c009008b18fc003c00714c9010e00380988073001c5354033800e4bda017c007079900ae003853a8053001c2a0401d800e14fa00dc007136500660038ad08023189c060400b800e1e52004ca6f000f002400885290bee002c00c80090a5202dc0af80071d662e5c07c88ee8033002429480b700160bc40af857300e600641de83d10036452c09880d709ce1a3448c401b801214a405b800b05e215cc039815f003a00641e880850e1a019a00cc009002214a405b82f102be006400d83ff03d6082a00dc529001202dc178815f1f9e030200cc5290012057c2b9801d24a201a438680328017002c00380090a52057c649400b8a5200242b9801d09661ec4004852900261784005801d01e600a471940118032006c0088013003a010401780090ade002c294809d09661ec4014c07f0665006e00d8008803300740058009000e006402580af00d6215c8cf8019000e06a4009802901960a9c4e14029803200a4004815f0032001c7bd88ee8053007457e4019801200e43cc801900d6215c8cf80110352002436983c90bd600ac151827f0052012476d87188053002400c81a900d6215c8cf802b05460044178801d0052023401c8e47022a0a14153945d057a06e4a2684d922122af4080858d20b6010c0b0907a8087455c16b402b805200aa01cc029003201ac42b919f0352032c153802b856600762948009016e057c00e802a8067002421c815f018202dc2b98013292e13b4022868d099a0bc448c812d1f9d00a66f5800880431324028400b8012002c73e852880370b6c03a400b841e065c00480b700ea002c010802b001208645b781a90036004c369831b1b861d1c06580432566378c01c80bb13f20f1418340218016002405b8afc8017002c00cc009016e14a2005c32f04ee004c03582eb10ae1f2c00c8175006606a40058247040a084490482bb066a214c01481a2801700640ba8115001600240108013000e2d3c28e80be806700640ba800b00d6215c8cf80090042004c003811900524aec28e8b4e8053002c0048021000e147461a401980160024010801300d9002e175800902b2022c0e280d5218d002600480b301110026004800711ba14c40038a348013022405980190012001c531800b02fa001c533400b82a6006c044800700160344391926b140e12cc031808313e5002e0358089000e002c93589f300620cac14980dc80330bf468e8088801302240598009011205f40038d3b117201c400c8c7700661c8c02f80110d52022411688711202306c39e849d0051017e54e806325b100ce004806480330024044817500c90026044904101124d640448217000e31dc00480b1173d002651980070112085c5df80d302fa001c04482171a7600cc0eb833d0d52100c369805f0352025ca9680190011025e069817d000e022410b8d3b0066017c0c781a903ae0cf4354822d0da616ac0bd88671e862104004405f80be16ac9e540898112034c04b82bd01c206a44ac408981a602240358857233e4c6c07281a901ce0a9c065852d015a00aa073c06b10ae467c07281a901a6004c9c382a681cb4c6c04b82190a5a0302044c097133a192404489d081c3086403a40dd9a0a014206dc9030a51034e009800701a6270a06ad2091755034e0598013267503460038a56816f057c03a4097800e194a005d26b1152215488588570f96001c04b8a070512002c19c8f65148618d440d830f0aee395402840979152215c3e5919f000e004c4e18e8f04ce06a4a73821110a60cd45fe82ed0a3a3ba40108a4281131eec03a40838e460342014c0ab016d001e96b8007018200a4296878c80534ca414380210055001e143806b10ae24cc00380cb0c4206a406980292651001e06982872652001c0d4802984f24fd2003d32901aa020c0698933050e01ac42b919f0c7e4aec4fa82a30dce0cac14980310cf6022406d86cf0212025c00385bb0051036e028828705264ca4195815f02fa01ac06d854f14e1)))) (q (q (ReplayFast.packedGroup 6 0x13041ff808f20c5009600a802510d60a043e080950b1e031a012c001002a1ac414085cd109a467c8c180cb00ae00cc06384c100e9005601c8059004a00042e682810caa195c358833d02563694077801500b615dc3ee884d097213f409680d10a1500e601280010502195432b80b322de158401c40b3816602e406280a7001902e600080b30022173414086b10066031c0228607105e20cc426873f09e60b2a059c0010c9a192c06e86450181027e06384c10976031403a809f024213c42799062811f048403a4057818a12ec00640258c8e0006326800100da0322006c095018d0006036800105021ac402b85ff03b200346d2808f22ea1eac5679183035a02cc7a1811309fa02e4a2280250ee612fc43041139e8613f45b48a43006628d2059c00100ae023c8ba9326811f1ac432b8655000217fc0068da5067a0a043ef886d06d60da473c8269046e0a8c3da872f09fa02e408f8112801b0cf40064057867a0a048b7800d8f821e9c8cf87df26790006325800100da03ac05940018502195c358833d025e015c000800d011e53a43f487a703661f7c3c8950b06d104be3258131025e034419e82810caa195c358812b22de36942ff80ef002a15dc02d87dd109a12e428541318502195432b864b0261005679b80151e8504c6036833d013a03ac47b889702563a2a097c06d01d62b9a096c6470c9603ac4d3412b8f4e1f7c02dc36b002a0da201cc5cd05020cf43588039058e1f143d387830fbe181c1b4805b002904a60498e3a824703e4042810b89ce042634680d681f30ee401980af0802042c084843301f102868f580a08243537c050411d83f6028208dc13b0141045e09e80a08223080c050410f83ee0282085c13901410426050802f02be0ee407981391de212d4030402f80da00cc057914b005e001207cc06100bf059c701402f81f2452c270846d000e059c0b0802f00bd03e6050801309c204e404284de805f00bc03580f8812f028404b9242820f076c12b83a6820b173408281ab036202ac08381af05021ad400a805900b653a43e287830bca181a083c2810d6a12742bf929f10d621b48cf884d0f4e460c6d2811702a24a3a082c5cd067a0a0435a93cb1cf2241c73d8e611e6e06ac0d781b110d6076c055919f230616140a8950a8207001c21d40e381c6290207cd0f921fa152c8384071815a23cc91f8950809b03e402680711fb503e67ee806b21c5022604480f9177104062bc8b4a816b021401984011072132c2724089811202d2016c0891b190026016800881ff022407f40fd81120e9207cc08909d103de04489ca81eb319400440f387aa0022078c08913b103b6161800881d7402400440e981122a02073c089057d039604488e481c70224a7540e19f1a002206fd20100110376669800881b31c3c00440d7a332002206ad1790011034e361800881a31b0400440cf8d7e0022066c089192103260448c98818f022450040c581120612060c08918d902fe0448360817b022449a40bb811224e205bc089126d02ce0448aa88163022447540af88960022030c089031500a603082cd005102b638e800880ab014402a8a3281431f8c004409f801200c401084e507721eca04ecf550011026e042803328222ec2034c069001102660828008812f0bcc0044095a6660022049d19b0011024606c80a881131b64004407780ee2fe44c440778b06022202fc077007d013e048804f00be3f6a048cfd900d64372046c08529ba031c273408b8a3e146451940898af625ba042c0850ae60a3a042c0090de245e47a886bf0cbe4022039c11b001101b6095800880d304ac90a84de80931acc38285770b06030a020c0210081006e25d86b30e5d002602480090c8602cc00d406386520a3418e403985021ad412c403381424ccc024402f9fe2248c7d640198032423484980631f79006600c806d00e63efa00ccfb900d2423a003c007089600ca003c039005e001c01982e50031010601880ce80730f3c0244033808200e41e4815f006500e60208039079e02cc00c40418082021438e9201011212c4045808d0122024c28f812b1eaa321a049c003135612c40098f5501522654140833d17ea3a2c01887c10556139a048c08b011212c4001804110f63d54046808b011212c428f80030cd102360458089079612c438e92010586000c0428041148a02343228d02811b1c741618a410e3a0b0c36c8a01067a127c0098f5529d6055c01884e701c602f442280c281171b6438e82c3010a010409580131eaa237404580a90a3e2d3a045c0911485022638e82c30256000c04282bd0082004c7aa834b0112022c046809312e2264407f88cd12722604140857d120e4f2c7a181d71e65024e0498b5b0151024e35c8003050202445008d511ac20cf40bc82590bf65002048c00314ce295c0788281293a0cf4503408d948a363c6bd8b671316325c2be828101e254c2045c011148a010c52c4085a3360212044c2ff1509021602080851eaa022438e82c30256022c5e5851f123d022e02080851eaa022438e82c3002212c43228baf0a3e245a044c12b17b600442588580810b01048cd8bdd0e3a0b0c5228f550a3e2482041c0cb00eb008401884e6808312d403a830100ea1c7c90080130ade010425984de80eb010401cc0390022001a030c40300c100ae201802a8053) (q (ReplayFast.packedGroup 5 0x560848031003a000401980210656008c01f8171004a00a40799207002a043404e8b9a805300cc1f484b725d6028a012c001006a01fa011c03d0001008601880ad00021b9c03d401d815e0424019808509ca139c0919411005d005e056801c8003000c000400f923a002c071810121fa43dc0378ff08003024c04e8001001e169c030400f801e0084011800f0002057c079809d002e147c05d86450179005e01180010a3e000400b80330b4e247403a8023013a032c02e801300fa1ed48cf910b0fba0a24072836a8047003c01980010b4e005c48e8075024202b406c80b502be03cc05f80c701fa2914011809d00c9008e3288179023a420c83e85fd20e9005e0078001017e00cc00b8115011a008c83f801f0ca1008e007802182be009200bc001017e005c83f8085015a03540c4868d000e139200fc085015a10cc010400f815a00cc06a80cf001e001400ec1110ce1003e05680d5010a1a3427280010b4e02fc019800f000e062402180fc800303c40004017813a039a000c0bf0066007c00b8029015e291400e806d0001007605784d90ade058c04d805f0b6e008c2768039024e0074408920f005601ac872905d27724112015cfdf1f524ee47d04023815e026c0178022805301b405780290066005c00f80bf148a0ffc00080f5004602840038fe100d6439a000c013018e27c45e48d5901522c246a886bb000200dc9668f9f020e0412014c033003e015c0368d510c8e01cc57240178066007c079815f002e00a402b873a8053021405681230043037c2724017803e02fc04280ad0066136406a868d09ce139409080f9000e10cc00b90611fc2420c01580a5102200a49079494803f02fc0568033004200ec042801f0242016a00fc085015a035434684e5085a001c00f403b804202fc01d400f84e2003a01dc0ad0066021406a868d019e1394273809b000e00ea00fc01f21cd00ee8738121003d008e050804e8043008c02f8023017e02bc0b180210246026c0268039822e2e0a010c085015e00cc2728021123a02d41aa402380ae04dc02b89f1017e136414f9429007201640118083029a297c2c18049210243a4435919f0232014c01d812506ee406a041d06f2932160c27b84f90f9a45dc5f14023810a015c056814b0046032c02dc0df09cd016602b80c300ea052c065802280af02b4a414039806624742bb829f14be1acc382886b233e020c029402581e6022432280e8804741fc0114015816a040a006c64b01d601b4049872b0003000400988348003005401c86010bf600042e68281057a1ac42fa80250dfe0b0402b884d101e14040064057815a015c01980c7013e) (ReplayFast.packedGroup 4 0x4a7c435919f18b9005e049806d2559005600682c8800f000404e8007002a086a003c09d002a23340708006802b025406d8001013a233405480150a562cfa00ac09d119a147c0544011800228f2007c33d23061ed48cf910b0f7e1f7494f8e7906d20dac006849d04ae02ac0238658801700040628519018d001e000805100962cfa002c8d5000302b406c8001013a0014009856f003a3acc034400585b600060848001000a046c0c64005800a000400b810901420d2c8b384b6800b000408880ad003e19c2000c09d0002026c0088033000a000c48e801d02d2002c0078019000e42540868076802300cc00083ff013a00cc0028003123a000400e800b001e006407d8007212a42442a59064801f00cc0028003123a01b400080e3005a03dc0808045002243f2005c00300da0004002801d0066003c005802d002203da000c033240e0054002801d010a04242738033015a0354069812109ca001c0868001010e03ec00194f10d1e1b9c32f8021063a45ac0408128804300cc48e801d2892043c04e806700ee3d1c0169094802b021408482a509ce000400a8063013a08fa00ac0ad0002021404386e7062e3bac8b4808104110016019801500820fa4002843b077201e421e4005802a01040188109000a042c272846d00da4dda002c0330009))) (q (ReplayFast.packedGroup 3 0x2c00b8003015a001c076800d018e006400a8d270a5635649ac82b0801b002c2e68007002e0a0404e801d0a3212ec289801f003600343da80b726264d64058401f815a03b4001809d0132262200ec001015a03b400b8003013a001c00e896b0132022a00ec001018a0054002400d801a4f84a024019815a03b4001809d12f2031c0068de1035e191403840118006031400a80108017005c056806d01260274003801901da000414080030016258c4c880bb01fe25c4289860313021f6c11c400b8002002c00a80270a32358200cc00100da006402880550096038468f40198002001c00b800300da02744c880bb001a) (q (ReplayFast.packedGroup 2 0xa7c002863f015e0032000c06d019a35ec0038001001d005604e8982801f003c04b401180260012004c013001100060008090801b000469e400b800234d2004c0af0002001451b80d701a2029c5224005802e02740038009000a00040084009801a0144005800d000e191c04e8009000202544b0400d8002) (ReplayFast.packedGroup 1 0x2bc00880130012036c0028003000e000400a400780da1522002c0050a2602bc04a8011148900160028013000d0016036829f000a0034057800a801b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40199 : (runProg 6 (evenMask 217) (s40199,get4 s40199 0) p40199).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z516 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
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
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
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
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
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
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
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
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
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
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h14 h28 h30 h44 h46 h54 h64 h78 h79 h84 h108 h116 h117 h120
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u20 := (R u84 Z970 84)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have good : Claims4 f s40199 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3689,(R Z6891 u28 28),(R u1 Z3 1)⟩,⟨(R u84 Z1010 84),(R (R Z4982 u14 14) u78 78),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R Z1817 u67 67) u103 103),Z5515,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨Z2632,Z6082,Z2632,Z2632⟩⟩,⟨⟨Z270,(R (R Z4083 u14 14) u78 78),Z7458,Z270⟩,⟨(R u57 Z1239 57),Z5208,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z1971 u118 118),Z5618,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u121 Z2950 121),Z6292,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z522,Z4787,(R Z7852 u116 116),Z522⟩,⟨(R u84 Z1440 84),(R Z5303 u117 117),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2215,Z5723,Z2215,Z2215⟩,⟨(R (R Z3232 u61 61) u64 64),Z6472,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R Z783 u15 15),Z4883,(R Z783 u15 15),(R Z783 u15 15)⟩,⟨Z1658,Z5426,Z1658,Z1658⟩,⟨Z2412,Z5842,Z2412,Z2412⟩,⟨Z3445,Z6672,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3752,Z6962,(R u65 Z23 65)⟩,⟨Z1054,(R (R Z5002 u14 14) u78 78),Z1054,Z1054⟩,⟨(R u44 Z1833 44),Z5541,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R Z2664 u116 116),(R Z6130 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u7 Z337 7),Z4347,(R Z7578 u28 28),(R u7 Z337 7)⟩,⟨Z1296,Z5236,Z1296,Z1296⟩,⟨Z2035,(R Z5648 u117 117),Z2035,Z2035⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6328,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u44 Z555 44),Z4808,(R u44 Z555 44),(R u44 Z555 44)⟩,⟨Z1497,Z5344,Z1497,Z1497⟩,⟨(R u44 Z2250 44),Z5756,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨(R u126 Z3303 126),Z6524,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4925 u14 14) u78 78),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1706,Z5445,Z1706,Z1706⟩,⟨(R u79 Z2443 79),Z5960,(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3519,Z6739,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3820,(R Z7128 u28 28),(R u65 Z62 65)⟩,⟨Z1108,(R (R Z5022 u14 14) u78 78),Z1108,Z1108⟩,⟨Z1871,(R Z5562 u117 117),Z1871,Z1871⟩,⟨(R u62 (R u54 Z2780 54) 62),Z6190,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨(R u65 Z422 65),Z4599,(R Z7651 u28 28),(R u65 Z422 65)⟩,⟨Z1358,Z5256,Z1358,Z1358⟩,⟨(R u57 Z2095 57),Z5670,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3047 121),Z6376,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z594 u108 108),Z4839,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1566,Z5375,Z1566,Z1566⟩,⟨(R u44 Z2266 44),Z5782,(R u44 Z2266 44),(R u44 Z2266 44)⟩,⟨Z3341,(R Z6566 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u84 Z901 84),(R (R Z4945 u14 14) u78 78),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1746,(R Z5469 u117 117),Z1746,Z1746⟩,⟨(R Z2502 u108 108),Z5994,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3574,Z6807,Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z163,Z3866,(R Z7263 u116 116),Z163⟩,⟨(R u7 Z1148 7),(R (R Z5042 u14 14) u78 78),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1924,Z5591,Z1924,Z1924⟩,⟨(R u120 Z2912 120),Z6240,(R u120 Z2912 120),(R u120 Z2912 120)⟩⟩,⟨⟨Z486,(R (R (R Z4747 u14 14) u78 78) u117 117),Z7776,Z486⟩,⟨Z1392,Z5276,Z1392,Z1392⟩,⟨Z2171,Z5692,Z2171,Z2171⟩,⟨(R (R Z3123 u108 108) u116 116),Z6422,(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R u79 (R u71 Z733 71) 79),Z4861,(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨(R Z1601 u87 87),(R Z5399 u117 117),(R Z1601 u87 87),(R Z1601 u87 87)⟩,⟨Z2344,Z5806,Z2344,Z2344⟩,⟨Z3386,Z6612,Z3386,Z3386⟩⟩,⟨⟨(R Z941 u20 20),(R (R Z4964 u14 14) u78 78),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1764,Z5492,Z1764,Z1764⟩,⟨(R u54 Z2567 54),Z6030,(R u54 Z2567 54),(R u54 Z2567 54)⟩,⟨Z3618,(R Z6854 u116 116),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3696,Z6895,(R u1 Z7 1)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R Z4986 u14 14) u78 78),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1821,Z5521,Z1821,Z1821⟩,⟨Z2639,(R Z6096 u116 116),Z2639,Z2639⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R (R Z4095 u14 14) u78 78),Z7465,(R (R Z296 u69 69) u72 72)⟩,⟨(R u57 Z1254 57),Z5214,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z1976 u118 118),Z5625,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u121 Z2954 121),Z6300,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z529,Z4792,Z529,Z529⟩,⟨Z1464,Z5320,Z1464,Z1464⟩,⟨(R Z2237 u108 108),(R Z5734 u117 117),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3254,(R Z6488 u116 116),Z3254,Z3254⟩⟩,⟨⟨Z803,Z4888,Z803,Z803⟩,⟨(R u1 Z1672 1),Z5431,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2423 u15 15),Z5852,(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3470,Z6688,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3762,(R (R Z6999 u28 28) u116 116),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R (R Z1074 u69 69) u117 117),(R (R (R Z5008 u14 14) u78 78) u117 117),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨Z1837,Z5545,Z1837,Z1837⟩,⟨Z2674,Z6138,Z2674,Z2674⟩⟩,⟨⟨(R u7 Z341 7),(R Z4407 u117 117),(R Z7589 u28 28),(R u7 Z341 7)⟩,⟨Z1322,Z5241,Z1322,Z1322⟩,⟨(R Z2054 u56 56),Z5654,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u57 Z3019 57),(R Z6342 u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u44 Z564 44),Z4813,(R u44 Z564 44),(R u44 Z564 44)⟩,⟨(R u126 Z1533 126),Z5352,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u44 Z2254 44),Z5766,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3317,(R Z6534 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z864,(R (R Z4929 u14 14) u78 78),Z864,Z864⟩,⟨Z1726,Z5452,Z1726,Z1726⟩,⟨(R u44 Z2459 44),Z5970,(R u44 Z2459 44),(R u44 Z2459 44)⟩,⟨Z3525,Z6755,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3830,Z7164,(R u65 Z66 65)⟩,⟨(R Z1125 u118 118),(R (R Z5027 u14 14) u78 78),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1885,Z5571,Z1885,Z1885⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6198,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨Z436,(R Z4719 u117 117),(R Z7734 u28 28),Z436⟩,⟨(R Z1364 u28 28),Z5260,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2115 121),Z5674,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3057 121),Z6392,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R Z598 u108 108),(R Z4845 u117 117),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R Z1577 u15 15),Z5381,(R Z1577 u15 15),(R Z1577 u15 15)⟩,⟨Z2308,Z5790,Z2308,Z2308⟩,⟨Z3355,Z6576,Z3355,Z3355⟩⟩,⟨⟨(R u84 Z905 84),(R (R Z4951 u14 14) u78 78),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1752,Z5474,Z1752,Z1752⟩,⟨(R Z2506 u108 108),Z6002,(R Z2506 u108 108),(R Z2506 u108 108)⟩,⟨Z3589,Z6831,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3881,(R Z7330 u116 116),(R u84 Z181 84)⟩,⟨Z1196,(R (R (R Z5047 u14 14) u78 78) u117 117),Z1196,Z1196⟩,⟨(R u54 Z1934 54),Z5597,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u120 (R (R Z2925 u116 116) u118 118) 120),Z6252,(R u120 (R (R Z2925 u116 116) u118 118) 120),(R u120 (R (R Z2925 u116 116) u118 118) 120)⟩⟩,⟨⟨Z490,Z4770,Z7788,Z490⟩,⟨Z1423,(R Z5281 u117 117),Z1423,Z1423⟩,⟨(R Z2186 u108 108),Z5700,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u126 Z3195 126),Z6440,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u79 (R u71 Z742 71) 79),Z4866,(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5404 u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2377 126),Z5817,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3413,Z6628,Z3413,Z3413⟩⟩,⟨⟨(R u84 Z947 84),(R (R Z4968 u14 14) u78 78),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1788,Z5498,Z1788,Z1788⟩,⟨(R Z2584 u58 58),Z6044,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3633,Z6864,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3725,Z6900,(R u1 Z13 1)⟩,⟨Z1023,(R (R Z4992 u14 14) u78 78),Z1023,Z1023⟩,⟨Z1825,Z5525,Z1825,Z1825⟩,⟨Z2656,Z6110,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4115 u14 14) u78 78),(R Z7477 u116 116),(R u7 Z305 7)⟩,⟨(R u121 Z1271 121),Z5221,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u7 Z1987 7),Z5633,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2958 121),(R Z6310 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u79 Z538 79),Z4799,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5327,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2241,Z5741,Z2241,Z2241⟩,⟨Z3260,Z6498,Z3260,Z3260⟩⟩,⟨⟨(R u1 Z817 1),Z4893,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1692 65),Z5435,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2428,(R Z5858 u117 117),Z2428,Z2428⟩,⟨Z3491,(R Z6712 u116 116),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3789,(R Z7043 u28 28),(R u1 Z38 1)⟩,⟨Z1079,(R (R Z5013 u14 14) u78 78),Z1079,Z1079⟩,⟨Z1851,Z5551,Z1851,Z1851⟩,⟨(R (R Z2692 u20 20) u56 56),(R Z6164 u116 116),(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩⟩,⟨⟨Z387,Z4473,(R Z7594 u28 28),Z387⟩,⟨Z1331,Z5247,Z1331,Z1331⟩,⟨(R u120 Z2068 120),(R Z5659 u117 117),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u57 Z3029 57),Z6356,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z577,Z4825,Z577,Z577⟩,⟨(R u126 Z1544 126),Z5357,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u44 Z2258 44),Z5772,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3321,(R Z6544 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z884,(R (R (R Z4933 u14 14) u78 78) u117 117),Z884,Z884⟩,⟨Z1735,Z5456,Z1735,Z1735⟩,⟨(R (R Z2478 u46 46) u64 64),Z5978,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3548,Z6782,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3841,(R Z7200 u116 116),(R u65 Z70 65)⟩,⟨(R u7 Z1132 7),(R (R (R Z5032 u14 14) u78 78) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1895,(R Z5577 u117 117),Z1895,Z1895⟩,⟨Z2839,Z6208,Z2839,Z2839⟩⟩,⟨⟨Z460,(R (R Z4739 u14 14) u78 78),(R Z7749 u28 28),Z460⟩,⟨Z1372,Z5266,Z1372,Z1372⟩,⟨(R u121 Z2123 121),Z5679,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3069,Z6406,Z3069,Z3069⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4850,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1583,Z5389,Z1583,Z1583⟩,⟨(R (R Z2319 u46 46) u61 61),Z5796,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3373,Z6592,Z3373,Z3373⟩⟩,⟨⟨Z909,(R (R Z4955 u14 14) u78 78),Z909,Z909⟩,⟨Z1756,Z5480,Z1756,Z1756⟩,⟨(R u121 Z2535 121),Z6010,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3596,(R Z6841 u28 28),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u72 72),Z3886,(R Z7381 u116 116),(R (R Z189 u67 67) u72 72)⟩,⟨(R Z1206 u56 56),(R (R (R Z5053 u14 14) u78 78) u117 117),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z1954,Z5608,Z1954,Z1954⟩,⟨(R u120 (R (R Z2930 u116 116) u118 118) 120),Z6260,(R u120 (R (R Z2930 u116 116) u118 118) 120),(R u120 (R (R Z2930 u116 116) u118 118) 120)⟩⟩,⟨⟨Z503,Z4774,(R Z7801 u116 116),Z503⟩,⟨(R u84 Z1428 84),Z5290,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u44 Z2191 44),Z5708,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u126 Z3202 126),Z6452,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u79 (R u71 Z749 71) 79),Z4870,(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨Z1643,Z5418,Z1643,Z1643⟩,⟨(R u126 Z2388 126),Z5827,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3422,Z6644,Z3422,Z3422⟩⟩,⟨⟨(R u84 Z997 84),(R (R Z4972 u14 14) u78 78),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1793,(R Z5505 u117 117),Z1793,Z1793⟩,⟨(R Z2611 u118 118),Z6060,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3642,(R Z6881 u116 116),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3732,Z6935,(R u1 Z17 1)⟩,⟨Z1044,(R (R Z4997 u14 14) u78 78),Z1044,Z1044⟩,⟨(R u44 Z1829 44),Z5532,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R Z2660 u116 116),Z6122,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u7 Z316 7),Z4231,(R Z7510 u116 116),(R u7 Z316 7)⟩,⟨(R u121 Z1279 121),Z5227,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u7 Z1995 7),(R Z5639 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2962 121),Z6318,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z548,Z4803,Z548,Z548⟩,⟨Z1484,(R Z5336 u117 117),Z1484,Z1484⟩,⟨(R u44 Z2246 44),(R Z5749 u117 117),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u126 Z3293 126),Z6508,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u65 Z845 65),Z4903,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1700 65),(R Z5439 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u79 Z2434 79),(R Z5871 u117 117),(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3503,Z6722,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3799,Z7079,(R u1 Z42 1)⟩,⟨Z1103,(R (R (R Z5017 u14 14) u78 78) u117 117),Z1103,Z1103⟩,⟨(R Z1867 u116 116),Z5558,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2732,Z6178,Z2732,Z2732⟩⟩,⟨⟨(R u1 Z402 1),Z4565,(R Z7621 u116 116),(R u1 Z402 1)⟩,⟨Z1339,Z5251,Z1339,Z1339⟩,⟨Z2083,Z5664,Z2083,Z2083⟩,⟨(R u57 Z3033 57),Z6368,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z584,Z4832,Z584,Z584⟩,⟨Z1557,Z5366,Z1557,Z1557⟩,⟨(R u44 Z2262 44),Z5777,(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨Z3326,(R Z6558 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u84 Z894 84),(R (R Z4940 u14 14) u78 78),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1740,Z5463,Z1740,Z1740⟩,⟨Z2490,Z5986,Z2490,Z2490⟩,⟨Z3566,Z6786,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3860,(R Z7248 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1141 7),(R (R Z5037 u14 14) u78 78),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),Z5586,(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,⟨(R Z2848 u56 56),(R Z6226 u116 116),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z476,(R (R Z4743 u14 14) u78 78),(R (R Z7757 u28 28) u116 116),Z476⟩,⟨Z1388,Z5271,Z1388,Z1388⟩,⟨Z2136,Z5687,Z2136,Z2136⟩,⟨(R (R Z3118 u108 108) u116 116),Z6414,(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u79 Z638 79),(R Z4855 u117 117),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u79 Z1591 79),Z5395,(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨Z2332,Z5801,Z2332,Z2332⟩,⟨Z3380,Z6602,Z3380,Z3380⟩⟩,⟨⟨Z932,(R (R Z4959 u14 14) u78 78),Z932,Z932⟩,⟨Z1760,Z5487,Z1760,Z1760⟩,⟨(R u121 Z2548 121),(R Z6022 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3613,Z6848,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4061 u14 14) u78 78),(R Z7446 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u120 (R u84 Z1221 84) 120),Z5200,(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨Z1961,Z5612,Z1961,Z1961⟩,⟨(R u57 Z2946 57),Z6272,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z516 u15 15),Z4779,(R Z7821 u116 116),(R Z516 u15 15)⟩,⟨(R u84 Z1434 84),Z5297,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u44 Z2196 44),Z5715,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨(R u126 Z3209 126),Z6462,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z777,Z4875,Z777,Z777⟩,⟨Z1654,Z5422,Z1654,Z1654⟩,⟨Z2402,Z5837,Z2402,Z2402⟩,⟨Z3428,Z6652,Z3428,Z3428⟩⟩,⟨⟨(R u84 Z1002 84),(R (R Z4978 u14 14) u78 78),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R Z1813 u67 67) u103 103),Z5511,(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,⟨Z2619,Z6072,Z2619,Z2619⟩,⟨Z3649,Z6887,Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3690,Z6892,(R u1 Z4 1)⟩,⟨(R u84 Z1013 84),(R (R Z4983 u14 14) u78 78),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1818,(R Z5517 u117 117),Z1818,Z1818⟩,⟨Z2634,Z6084,Z2634,Z2634⟩⟩,⟨⟨Z292,(R (R Z4087 u14 14) u78 78),(R Z7459 u116 116),Z292⟩,⟨(R u57 Z1242 57),Z5209,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z1973 u118 118),Z5619,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u121 Z2951 121),Z6294,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z523,Z4788,Z523,Z523⟩,⟨Z1443,(R Z5308 u117 117),Z1443,Z1443⟩,⟨Z2230,Z5724,Z2230,Z2230⟩,⟨(R (R Z3233 u61 61) u64 64),Z6476,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u79 Z790 79),Z4884,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1659,(R Z5427 u117 117),Z1659,Z1659⟩,⟨Z2413,Z5846,Z2413,Z2413⟩,⟨Z3446,Z6680,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3754,(R Z6980 u116 116),(R u65 Z31 65)⟩,⟨(R (R Z1070 u69 69) u87 87),(R (R Z5005 u14 14) u78 78),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨Z1834,Z5542,Z1834,Z1834⟩,⟨Z2665,(R Z6132 u28 28),Z2665,Z2665⟩⟩,⟨⟨(R u7 Z338 7),Z4371,Z7580,(R u7 Z338 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5237,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2051 u56 56),(R Z5649 u117 117),(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6332,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z557,(R Z4809 u117 117),Z557,Z557⟩,⟨Z1498,Z5345,Z1498,Z1498⟩,⟨(R u44 Z2251 44),(R Z5757 u117 117),(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z6526 u116 116),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4926 u14 14) u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1712,Z5447,Z1712,Z1712⟩,⟨(R u79 Z2446 79),Z5962,(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3521,Z6749,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3823,(R (R Z7135 u28 28) u116 116),(R u65 Z63 65)⟩,⟨Z1110,(R (R Z5023 u14 14) u78 78),Z1110,Z1110⟩,⟨Z1873,Z5565,Z1873,Z1873⟩,⟨(R u62 (R u54 Z2781 54) 62),Z6192,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨(R u65 Z424 65),Z4627,Z7653,(R u65 Z424 65)⟩,⟨Z1361,Z5257,Z1361,Z1361⟩,⟨(R u57 Z2097 57),Z5671,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z3048 121),Z6378,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z595 u108 108),Z4840,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1568,Z5376,Z1568,Z1568⟩,⟨(R u44 Z2267 44),(R Z5784 u117 117),(R u44 Z2267 44),(R u44 Z2267 44)⟩,⟨Z3351,(R Z6568 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u84 Z902 84),(R (R Z4946 u14 14) u78 78),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1749,Z5471,Z1749,Z1749⟩,⟨(R Z2503 u108 108),Z5996,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3575,(R Z6808 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3868,(R Z7276 u116 116),(R Z164 u20 20)⟩,⟨(R u7 Z1149 7),(R (R (R Z5043 u14 14) u78 78) u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1925,Z5592,Z1925,Z1925⟩,⟨(R u120 Z2913 120),Z6244,(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4749 u14 14) u78 78),Z7777,(R Z487 u78 78)⟩,⟨Z1393,Z5277,Z1393,Z1393⟩,⟨Z2180,(R Z5694 u117 117),Z2180,Z2180⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6424,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u79 (R u71 Z736 71) 79),Z4862,(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨Z1606,Z5401,Z1606,Z1606⟩,⟨Z2345,(R Z5812 u117 117),Z2345,Z2345⟩,⟨Z3388,Z6618,Z3388,Z3388⟩⟩,⟨⟨(R Z942 u20 20),(R (R Z4965 u14 14) u78 78),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1765,Z5493,Z1765,Z1765⟩,⟨(R u54 Z2572 54),Z6032,(R u54 Z2572 54),(R u54 Z2572 54)⟩,⟨Z3619,Z6856,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3708,Z6896,(R u1 Z9 1)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R (R Z4987 u14 14) u78 78) u117 117),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1822,Z5522,Z1822,Z1822⟩,⟨Z2651,Z6100,Z2651,Z2651⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u78 78),(R (R Z4099 u14 14) u78 78),(R Z7466 u116 116),(R (R (R Z297 u69 69) u72 72) u78 78)⟩,⟨(R u121 Z1265 121),Z5216,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u7 Z1981 7),(R Z5628 u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2955 121),Z6304,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u79 Z531 79),Z4793,(R u79 Z531 79),(R u79 Z531 79)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5323 u117 117),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2238 u108 108),Z5736,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3255,Z6492,Z3255,Z3255⟩⟩,⟨⟨(R (R Z810 u72 72) u78 78),Z4889,(R (R Z810 u72 72) u78 78),(R (R Z810 u72 72) u78 78)⟩,⟨(R u1 Z1677 1),Z5432,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2425 u15 15),(R Z5853 u117 117),(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨Z3471,(R Z6702 u116 116),Z3471,Z3471⟩⟩⟩,⟨⟨⟨Z35,Z3763,(R Z7000 u28 28),Z35⟩,⟨(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R Z5010 u14 14) u78 78),(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117)⟩,⟨(R u44 Z1838 44),(R Z5547 u117 117),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2680,Z6142,Z2680,Z2680⟩⟩,⟨⟨(R u7 Z342 7),(R Z4453 u117 117),(R Z7590 u28 28),(R u7 Z342 7)⟩,⟨Z1325,Z5242,Z1325,Z1325⟩,⟨(R Z2055 u56 56),Z5655,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z3020 57),(R Z6344 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z573,Z4820,Z573,Z573⟩,⟨(R u126 Z1535 126),Z5353,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u44 Z2255 44),Z5768,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3318,(R Z6536 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z873,(R (R Z4930 u14 14) u78 78),Z873,Z873⟩,⟨Z1729,Z5453,Z1729,Z1729⟩,⟨(R u44 Z2461 44),Z5972,(R u44 Z2461 44),(R u44 Z2461 44)⟩,⟨Z3545,(R Z6762 u116 116),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3833,Z7191,(R u65 Z67 65)⟩,⟨(R Z1126 u118 118),(R (R Z5028 u14 14) u78 78),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1888,(R Z5573 u117 117),Z1888,Z1888⟩,⟨Z2825,Z6200,Z2825,Z2825⟩⟩,⟨⟨Z440,(R (R Z4734 u14 14) u78 78),(R Z7735 u28 28),Z440⟩,⟨(R Z1365 u28 28),Z5261,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u121 Z2117 121),Z5675,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3058 121),(R Z6394 u116 116),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z599,Z4847,Z599,Z599⟩,⟨(R Z1578 u15 15),Z5382,(R Z1578 u15 15),(R Z1578 u15 15)⟩,⟨Z2310,(R Z5792 u117 117),Z2310,Z2310⟩,⟨Z3357,Z6580,Z3357,Z3357⟩⟩,⟨⟨(R u84 Z906 84),(R (R Z4952 u14 14) u78 78),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1753,Z5475,Z1753,Z1753⟩,⟨Z2507,Z6004,Z2507,Z2507⟩,⟨Z3591,Z6833,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z182,Z3882,(R Z7353 u28 28),Z182⟩,⟨(R Z1203 u20 20),(R (R Z5049 u14 14) u78 78),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z1937,Z5598,Z1937,Z1937⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),(R Z6254 u28 28),(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩⟩,⟨⟨(R Z491 u78 78),Z4771,(R Z7794 u116 116),(R Z491 u78 78)⟩,⟨(R u84 Z1425 84),Z5283,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2187,Z5701,Z2187,Z2187⟩,⟨(R u126 Z3198 126),(R Z6444 u116 116),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u79 (R u71 Z745 71) 79),Z4867,(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5407,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2380 126),Z5821,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3415,Z6632,Z3415,Z3415⟩⟩,⟨⟨(R u84 Z952 84),(R (R Z4969 u14 14) u78 78),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1789,(R Z5499 u117 117),Z1789,Z1789⟩,⟨Z2596,Z6048,Z2596,Z2596⟩,⟨Z3635,(R Z6867 u116 116),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3726,Z6902,(R u1 Z14 1)⟩,⟨Z1025,(R (R Z4993 u14 14) u78 78),Z1025,Z1025⟩,⟨(R u44 Z1826 44),Z5526,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2657,Z6112,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4119 u14 14) u78 78),(R Z7481 u116 116),(R u7 Z306 7)⟩,⟨(R u121 Z1274 121),Z5222,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u7 Z1990 7),(R Z5634 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2959 121),(R Z6312 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R Z543 u67 67),Z4800,(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1475,Z5328,Z1475,Z1475⟩,⟨(R u44 Z2243 44),(R Z5743 u117 117),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3261,Z6500,Z3261,Z3261⟩⟩,⟨⟨(R u1 Z823 1),Z4897,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1694 65),Z5436,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2430,(R Z5859 u117 117),Z2430,Z2430⟩,⟨Z3498,Z6713,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3792,Z7044,(R u1 Z39 1)⟩,⟨Z1082,(R (R Z5014 u14 14) u78 78),Z1082,Z1082⟩,⟨Z1857,Z5552,Z1857,Z1857⟩,⟨(R u54 Z2722 54),Z6172,(R u54 Z2722 54),(R u54 Z2722 54)⟩⟩,⟨⟨(R u1 Z389 1),Z4485,(R (R Z7595 u28 28) u116 116),(R u1 Z389 1)⟩,⟨Z1336,Z5248,Z1336,Z1336⟩,⟨(R u120 Z2070 120),Z5661,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u57 Z3030 57),Z6360,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z578,Z4826,Z578,Z578⟩,⟨(R Z1547 u78 78),Z5361,(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨(R u44 Z2259 44),Z5773,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3322,(R Z6548 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R Z887 u20 20),(R (R Z4935 u14 14) u78 78),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1736,Z5457,Z1736,Z1736⟩,⟨Z2482,Z5980,Z2482,Z2482⟩,⟨Z3550,(R Z6783 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3854,(R Z7217 u28 28),(R u65 Z71 65)⟩,⟨(R u7 Z1135 7),(R (R Z5034 u14 14) u78 78),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1897,Z5580,Z1897,Z1897⟩,⟨Z2840,Z6212,Z2840,Z2840⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4740 u14 14) u78 78),(R (R Z7752 u28 28) u116 116),(R Z462 u14 14)⟩,⟨Z1373,Z5267,Z1373,Z1373⟩,⟨(R u121 Z2125 121),Z5680,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3071,Z6408,Z3071,Z3071⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z4852,(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨(R u79 Z1585 79),Z5390,(R u79 Z1585 79),(R u79 Z1585 79)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5797,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3375,(R Z6594 u116 116),Z3375,Z3375⟩⟩,⟨⟨Z910,(R (R Z4956 u14 14) u78 78),Z910,Z910⟩,⟨Z1757,Z5481,Z1757,Z1757⟩,⟨(R u121 Z2541 121),Z6012,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3606,(R Z6843 u28 28),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z3975 u14 14) u78 78),(R Z7413 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1207 u20 20) u56 56),(R (R Z5056 u14 14) u78 78),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨Z1955,Z5609,Z1955,Z1955⟩,⟨(R u57 Z2939 57),Z6262,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z509,Z4775,Z7809,Z509⟩,⟨(R u84 Z1429 84),Z5292,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u44 Z2193 44),Z5710,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u126 Z3203 126),(R Z6456 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u79 (R u71 Z751 71) 79),Z4871,(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨Z1649,Z5419,Z1649,Z1649⟩,⟨(R u126 Z2391 126),Z5831,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3424,(R Z6646 u116 116),Z3424,Z3424⟩⟩,⟨⟨(R u84 Z998 84),(R (R Z4973 u14 14) u78 78),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1794,Z5508,Z1794,Z1794⟩,⟨(R (R Z2612 u116 116) u118 118),(R Z6062 u28 28),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,⟨Z3644,Z6884,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3733,(R Z6957 u116 116),(R u1 Z18 1)⟩,⟨Z1046,(R (R (R Z4998 u14 14) u78 78) u117 117),Z1046,Z1046⟩,⟨Z1830,Z5534,Z1830,Z1830⟩,⟨(R Z2661 u116 116),Z6124,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),Z4259,(R Z7520 u116 116),(R (R u7 Z317 7) u15 15)⟩,⟨(R u121 Z1280 121),(R Z5231 u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u7 Z1996 7),Z5641,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2963 121),Z6320,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u44 Z550 44),Z4804,(R u44 Z550 44),(R u44 Z550 44)⟩,⟨Z1487,Z5338,Z1487,Z1487⟩,⟨(R u44 Z2247 44),Z5753,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u126 Z3294 126),Z6512,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4921 u14 14) u78 78),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1701 65),Z5441,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u79 Z2437 79),Z5954,(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨Z3505,Z6731,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3800,(R Z7080 u116 116),(R u1 Z43 1)⟩,⟨Z1104,(R (R Z5019 u14 14) u78 78),Z1104,Z1104⟩,⟨(R (R Z1868 u108 108) u116 116),Z5559,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨Z2735,Z6180,Z2735,Z2735⟩⟩,⟨⟨(R u65 Z415 65),Z4567,(R Z7630 u116 116),(R u65 Z415 65)⟩,⟨Z1340,Z5252,Z1340,Z1340⟩,⟨(R u57 Z2086 57),Z5665,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3034 57),Z6370,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z586,(R Z4834 u117 117),Z586,Z586⟩,⟨Z1558,Z5367,Z1558,Z1558⟩,⟨(R u44 Z2263 44),Z5778,(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨Z3328,(R Z6560 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z895,(R (R Z4941 u14 14) u78 78),Z895,Z895⟩,⟨Z1741,Z5464,Z1741,Z1741⟩,⟨Z2495,Z5988,Z2495,Z2495⟩,⟨Z3569,Z6787,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3861,(R (R Z7255 u28 28) u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1143 7),(R (R (R Z5038 u14 14) u78 78) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R (R Z1921 u69 69) u103 103) u117 117),Z5587,(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117)⟩,⟨(R Z2850 u56 56),(R Z6228 u116 116),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨Z480,(R (R Z4744 u14 14) u78 78),(R (R Z7768 u28 28) u116 116),Z480⟩,⟨Z1389,Z5272,Z1389,Z1389⟩,⟨(R u44 Z2140 44),Z5688,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R Z3119 u116 116),Z6416,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u79 Z641 79),Z4857,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1592,Z5396,Z1592,Z1592⟩,⟨Z2336,Z5802,Z2336,Z2336⟩,⟨Z3382,Z6604,Z3382,Z3382⟩⟩,⟨⟨Z935,(R (R Z4960 u14 14) u78 78),Z935,Z935⟩,⟨Z1761,Z5488,Z1761,Z1761⟩,⟨(R Z2556 u117 117),(R Z6024 u116 116),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3614,Z6849,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z247,(R (R Z4063 u14 14) u78 78),(R (R Z7451 u28 28) u116 116),Z247⟩,⟨(R u120 Z1223 120),Z5201,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z1963,(R Z5613 u117 117),Z1963,Z1963⟩,⟨(R u57 Z2947 57),Z6276,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z518 u15 15),(R Z4780 u117 117),(R Z7825 u116 116),(R Z518 u15 15)⟩,⟨(R u84 Z1435 84),Z5298,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u44 Z2198 44),Z5718,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u126 (R Z3210 u118 118) 126),Z6464,(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨Z778,Z4876,Z778,Z778⟩,⟨Z1655,Z5423,Z1655,Z1655⟩,⟨Z2404,Z5838,Z2404,Z2404⟩,⟨Z3430,Z6656,Z3430,Z3430⟩⟩,⟨⟨(R u84 Z1004 84),(R (R Z4979 u14 14) u78 78),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R Z1814 u67 67) u103 103),Z5512,(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨Z2620,Z6074,Z2620,Z2620⟩,⟨Z3651,Z6888,Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3691,Z6893,(R u1 Z5 1)⟩,⟨(R u84 Z1017 84),(R (R Z4984 u14 14) u78 78),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1819,Z5519,Z1819,Z1819⟩,⟨Z2635,Z6092,Z2635,Z2635⟩⟩,⟨⟨(R (R (R Z294 u69 69) u72 72) u78 78),(R (R Z4089 u14 14) u78 78),Z7461,(R (R (R Z294 u69 69) u72 72) u78 78)⟩,⟨(R u57 Z1245 57),Z5210,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z1974 u118 118),(R Z5621 u117 117),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u121 Z2952 121),Z6296,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u79 Z525 79),Z4789,(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1447,(R Z5309 u117 117),Z1447,Z1447⟩,⟨Z2233,Z5731,Z2233,Z2233⟩,⟨(R (R Z3234 u61 61) u64 64),Z6484,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u79 Z791 79),(R Z4885 u117 117),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u1 Z1663 1),Z5429,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2415,(R Z5848 u117 117),Z2415,Z2415⟩,⟨Z3447,(R Z6682 u116 116),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3756,Z6983,(R u65 Z32 65)⟩,⟨(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R Z5006 u14 14) u78 78),(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨(R u44 Z1835 44),Z5543,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2668,Z6134,Z2668,Z2668⟩⟩,⟨⟨(R u7 Z339 7),Z4399,Z7582,(R u7 Z339 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5238,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2052,Z5652,Z2052,Z2052⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6338,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u44 Z559 44),Z4811,(R u44 Z559 44),(R u44 Z559 44)⟩,⟨Z1499,Z5347,Z1499,Z1499⟩,⟨(R u44 Z2252 44),Z5759,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u126 (R u120 Z3305 120) 126),(R Z6528 u116 116),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4927 u14 14) u78 78),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1723,Z5448,Z1723,Z1723⟩,⟨(R Z2448 u103 103),Z5964,(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3522,Z6753,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3824,Z7138,(R u65 Z64 65)⟩,⟨Z1114,(R (R Z5024 u14 14) u78 78),Z1114,Z1114⟩,⟨Z1876,Z5566,Z1876,Z1876⟩,⟨(R u62 (R u54 Z2789 54) 62),(R Z6194 u28 28),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R u65 Z427 65),Z4651,(R Z7676 u116 116),(R u65 Z427 65)⟩,⟨(R Z1362 u28 28),Z5258,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u57 Z2100 57),Z5672,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z3055 121),Z6380,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R Z596 u108 108),Z4842,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1571,(R Z5378 u117 117),Z1571,Z1571⟩,⟨(R u44 Z2268 44),(R Z5785 u117 117),(R u44 Z2268 44),(R u44 Z2268 44)⟩,⟨Z3352,Z6570,Z3352,Z3352⟩⟩,⟨⟨(R u84 Z903 84),(R (R (R Z4948 u14 14) u78 78) u117 117),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1750,Z5472,Z1750,Z1750⟩,⟨Z2504,Z5998,Z2504,Z2504⟩,⟨Z3577,Z6809,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3875,(R Z7305 u116 116),(R Z165 u20 20)⟩,⟨Z1182,(R (R Z5045 u14 14) u78 78),Z1182,Z1182⟩,⟨Z1928,(R Z5594 u117 117),Z1928,Z1928⟩,⟨(R u120 Z2914 120),Z6248,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R Z488 u78 78),(R (R Z4750 u14 14) u78 78),Z7779,(R Z488 u78 78)⟩,⟨Z1421,Z5278,Z1421,Z1421⟩,⟨(R Z2183 u108 108),Z5696,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6428,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u79 (R u71 Z739 71) 79),Z4863,(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨Z1614,Z5402,Z1614,Z1614⟩,⟨Z2346,(R Z5813 u117 117),Z2346,Z2346⟩,⟨Z3390,Z6620,Z3390,Z3390⟩⟩,⟨⟨Z943,(R (R Z4966 u14 14) u78 78),Z943,Z943⟩,⟨Z1773,(R Z5495 u117 117),Z1773,Z1773⟩,⟨(R u54 Z2573 54),Z6036,(R u54 Z2573 54),(R u54 Z2573 54)⟩,⟨Z3620,Z6858,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3713,Z6898,(R u1 Z10 1)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R Z4989 u14 14) u78 78),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u44 Z1823 44),Z5523,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2652,Z6102,Z2652,Z2652⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R (R Z4103 u14 14) u78 78),Z7469,(R (R Z298 u69 69) u78 78)⟩,⟨(R u121 Z1268 121),(R Z5218 u117 117),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u7 Z1984 7),Z5631,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2956 121),Z6306,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u79 Z532 79),(R Z4795 u117 117),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5325,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2239 u108 108),Z5737,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3258,(R Z6494 u28 28),Z3258,Z3258⟩⟩,⟨⟨Z811,(R Z4890 u117 117),Z811,Z811⟩,⟨(R u1 Z1678 1),Z5433,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R Z2426 u15 15),Z5855,(R Z2426 u15 15),(R Z2426 u15 15)⟩,⟨Z3472,(R Z6704 u116 116),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3776,(R Z7025 u116 116),(R u1 Z36 1)⟩,⟨Z1076,(R (R Z5011 u14 14) u78 78),Z1076,Z1076⟩,⟨Z1845,Z5549,Z1845,Z1845⟩,⟨(R (R Z2689 u20 20) u56 56),Z6152,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4455 u117 117),(R Z7591 u28 28),(R u7 Z343 7)⟩,⟨Z1326,(R Z5243 u117 117),Z1326,Z1326⟩,⟨(R Z2056 u56 56),Z5656,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u57 Z3021 57),Z6348,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z574,(R Z4822 u117 117),Z574,Z574⟩,⟨(R u126 Z1539 126),Z5354,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u44 Z2256 44),Z5769,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3319,(R Z6538 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z881,(R (R Z4931 u14 14) u78 78),Z881,Z881⟩,⟨Z1733,Z5454,Z1733,Z1733⟩,⟨Z2463,Z5974,Z2463,Z2463⟩,⟨Z3546,(R Z6777 u116 116),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3835,(R Z7192 u28 28),(R u65 Z68 65)⟩,⟨(R Z1127 u118 118),(R (R Z5029 u14 14) u78 78),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1893,Z5575,Z1893,Z1893⟩,⟨Z2836,Z6202,Z2836,Z2836⟩⟩,⟨⟨Z450,(R (R Z4735 u14 14) u78 78),(R (R Z7739 u28 28) u116 116),Z450⟩,⟨(R Z1366 u28 28),Z5262,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u121 Z2119 121),(R Z5676 u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3059 121),Z6400,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z618,Z4848,Z618,Z618⟩,⟨Z1580,Z5383,Z1580,Z1580⟩,⟨(R (R Z2316 u46 46) u61 61),Z5794,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3359,Z6584,Z3359,Z3359⟩⟩,⟨⟨Z907,(R (R Z4953 u14 14) u78 78),Z907,Z907⟩,⟨Z1754,(R Z5477 u117 117),Z1754,Z1754⟩,⟨(R u57 Z2509 57),Z6006,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3593,(R Z6839 u28 28),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3883,(R (R Z7360 u28 28) u116 116),(R u84 Z183 84)⟩,⟨(R (R Z1204 u20 20) u56 56),(R (R Z5050 u14 14) u78 78),(R (R Z1204 u20 20) u56 56),(R (R Z1204 u20 20) u56 56)⟩,⟨Z1951,(R Z5604 u117 117),Z1951,Z1951⟩,⟨(R u120 (R (R Z2927 u116 116) u118 118) 120),(R Z6256 u28 28),(R u120 (R (R Z2927 u116 116) u118 118) 120),(R u120 (R (R Z2927 u116 116) u118 118) 120)⟩⟩,⟨⟨(R Z492 u78 78),Z4772,Z7795,(R Z492 u78 78)⟩,⟨Z1426,Z5284,Z1426,Z1426⟩,⟨(R Z2188 u108 108),(R Z5703 u117 117),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u126 Z3199 126),Z6446,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u79 (R u71 Z746 71) 79),Z4868,(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨Z1637,Z5411,Z1637,Z1637⟩,⟨(R u126 Z2382 126),Z5822,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3417,Z6634,Z3417,Z3417⟩⟩,⟨⟨Z958,(R (R Z4970 u14 14) u78 78),Z958,Z958⟩,⟨Z1790,Z5502,Z1790,Z1790⟩,⟨(R (R Z2607 u116 116) u118 118),Z6052,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,⟨Z3637,(R Z6872 u116 116),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3727,Z6906,(R u1 Z15 1)⟩,⟨Z1027,(R (R Z4995 u14 14) u78 78),Z1027,Z1027⟩,⟨(R u44 Z1827 44),(R Z5528 u117 117),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2658,Z6114,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z309 7),Z4197,(R Z7486 u116 116),(R u7 Z309 7)⟩,⟨(R u121 Z1276 121),Z5223,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u7 Z1992 7),Z5636,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2960 121),Z6314,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z546,Z4801,Z546,Z546⟩,⟨Z1478,Z5330,Z1478,Z1478⟩,⟨(R u44 Z2244 44),Z5745,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u126 Z3291 126),Z6502,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4899 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1695 65),Z5437,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u79 Z2431 79),(R Z5864 u117 117),(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨Z3500,Z6716,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3793,(R Z7072 u28 28),(R u1 Z40 1)⟩,⟨Z1088,(R (R Z5015 u14 14) u78 78),Z1088,Z1088⟩,⟨(R (R Z1865 u108 108) u116 116),Z5553,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R u54 Z2723 54),Z6174,(R u54 Z2723 54),(R u54 Z2723 54)⟩⟩,⟨⟨(R u1 Z392 1),Z4511,(R Z7596 u28 28),(R u1 Z392 1)⟩,⟨Z1337,Z5249,Z1337,Z1337⟩,⟨(R u120 Z2073 120),Z5662,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u57 Z3031 57),(R Z6362 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z580,Z4827,Z580,Z580⟩,⟨Z1553,Z5363,Z1553,Z1553⟩,⟨(R u44 Z2260 44),Z5774,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3323,(R Z6550 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u84 Z891 84),(R (R Z4937 u14 14) u78 78),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1738,Z5458,Z1738,Z1738⟩,⟨Z2484,Z5982,Z2484,Z2484⟩,⟨Z3563,Z6784,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3858,Z7240,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1137 7),(R (R Z5035 u14 14) u78 78),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1902,(R Z5582 u117 117),Z1902,Z1902⟩,⟨Z2842,Z6216,Z2842,Z2842⟩⟩,⟨⟨Z469,(R (R Z4741 u14 14) u78 78),(R Z7753 u28 28),Z469⟩,⟨Z1375,Z5268,Z1375,Z1375⟩,⟨(R u121 Z2126 121),(R Z5683 u117 117),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u44 Z3079 44),(R Z6410 u28 28),(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨(R Z625 u15 15),Z4853,(R Z625 u15 15),(R Z625 u15 15)⟩,⟨Z1586,Z5391,Z1586,Z1586⟩,⟨(R Z2321 u61 61),(R Z5798 u117 117),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3376,(R Z6596 u116 116),Z3376,Z3376⟩⟩,⟨⟨Z915,(R (R Z4957 u14 14) u78 78),Z915,Z915⟩,⟨Z1758,Z5483,Z1758,Z1758⟩,⟨(R u121 Z2542 121),Z6018,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3609,(R (R Z6846 u28 28) u116 116),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4055 u14 14) u78 78),Z7414,(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1208 u20 20) u56 56),Z5196,(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨Z1957,Z5610,Z1957,Z1957⟩,⟨(R u57 Z2941 57),Z6264,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z514 u15 15),Z4777,(R Z7810 u116 116),(R Z514 u15 15)⟩,⟨Z1430,(R Z5294 u117 117),Z1430,Z1430⟩,⟨(R u44 Z2194 44),Z5711,(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨(R u126 Z3205 126),Z6458,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4872 u117 117),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1650,Z5420,Z1650,Z1650⟩,⟨(R Z2396 u78 78),(R Z5833 u117 117),(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3425,(R Z6648 u116 116),Z3425,Z3425⟩⟩,⟨⟨(R u84 Z999 84),(R (R (R Z4975 u14 14) u78 78) u117 117),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1799,Z5509,Z1799,Z1799⟩,⟨Z2613,Z6068,Z2613,Z2613⟩,⟨Z3645,Z6885,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3735,Z6960,(R u65 Z21 65)⟩,⟨Z1047,(R (R Z5000 u14 14) u78 78),Z1047,Z1047⟩,⟨Z1831,Z5535,Z1831,Z1831⟩,⟨(R Z2662 u116 116),Z6126,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u7 Z335 7),Z4283,(R (R Z7529 u28 28) u116 116),(R u7 Z335 7)⟩,⟨Z1282,Z5234,Z1282,Z1282⟩,⟨(R u7 Z1997 7),Z5642,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2964 121),Z6324,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z551,Z4806,Z551,Z551⟩,⟨Z1495,Z5339,Z1495,Z1495⟩,⟨(R u44 Z2248 44),Z5754,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u126 (R u120 Z3301 120) 126),Z6516,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4922 u14 14) u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1703 65),Z5443,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2439,Z5956,Z2439,Z2439⟩,⟨Z3506,Z6733,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3805,Z7084,(R u1 Z44 1)⟩,⟨Z1105,(R (R Z5020 u14 14) u78 78),Z1105,Z1105⟩,⟨(R (R Z1869 u108 108) u116 116),Z5560,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R Z2745 u61 61),Z6184,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u65 Z418 65),Z4587,(R Z7641 u116 116),(R u65 Z418 65)⟩,⟨Z1341,Z5253,Z1341,Z1341⟩,⟨(R u57 Z2089 57),Z5666,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3045 121),Z6372,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z589,Z4837,Z589,Z589⟩,⟨Z1560,(R Z5369 u117 117),Z1560,Z1560⟩,⟨(R u44 Z2264 44),(R Z5779 u117 117),(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨Z3333,(R (R Z6562 u28 28) u116 116),Z3333,Z3333⟩⟩,⟨⟨Z897,(R (R Z4942 u14 14) u78 78),Z897,Z897⟩,⟨Z1743,Z5466,Z1743,Z1743⟩,⟨Z2500,(R Z5990 u28 28),Z2500,Z2500⟩,⟨Z3570,Z6788,Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z141,Z3862,Z7258,Z141⟩,⟨(R u7 Z1145 7),(R (R Z5040 u14 14) u78 78),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z1922 u69 69) u117 117),Z5588,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u120 Z2856 120),Z6232,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨Z481,(R (R Z4745 u14 14) u78 78),Z7769,Z481⟩,⟨Z1390,(R Z5273 u117 117),Z1390,Z1390⟩,⟨(R u44 Z2151 44),(R Z5689 u117 117),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R Z3120 u108 108),Z6418,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z644,Z4858,Z644,Z644⟩,⟨(R u79 Z1595 79),Z5397,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2339,(R Z5803 u117 117),Z2339,Z2339⟩,⟨Z3384,Z6606,Z3384,Z3384⟩⟩,⟨⟨(R Z938 u20 20),(R (R Z4961 u14 14) u78 78),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1762,Z5489,Z1762,Z1762⟩,⟨Z2560,Z6026,Z2560,Z2560⟩,⟨Z3615,Z6851,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R Z268 u14 14),(R (R Z4067 u14 14) u78 78),Z7454,(R Z268 u14 14)⟩,⟨(R u120 (R u84 Z1226 84) 120),Z5202,(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨Z1965,Z5615,Z1965,Z1965⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6284,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z519 u15 15),Z4782,(R Z7830 u116 116),(R Z519 u15 15)⟩,⟨(R u84 Z1437 84),(R Z5299 u117 117),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2202,Z5719,Z2202,Z2202⟩,⟨Z3211,Z6466,Z3211,Z3211⟩⟩,⟨⟨(R (R Z779 u14 14) u15 15),(R Z4879 u117 117),(R (R Z779 u14 14) u15 15),(R (R Z779 u14 14) u15 15)⟩,⟨Z1656,Z5424,Z1656,Z1656⟩,⟨Z2407,(R Z5839 u117 117),Z2407,Z2407⟩,⟨Z3441,Z6664,Z3441,Z3441⟩⟩,⟨⟨(R u84 Z1007 84),(R (R Z4980 u14 14) u78 78),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1815 u67 67),Z5513,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨Z2623,Z6076,Z2623,Z2623⟩,⟨Z3661,Z6889,Z3661,Z3661⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3692,Z6894,(R u1 Z6 1)⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R Z4985 u14 14) u78 78),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u44 Z1820 44),Z5520,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2637,(R Z6094 u116 116),Z2637,Z2637⟩⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u78 78),(R (R Z4091 u14 14) u78 78),Z7463,(R (R (R Z295 u69 69) u72 72) u78 78)⟩,⟨(R u57 Z1248 57),Z5211,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z1975 u118 118),Z5624,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z2953 121),Z6298,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u79 Z526 79),Z4790,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1461,Z5312,Z1461,Z1461⟩,⟨(R Z2236 u108 108),Z5732,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z6486 u116 116),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u79 Z794 79),Z4887,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u1 Z1666 1),Z5430,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2418,(R Z5849 u117 117),Z2418,Z2418⟩,⟨Z3469,(R Z6684 u116 116),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3757,(R Z6990 u116 116),(R u65 Z33 65)⟩,⟨(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R Z5007 u14 14) u78 78),(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117)⟩,⟨(R u44 Z1836 44),Z5544,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2669,Z6136,Z2669,Z2669⟩⟩,⟨⟨(R u7 Z340 7),(R Z4405 u117 117),(R Z7588 u28 28),(R u7 Z340 7)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5239,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R Z2053 u56 56),Z5653,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3018,Z6340,Z3018,Z3018⟩⟩,⟨⟨(R u44 Z561 44),Z4812,(R u44 Z561 44),(R u44 Z561 44)⟩,⟨(R u126 Z1530 126),(R Z5348 u117 117),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u44 Z2253 44),Z5760,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R u126 Z3306 126),Z6532,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z859,(R (R Z4928 u14 14) u78 78),Z859,Z859⟩,⟨Z1724,(R Z5450 u117 117),Z1724,Z1724⟩,⟨Z2454,Z5968,Z2454,Z2454⟩,⟨Z3524,(R Z6754 u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3825,Z7158,(R u65 Z65 65)⟩,⟨(R Z1124 u118 118),(R (R (R Z5025 u14 14) u78 78) u117 117),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1879,(R Z5568 u117 117),Z1879,Z1879⟩,⟨(R u62 (R u54 Z2790 54) 62),(R Z6196 u28 28),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u65 Z428 65),Z4691,(R Z7696 u28 28),(R u65 Z428 65)⟩,⟨(R Z1363 u28 28),Z5259,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2112 121),Z5673,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3056 121),Z6384,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R Z597 u108 108),Z4843,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R Z1574 u15 15),Z5380,(R Z1574 u15 15),(R Z1574 u15 15)⟩,⟨Z2295,Z5788,Z2295,Z2295⟩,⟨Z3353,Z6572,Z3353,Z3353⟩⟩,⟨⟨(R u84 Z904 84),(R (R Z4950 u14 14) u78 78),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1751,Z5473,Z1751,Z1751⟩,⟨(R Z2505 u108 108),Z6000,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3579,Z6830,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3880,(R Z7322 u28 28),(R Z166 u20 20)⟩,⟨Z1184,(R (R Z5046 u14 14) u78 78),Z1184,Z1184⟩,⟨Z1931,Z5596,Z1931,Z1931⟩,⟨(R u120 Z2924 120),Z6250,(R u120 Z2924 120),(R u120 Z2924 120)⟩⟩,⟨⟨(R Z489 u78 78),Z4769,(R Z7780 u116 116),(R Z489 u78 78)⟩,⟨(R u84 Z1422 84),Z5279,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2185 u108 108),(R Z5698 u117 117),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6432,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u79 (R u71 Z740 71) 79),(R Z4864 u117 117),(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨(R (R Z1627 u28 28) u30 30),Z5403,(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨Z2347,Z5816,Z2347,Z2347⟩,⟨Z3412,(R Z6622 u116 116),Z3412,Z3412⟩⟩,⟨⟨(R u84 Z945 84),(R (R Z4967 u14 14) u78 78),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1787,Z5497,Z1787,Z1787⟩,⟨Z2576,Z6040,Z2576,Z2576⟩,⟨Z3632,(R Z6861 u116 116),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3718,(R Z6899 u116 116),(R u1 Z12 1)⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R Z4990 u14 14) u78 78),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1824,Z5524,Z1824,Z1824⟩,⟨Z2655,Z6104,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z303 7),(R (R (R Z4107 u14 14) u78 78) u117 117),(R Z7472 u116 116),(R u7 Z303 7)⟩,⟨(R u121 Z1270 121),Z5220,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u7 Z1986 7),Z5632,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2957 121),Z6308,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z535,Z4797,Z535,Z535⟩,⟨(R (R Z1471 u30 30) u61 61),Z5326,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2240 u108 108),(R Z5739 u117 117),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3259,(R Z6496 u28 28),Z3259,Z3259⟩⟩,⟨⟨(R u1 Z814 1),Z4892,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1689 65),Z5434,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2427 u15 15),Z5856,(R Z2427 u15 15),(R Z2427 u15 15)⟩,⟨Z3489,Z6708,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3786,Z7038,(R u1 Z37 1)⟩,⟨Z1077,(R (R Z5012 u14 14) u78 78),Z1077,Z1077⟩,⟨Z1848,Z5550,Z1848,Z1848⟩,⟨(R (R Z2691 u20 20) u56 56),(R Z6162 u116 116),(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩⟩,⟨⟨(R u7 Z344 7),Z4467,(R Z7592 u28 28),(R u7 Z344 7)⟩,⟨Z1328,Z5246,Z1328,Z1328⟩,⟨Z2067,Z5657,Z2067,Z2067⟩,⟨(R u57 Z3022 57),Z6352,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z575,Z4824,Z575,Z575⟩,⟨(R u126 Z1541 126),Z5356,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u44 Z2257 44),(R Z5770 u117 117),(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3320,(R Z6542 u28 28),Z3320,Z3320⟩⟩,⟨⟨Z882,(R (R Z4932 u14 14) u78 78),Z882,Z882⟩,⟨Z1734,Z5455,Z1734,Z1734⟩,⟨(R u44 Z2472 44),Z5976,(R u44 Z2472 44),(R u44 Z2472 44)⟩,⟨Z3547,Z6780,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3837,Z7193,(R u65 Z69 65)⟩,⟨(R Z1128 u118 118),(R (R Z5030 u14 14) u78 78),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z1894,Z5576,Z1894,Z1894⟩,⟨Z2837,Z6204,Z2837,Z2837⟩⟩,⟨⟨Z456,(R (R Z4737 u14 14) u78 78),(R Z7741 u28 28),Z456⟩,⟨Z1369,(R Z5264 u117 117),Z1369,Z1369⟩,⟨(R u121 Z2121 121),Z5678,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3060 121),Z6404,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4849,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u79 Z1582 79),Z5384,(R u79 Z1582 79),(R u79 Z1582 79)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5795,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3372,Z6590,Z3372,Z3372⟩⟩,⟨⟨Z908,(R (R Z4954 u14 14) u78 78),Z908,Z908⟩,⟨Z1755,Z5479,Z1755,Z1755⟩,⟨(R u57 Z2518 57),Z6008,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3594,(R Z6840 u28 28),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3885,Z7367,(R u84 Z187 84)⟩,⟨(R (R Z1205 u20 20) u56 56),(R (R (R Z5052 u14 14) u78 78) u117 117),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z1952,Z5607,Z1952,Z1952⟩,⟨(R u120 (R Z2928 u118 118) 120),Z6258,(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩⟩,⟨⟨Z493,Z4773,Z7798,Z493⟩,⟨Z1427,Z5286,Z1427,Z1427⟩,⟨Z2189,Z5707,Z2189,Z2189⟩,⟨(R u126 Z3200 126),Z6448,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u79 (R u71 Z748 71) 79),Z4869,(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨Z1640,(R Z5414 u117 117),Z1640,Z1640⟩,⟨(R u126 Z2386 126),Z5826,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3420,Z6636,Z3420,Z3420⟩⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R (R Z4971 u14 14) u78 78),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z1791,(R Z5504 u117 117),Z1791,Z1791⟩,⟨(R (R Z2608 u116 116) u118 118),Z6056,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,⟨Z3641,(R Z6876 u116 116),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3729,Z6933,(R u1 Z16 1)⟩,⟨Z1032,(R (R Z4996 u14 14) u78 78),Z1032,Z1032⟩,⟨Z1828,Z5531,Z1828,Z1828⟩,⟨Z2659,Z6120,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z312 7),Z4229,(R Z7491 u28 28),(R u7 Z312 7)⟩,⟨(R u121 Z1277 121),Z5224,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u7 Z1993 7),Z5638,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2961 121),Z6316,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z547,Z4802,Z547,Z547⟩,⟨Z1481,Z5333,Z1481,Z1481⟩,⟨(R u44 Z2245 44),(R Z5748 u117 117),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u126 (R u120 Z3292 120) 126),Z6504,(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4900 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1698 65),Z5438,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2433,(R Z5865 u117 117),Z2433,Z2433⟩,⟨Z3501,Z6720,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3795,Z7077,(R u1 Z41 1)⟩,⟨(R u54 Z1089 54),(R (R Z5016 u14 14) u78 78),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R Z1866 u108 108),(R Z5555 u117 117),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u54 Z2726 54),Z6176,(R u54 Z2726 54),(R u54 Z2726 54)⟩⟩,⟨⟨(R u1 Z398 1),Z4531,Z7602,(R u1 Z398 1)⟩,⟨Z1338,Z5250,Z1338,Z1338⟩,⟨(R (R Z2078 u72 72) u103 103),Z5663,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u57 Z3032 57),(R Z6364 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z583,Z4831,Z583,Z583⟩,⟨Z1554,Z5364,Z1554,Z1554⟩,⟨(R u44 Z2261 44),(R Z5775 u117 117),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3325,(R Z6552 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u84 Z892 84),(R (R Z4939 u14 14) u78 78),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1739,(R Z5460 u117 117),Z1739,Z1739⟩,⟨Z2489,Z5984,Z2489,Z2489⟩,⟨Z3564,Z6785,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3859,Z7242,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1139 7),(R (R Z5036 u14 14) u78 78),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z1919 u69 69) u103 103),(R Z5583 u117 117),(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨Z2843,Z6224,Z2843,Z2843⟩⟩,⟨⟨Z470,(R (R Z4742 u14 14) u78 78),(R Z7756 u28 28),Z470⟩,⟨Z1384,Z5270,Z1384,Z1384⟩,⟨(R u121 Z2128 121),Z5686,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6412 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u79 Z637 79),Z4854,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u79 Z1589 79),(R Z5393 u117 117),(R u79 Z1589 79),(R u79 Z1589 79)⟩,⟨Z2323,Z5800,Z2323,Z2323⟩,⟨Z3378,Z6600,Z3378,Z3378⟩⟩,⟨⟨Z917,(R (R Z4958 u14 14) u78 78),Z917,Z917⟩,⟨Z1759,(R Z5484 u117 117),Z1759,Z1759⟩,⟨(R u121 Z2547 121),Z6020,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3610,(R Z6847 u28 28),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4059 u14 14) u78 78),(R Z7444 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1219 84),Z5197,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z1959,Z5611,Z1959,Z1959⟩,⟨(R u57 Z2945 57),Z6268,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z515 u15 15),Z4778,(R Z7815 u116 116),(R Z515 u15 15)⟩,⟨(R u84 Z1431 84),Z5296,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u44 Z2195 44),(R Z5713 u117 117),(R u44 Z2195 44),(R u44 Z2195 44)⟩,⟨(R u126 Z3206 126),Z6460,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z758,Z4874,Z758,Z758⟩,⟨Z1653,Z5421,Z1653,Z1653⟩,⟨Z2401,(R Z5834 u117 117),Z2401,Z2401⟩,⟨Z3427,Z6650,Z3427,Z3427⟩⟩,⟨⟨(R u84 Z1001 84),(R (R Z4977 u14 14) u78 78),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1805,Z5510,Z1805,Z1805⟩,⟨Z2614,Z6070,Z2614,Z2614⟩,⟨Z3647,Z6886,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3738,(R Z6961 u28 28),(R u65 Z22 65)⟩,⟨Z1049,(R (R Z5001 u14 14) u78 78),Z1049,Z1049⟩,⟨(R u44 Z1832 44),(R Z5538 u117 117),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R Z2663 u116 116),Z6128,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u7 Z336 7),Z4319,(R Z7568 u28 28),(R u7 Z336 7)⟩,⟨Z1288,Z5235,Z1288,Z1288⟩,⟨Z2030,(R Z5643 u117 117),Z2030,Z2030⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6326,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u44 Z553 44),Z4807,(R u44 Z553 44),(R u44 Z553 44)⟩,⟨Z1496,Z5342,Z1496,Z1496⟩,⟨(R u44 Z2249 44),Z5755,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u126 Z3302 126),Z6522,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4924 u14 14) u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1704 65),Z5444,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u79 Z2440 79),Z5958,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3517,(R Z6738 u28 28),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3806,(R Z7097 u28 28),(R u1 Z45 1)⟩,⟨Z1107,(R (R Z5021 u14 14) u78 78),Z1107,Z1107⟩,⟨(R (R Z1870 u108 108) u116 116),Z5561,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R u62 (R u54 Z2777 54) 62),Z6188,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨(R u65 Z421 65),Z4595,(R (R Z7650 u28 28) u116 116),(R u65 Z421 65)⟩,⟨Z1355,(R Z5254 u117 117),Z1355,Z1355⟩,⟨(R u57 Z2091 57),(R Z5668 u117 117),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z3046 121),Z6374,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z593,Z4838,Z593,Z593⟩,⟨Z1564,Z5373,Z1564,Z1564⟩,⟨(R u44 Z2265 44),Z5781,(R u44 Z2265 44),(R u44 Z2265 44)⟩,⟨Z3339,(R (R Z6564 u28 28) u116 116),Z3339,Z3339⟩⟩,⟨⟨Z899,(R (R Z4944 u14 14) u78 78),Z899,Z899⟩,⟨Z1744,Z5467,Z1744,Z1744⟩,⟨(R Z2501 u108 108),(R Z5992 u28 28),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3572,(R Z6791 u116 116),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3864,Z7262,(R Z162 u20 20)⟩,⟨(R u7 Z1146 7),(R (R Z5041 u14 14) u78 78),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),Z5589,(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨(R (R (R Z2877 u87 87) u103 103) u117 117),Z6236,(R (R (R Z2877 u87 87) u103 103) u117 117),(R (R (R Z2877 u87 87) u103 103) u117 117)⟩⟩,⟨⟨Z482,(R (R Z4746 u14 14) u78 78),(R Z7774 u116 116),Z482⟩,⟨Z1391,Z5275,Z1391,Z1391⟩,⟨(R (R Z2161 u46 46) u58 58),Z5691,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R Z3121 u108 108) u116 116),Z6420,(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R (R Z650 u69 69) u78 78),Z4859,(R (R Z650 u69 69) u78 78),(R (R Z650 u69 69) u78 78)⟩,⟨(R u79 Z1598 79),Z5398,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨Z2342,Z5805,Z2342,Z2342⟩,⟨Z3385,Z6610,Z3385,Z3385⟩⟩,⟨⟨(R Z940 u20 20),(R (R (R Z4962 u14 14) u78 78) u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1763,(R Z5490 u117 117),Z1763,Z1763⟩,⟨(R u54 Z2561 54),Z6028,(R u54 Z2561 54),(R u54 Z2561 54)⟩,⟨Z3616,Z6853,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R Z269 u14 14),(R (R Z4071 u14 14) u78 78),Z7456,(R Z269 u14 14)⟩,⟨Z1235,(R Z5204 u117 117),Z1235,Z1235⟩,⟨Z1968,Z5616,Z1968,Z1968⟩,⟨(R u121 Z2949 121),(R Z6288 u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u79 Z520 79),Z4783,Z7831,(R u79 Z520 79)⟩,⟨(R u84 Z1438 84),Z5301,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2207,(R Z5721 u117 117),Z2207,Z2207⟩,⟨Z3231,Z6468,Z3231,Z3231⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z4882,(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨Z1657,Z5425,Z1657,Z1657⟩,⟨Z2409,Z5841,Z2409,Z2409⟩,⟨Z3443,(R Z6668 u116 116),Z3443,Z3443⟩⟩,⟨⟨(R u84 Z1008 84),(R (R Z4981 u14 14) u78 78),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R Z1816 u67 67) u103 103),Z5514,(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,⟨Z2626,Z6080,Z2626,Z2626⟩,⟨Z3663,Z6890,Z3663,Z3663⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40199 ok40199)
