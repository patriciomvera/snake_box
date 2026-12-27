import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s34898 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3514795) (lf 57349) (lf 57349)) (node (lf 8412526040113556504708) (lf 9371981903129110954012) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217821732469624815622) (lf 8855464081656258527296) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 69826572574823) (lf 1130500274499485732) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 80999653353768227677749252) (lf 94563100622859) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3288719403) (lf 8486322028001467220020) (lf 3288719403) (lf 3288719403)) (node (lf 5436465227) (lf 1144034160575987788) (lf 5436465227) (lf 5436465227)) (node (lf 8523800663) (lf 1130525566220091472) (lf 8523800663) (lf 8523800663))) (node (node (lf 10256777027746147745798) (lf 1026943867054456843) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 11437512784544503578646) (lf 8412616117599299239990) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 103972048137830297584074776) (lf 9371954915616207143002) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3293443) (lf 8191102043237306908684) (lf 3293443) (lf 3293443))) (node (node (lf 86322065875085) (lf 9150666008041444212760) (lf 86322065875085) (lf 86322065875085)) (node (lf 34638576148527) (lf 1144016568389828666) (lf 34638576148527) (lf 34638576148527)) (node (lf 7181475939) (lf 138001058463756) (lf 7181475939) (lf 7181475939)) (node (lf 3375405) (lf 909828290939273254) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1335429) (lf 3408241) (lf 1335429) (lf 1335429)) (node (lf 12416589991) (lf 837764095804915756) (lf 12416589991) (lf 12416589991)) (node (lf 48933703852103) (lf 1026930672914759752) (lf 48933703852103) (lf 48933703852103)) (node (lf 139654084813030) (lf 137999850078246) (lf 139654084813030) (lf 139654084813030))) (node (node (lf 9961593105863934033926) (lf 864793387331960843) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 11216124826914795126800) (lf 8043681235024925491252) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 101553310987325458780586000) (lf 14362165334) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8121147481) (lf 675614716802023432) (lf 8121147481) (lf 8121147481))) (node (node (lf 48929945346069) (lf 98966247473176) (lf 48929945346069) (lf 48929945346069)) (node (lf 12953526455) (lf 8265105215404137693238) (lf 12953526455) (lf 12953526455)) (node (lf 9224371956382669815962) (lf 9150666047623862812768) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3260685) (lf 81369766297620) (lf 3260685) (lf 3260685))) (node (node (lf 53328528777241) (lf 8486322014807327686684) (lf 53328528777241) (lf 53328528777241)) (node (lf 35738356162593) (lf 8486484160886587736122) (lf 35738356162593) (lf 35738356162593)) (node (lf 1099008066820260004) (lf 1130512368053829652) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3522869) (lf 1071957878195994672) (lf 3522869) (lf 3522869)))) (node (node (node (lf 4630814725) (lf 3219847) (lf 4630814725) (lf 4630814725)) (node (lf 58827831894059) (lf 126455380754476) (lf 58827831894059) (lf 58827831894059)) (node (lf 114912455614661) (lf 9150548940839411433544) (lf 114912455614661) (lf 114912455614661)) (node (lf 9445818464107209818288) (lf 1130512369932877872) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 5570224147) (lf 1080969471201902599) (lf 5570224147) (lf 5570224147)) (node (lf 3959840787) (lf 139650057355316) (lf 3959840787) (lf 3959840787)) (node (lf 14698569923) (lf 139653010145376) (lf 14698569923) (lf 14698569923)) (node (lf 2007277) (lf 7674737322161552801800) (lf 2007277) (lf 2007277))) (node (node (lf 828746454143238280) (lf 109961363914776) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 34638576050203) (lf 8855473083357955145782) (lf 34638576050203) (lf 34638576050203)) (node (lf 69825364418639) (lf 9372026979807314968678) (lf 69825364418639) (lf 69825364418639)) (node (lf 3227927) (lf 7674755343157132083220) (lf 3227927) (lf 3227927))) (node (node (lf 11476967587) (lf 8412580074508629049372) (lf 11476967587) (lf 11476967587)) (node (lf 5570650179) (lf 1116994970223198266) (lf 5570650179) (lf 5570650179)) (node (lf 1108016365720846534) (lf 137998776336406) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3473729) (lf 7674737351848366751806) (lf 3473729) (lf 3473729)))) (node (node (node (lf 40133852274697) (lf 1026904284635267083) (lf 40133852274697) (lf 40133852274697)) (node (lf 1351106279510458404) (lf 1035922479409578028) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 99740291233317385788735498) (lf 1080973869248757832) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2056419) (lf 1130514569895690302) (lf 2056419) (lf 2056419))) (node (node (lf 86321931657363) (lf 14362001419) (lf 86321931657363) (lf 86321931657363)) (node (lf 99517816152213) (lf 9150422830154240180278) (lf 99517816152213) (lf 99517816152213)) (node (lf 999917328870719638) (lf 8412697199984778100822) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 17249067201) (lf 666609716570521612) (lf 17249067201) (lf 17249067201))) (node (node (lf 14698127515) (lf 139648178307096) (lf 14698127515) (lf 14698127515)) (node (lf 12685107373) (lf 8855301948771138011194) (lf 12685107373) (lf 12685107373)) (node (lf 6510338137) (lf 1130507969201946632) (lf 6510338137) (lf 6510338137)) (node (lf 3244321) (lf 8781541976481743814682) (lf 3244321) (lf 3244321))) (node (node (lf 10773348927599370608644) (lf 125354795368476) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 11953940559313576148996) (lf 119859653066816) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1621357445350457416) (lf 1130534358689366042) (lf 1621357445350457416) (lf 1621357445350457416)) (lf 3178833)))) (node (node (node (node (lf 548869) (lf 3539301) (lf 548869) (lf 548869)) (node (lf 10846928735012479320070) (lf 9372026939125384740892) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 127007083520195) (lf 8855473088855513284672) (lf 127007083520195) (lf 127007083520195)) (node (lf 61030076833871) (lf 1130512369127571492) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 94568470126724) (lf 837768490630152203) (lf 94568470126724) (lf 94568470126724)) (node (lf 3154468903) (lf 7379535397975390371892) (lf 3154468903) (lf 3154468903)) (node (lf 6375989323) (lf 1035953265466703948) (lf 6375989323) (lf 6375989323)) (node (lf 7986667575) (lf 5460866824533992112136) (lf 7986667575) (lf 7986667575))) (node (node (lf 100615582834835) (lf 1080989262411497483) (lf 100615582834835) (lf 100615582834835)) (node (lf 105015777091751) (lf 1035927976699068470) (lf 105015777091751) (lf 105015777091751)) (node (lf 6376087579) (lf 1035947768177016922) (lf 6376087579) (lf 6376087579)) (node (lf 3514795) (lf 101164465717260) (lf 3514795) (lf 3514795))) (node (node (lf 103364630364308) (lf 8412490002516081475612) (lf 103364630364308) (lf 103364630364308)) (node (lf 11732696719620923932718) (lf 125356808634426) (lf 11732696719620923932718) (lf 11732696719620923932718)) (node (lf 15369789635) (lf 1130525561656688652) (lf 15369789635) (lf 15369789635)) (node (lf 3522861) (lf 1071957877524906022) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1597603) (lf 3391859) (lf 1597603) (lf 1597603)) (node (lf 11879620745) (lf 8412580083304722071596) (lf 11879620745) (lf 11879620745)) (node (lf 48933166964745) (lf 1144024264971223112) (lf 48933166964745) (lf 48933166964745)) (node (lf 62129856716849) (lf 138001058709546) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5435957261) (lf 963872580610506763) (lf 5435957261) (lf 5435957261)) (node (lf 12953460909) (lf 9371846808334429126708) (lf 12953460909) (lf 12953460909)) (node (lf 15034097864) (lf 123159932829786) (lf 15034097864) (lf 15034097864)) (node (lf 1153058410315284664) (lf 74772696530952) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 18143619751945) (lf 6863008534118911098904) (lf 18143619751945) (lf 18143619751945)) (node (lf 16711622839) (lf 8265123229802647207990) (lf 16711622839) (lf 16711622839)) (node (lf 794701) (lf 9150621013826612281444) (lf 794701) (lf 794701)) (node (lf 3211535) (lf 828753600833699860) (lf 3211535) (lf 3211535))) (node (node (lf 10625612834976674545680) (lf 7379535384781250838556) (lf 10625612834976674545680) (lf 10625612834976674545680)) (node (lf 175926222913568) (lf 8855446063959214129210) (lf 175926222913568) (lf 175926222913568)) (node (lf 1892455) (lf 1130488178931875862) (lf 1892455) (lf 1892455)) (node (lf 3522871) (lf 104465953390654) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13221568645) (lf 3408255) (lf 13221568645) (lf 13221568645)) (node (lf 90068884532267569981440010) (lf 139649520484396) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 114362699792580) (lf 8412724213885960978504) (lf 114362699792580) (lf 114362699792580)) (node (lf 974899) (lf 1130534360165761072) (lf 974899) (lf 974899))) (node (node (lf 12013707411) (lf 13422362631) (lf 12013707411) (lf 12013707411)) (node (lf 12148170899) (lf 9371981916323250487348) (lf 12148170899) (lf 12148170899)) (node (lf 48934106587159) (lf 136354743648356) (lf 48934106587159) (lf 48934106587159)) (node (lf 69826438225983) (lf 5682263784414951669772) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 101165338640520) (lf 9150485864056349065240) (lf 101165338640520) (lf 101165338640520)) (node (lf 1414162721943142426) (lf 1116992771199942710) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 12913288357382577635406) (lf 1144050653250650218) (lf 12913288357382577635406) (lf 12913288357382577635406)) (node (lf 3408153) (lf 7010501420816051503126) (lf 3408153) (lf 3408153))) (node (node (lf 12013854883) (lf 8043681221830785957916) (lf 12013854883) (lf 12013854883)) (node (lf 14161584323) (lf 900825483691229248) (lf 14161584323) (lf 14161584323)) (node (lf 1108016365720617126) (lf 1130493676758532122) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3195205) (lf 1071961172301512766) (lf 3195205) (lf 3195205)))) (node (node (node (lf 9740205143286557491204) (lf 819740897712504843) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 97318390292621) (lf 1080958476085968940) (lf 97318390292621) (lf 97318390292621)) (node (lf 14631395522) (lf 9372062992111659581512) (lf 14631395522) (lf 14631395522)) (node (lf 1859763) (lf 1130534361105285182) (lf 1859763) (lf 1859763))) (node (node (lf 99516339658901) (lf 15301640199) (lf 99516339658901) (lf 99516339658901)) (node (lf 9002857885867424759956) (lf 105565330604086) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076798001593970114710) (lf 9371927891819419615318) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17248952545) (lf 6272568601973985820684) (lf 17248952545) (lf 17248952545))) (node (node (lf 14698373275) (lf 8412697165899917639704) (lf 14698373275) (lf 14698373275)) (node (lf 12953559197) (lf 109963645616186) (lf 12953559197) (lf 12953559197)) (node (lf 53332690018337) (lf 1130517864806744072) (lf 53332690018337) (lf 53332690018337)) (node (lf 3227941) (lf 828753601907441700) (lf 3227941) (lf 3227941))) (node (node (lf 125905692565667) (lf 136349911810076) (lf 125905692565667) (lf 125905692565667)) (node (lf 109964384813188) (lf 12885770304) (lf 109964384813188) (lf 109964384813188)) (node (lf 1630363545428901930) (lf 138000520839200) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3359063)))) (node (node (node (node (lf 155659) (lf 3359083) (lf 155659) (lf 155659)) (node (lf 88859811120685952352403462) (lf 100067101294636) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 126457260597442) (lf 1116998268758081600) (lf 126457260597442) (lf 126457260597442)) (node (lf 69826438291503) (lf 1130496976098770982) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 139275) (lf 1026919677798285323) (lf 139275) (lf 139275)) (node (lf 7449468967) (lf 7379562419573154644020) (lf 7449468967) (lf 7449468967)) (node (lf 7449862223) (lf 1080990361923141708) (lf 7449862223) (lf 7449862223)) (node (lf 16712130743) (lf 5682263782215928414216) (lf 16712130743) (lf 16712130743))) (node (node (lf 118209782161559) (lf 85772107743256) (lf 118209782161559) (lf 118209782161559)) (node (lf 9076653869361651925158) (lf 119858981978166) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 52232909905947) (lf 9150666044325327929434) (lf 52232909905947) (lf 52232909905947)) (node (lf 3211529) (lf 8781650055176219508748) (lf 3211529) (lf 3211529))) (node (node (lf 1269911) (lf 8264952078723155656732) (lf 1269911) (lf 1269911)) (node (lf 12953575607) (lf 139650460008506) (lf 12953575607) (lf 12953575607)) (node (lf 1035953273856082082) (lf 137998641659924) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3260721) (lf 101166478983210) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1409359877) (lf 3375481) (lf 1409359877) (lf 1409359877)) (node (lf 96768164659336) (lf 109962706092076) (lf 96768164659336) (lf 96768164659336)) (node (lf 44535120437257) (lf 125357748158536) (lf 44535120437257) (lf 44535120437257)) (node (lf 141303419363537) (lf 1130514568553513002) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 3288604689) (lf 1080966172666970123) (lf 3288604689) (lf 3288604689)) (node (lf 131954281685164) (lf 117659824472116) (lf 131954281685164) (lf 131954281685164)) (node (lf 1728595) (lf 131956025983066) (lf 1728595) (lf 1728595)) (node (lf 2056411) (lf 855785093397463048) (lf 2056411) (lf 2056411))) (node (node (lf 10330573015638421454868) (lf 9371765728147973521432) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 136902151184565) (lf 9371927874227233570870) (lf 136902151184565) (lf 136902151184565)) (node (lf 1826911) (lf 1144039658134257764) (lf 1826911) (lf 1826911)) (node (lf 3326223) (lf 828759098391920660) (lf 3326223) (lf 3326223))) (node (node (lf 10625756967207516176400) (lf 8264979100320919928860) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 1153027620231151800) (lf 8855464078357723643962) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 61029808365607) (lf 1130496975025029142) (lf 61029808365607) (lf 61029808365607)) (node (lf 3473723) (lf 1071965575314260038) (lf 3473723) (lf 3473723)))) (node (node (node (lf 11074183301) (lf 3539327) (lf 11074183301) (lf 11074183301)) (node (lf 12483657899) (lf 981879283881033772) (lf 12483657899) (lf 12483657899)) (node (lf 1663051) (lf 8486529204579442917448) (lf 1663051) (lf 1663051)) (node (lf 2056437) (lf 138002266783818) (lf 2056437) (lf 2056437))) (node (node (lf 7748434236364146507923) (lf 1026930672914726923) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550824099) (lf 837769591349788726) (lf 12550824099) (lf 12550824099)) (node (lf 52232641470487) (lf 136354877866086) (lf 52232641470487) (lf 52232641470487)) (node (lf 1720444884026638398) (lf 6272559594774731063308) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 50029725442067) (lf 117657945423896) (lf 50029725442067) (lf 50029725442067)) (node (lf 105015911276699) (lf 9372062982216054931510) (lf 105015911276699) (lf 105015911276699)) (node (lf 140202833862871) (lf 1130485978969063432) (lf 140202833862871) (lf 140202833862871)) (node (lf 3195163) (lf 101165136805910) (lf 3195163) (lf 3195163))) (node (node (lf 1351717) (lf 1026906483658948636) (lf 1351717) (lf 1351717)) (node (lf 15235342531) (lf 8265042170506912530496) (lf 15235342531) (lf 15235342531)) (node (lf 6913040457) (lf 138001058578458) (lf 6913040457) (lf 6913040457)) (node (lf 3162439) (lf 8781560015069509140550) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13490135177) (lf 10469212171) (lf 13490135177) (lf 13490135177)) (node (lf 130304007577741) (lf 9372026947921477763116) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535388921869) (lf 15301640268) (lf 44535388921869) (lf 44535388921869)) (node (lf 2007269) (lf 1130514570432561222) (lf 2007269) (lf 2007269))) (node (node (lf 810733705035423890) (lf 16107044871) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 1499191) (lf 8486367065097252634678) (lf 1499191) (lf 1499191)) (node (lf 66526426882121) (lf 9371954913417183887446) (lf 66526426882121) (lf 66526426882121)) (node (lf 3162371) (lf 6272586616372495335436) (lf 3162371) (lf 3162371))) (node (node (lf 18143888236565) (lf 1026904285038542872) (lf 18143888236565) (lf 18143888236565)) (node (lf 7084401006900703232156) (lf 9150485882748046737466) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 141302345490641) (lf 1130484879725854732) (lf 141302345490641) (lf 141302345490641)) (node (lf 3260711) (lf 855774095059959844) (lf 3260711) (lf 3260711))) (node (node (lf 15369347237) (lf 8412697168098940895260) (lf 15369347237) (lf 15369347237)) (node (lf 125357748953220) (lf 9371909865326282195008) (lf 125357748953220) (lf 125357748953220)) (node (lf 16175177901) (lf 138001997414432) (lf 16175177901) (lf 16175177901)) (lf 3178841)))) (node (node (node (node (lf 548883) (lf 3539307) (lf 548883) (lf 548883)) (node (lf 126456052375714) (lf 9150404810258172526636) (lf 126456052375714) (lf 126456052375714)) (node (lf 44535120453701) (lf 9372062987713613070400) (lf 44535120453701) (lf 44535120453701)) (node (lf 139654084813030) (lf 1130507971215212582) (lf 139654084813030) (lf 139654084813030))) (node (node (lf 385035) (lf 12214255627) (lf 385035) (lf 385035)) (node (lf 35737416605713) (lf 864790091615698996) (lf 35737416605713) (lf 35737416605713)) (node (lf 53331750395977) (lf 119861129461846) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577781975) (lf 666607517547266056) (lf 16577781975) (lf 16577781975))) (node (node (lf 963870386017198226) (lf 8412490000317058220056) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 9076653868811560468630) (lf 12214681654) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1126021967331868874) (lf 8855464099248444571744) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3326217) (lf 675621313871790100) (lf 3326217) (lf 3326217))) (node (node (lf 1826967) (lf 7379517370382741323804) (lf 1826967) (lf 1826967)) (node (lf 17114325179) (lf 8855401027962940342330) (lf 17114325179) (lf 17114325179)) (node (lf 1603336999258325028) (lf 1130500273425743892) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3391797) (lf 7453367404769078444074) (lf 3391797) (lf 3391797)))) (node (node (node (lf 2483134469) (lf 3473785) (lf 2483134469) (lf 2483134469)) (node (lf 1400875) (lf 117659287601196) (lf 1400875) (lf 1400875)) (node (lf 5973352521) (lf 136352864600136) (lf 5973352521) (lf 5973352521)) (node (lf 141303419117745) (lf 1130534359763107882) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1543675923) (lf 981890277923356679) (lf 1543675923) (lf 1543675923)) (node (lf 3557187619) (lf 126455917625396) (lf 3557187619) (lf 3557187619)) (node (lf 6107586627) (lf 126458870415456) (lf 6107586627) (lf 6107586627)) (node (lf 2056381) (lf 7305766411889671651336) (lf 2056381) (lf 2056381))) (node (node (lf 84122774184073) (lf 9371783742546483036184) (lf 84122774184073) (lf 84122774184073)) (node (lf 16711688377) (lf 8855464076158700388406) (lf 16711688377) (lf 16711688377)) (node (lf 69825498701903) (lf 1080990361923174502) (lf 69825498701903) (lf 69825498701903)) (node (lf 3277077) (lf 101165002588180) (lf 3277077) (lf 3277077))) (node (node (lf 2886000675) (lf 105563585773596) (lf 2886000675) (lf 2886000675)) (node (lf 1597507) (lf 8855473085556978401338) (lf 1597507) (lf 1597507)) (node (lf 127008828350631) (lf 1130511268676403222) (lf 127008828350631) (lf 127008828350631)) (node (lf 3350935) (lf 130854232637528) (lf 3350935) (lf 3350935)))) (node (node (node (lf 188423) (lf 864774695634010123) (lf 188423) (lf 188423)) (node (lf 26941055131685) (lf 1026915280154820652) (lf 26941055131685) (lf 26941055131685)) (node (lf 58829040083011) (lf 9371972920119112007752) (lf 58829040083011) (lf 58829040083011)) (node (lf 2056439) (lf 138003608961118) (lf 2056439) (lf 2056439))) (node (node (lf 29139004497941) (lf 7114162187) (lf 29139004497941) (lf 29139004497941)) (node (lf 169328347856932) (lf 8264979114614571089974) (lf 169328347856932) (lf 169328347856932)) (node (lf 103367511405016791359471638) (lf 17046683754) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 9445881521099197104318) (lf 7231790286609372577804) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 10404368996933625331722) (lf 126454038577176) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 9224218816401005428890) (lf 8043645209526441345082) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 14967070935) (lf 1130494775062216712) (lf 14967070935) (lf 14967070935)) (node (lf 3440925) (lf 7231862351899992031258) (lf 3440925) (lf 3440925))) (node (node (lf 55528894341157) (lf 1144000075715411996) (lf 55528894341157) (lf 55528894341157)) (node (lf 1613893) (lf 1008911876090331200) (lf 1613893) (lf 1613893)) (node (lf 8121098341) (lf 1130514567479771162) (lf 8121098341) (lf 8121098341)) (lf 3293511))) (node (node (node (lf 352267) (lf 1080949679992307723) (lf 352267) (lf 352267)) (node (lf 8707655931444491223180) (lf 7379517383576880857140) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535388872717) (lf 16643981388) (lf 44535388872717) (lf 44535388872717)) (node (lf 8121147495) (lf 1130517869235929162) (lf 8121147495) (lf 8121147495))) (node (node (lf 1237015) (lf 117654858416139) (lf 1237015) (lf 1237015)) (node (lf 65425170161687) (lf 9371810780636921724982) (lf 65425170161687) (lf 65425170161687)) (node (lf 53332287234073) (lf 9150666042126304673878) (lf 53332287234073) (lf 53332287234073)) (node (lf 3227907) (lf 8781343810401557757964) (lf 3227907) (lf 3227907))) (node (node (lf 1946378261) (lf 9150620972045170425880) (lf 1946378261) (lf 1946378261)) (node (lf 69823350956091) (lf 1008908577555447866) (lf 69823350956091) (lf 69823350956091)) (node (lf 140752589668560) (lf 1130493675819008012) (lf 140752589668560) (lf 140752589668560)) (node (lf 3195179) (lf 828759099599880230) (lf 3195179) (lf 3195179))) (node (node (lf 99517413499013) (lf 9371954881531346681884) (lf 99517413499013) (lf 99517413499013)) (node (lf 56630687899719) (lf 9371927879724791709760) (lf 56630687899719) (lf 56630687899719)) (node (lf 62129856929895) (lf 138003608223776) (lf 62129856929895) (lf 62129856929895)) (lf 3211615))))) (node (node (node (node (node (lf 90117) (lf 3375461) (lf 90117) (lf 90117)) (node (lf 1368103) (lf 1116978477548781596) (lf 1368103) (lf 1368103)) (node (lf 98531217821735768226848774) (lf 9150611986836148224064) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 62129856897103) (lf 138001058660388) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 81000833945388945089052676) (lf 11543085067) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3288719399) (lf 819754095341912116) (lf 3288719399) (lf 3288719399)) (node (lf 5436465223) (lf 1080987063388209228) (lf 5436465223) (lf 5436465223)) (node (lf 8523800631) (lf 1130534362313244752) (lf 8523800631) (lf 8523800631))) (node (node (lf 10256777044238889312274) (lf 123152416636939) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 11437512780695877238806) (lf 9150485880549023481910) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1794139) (lf 1026940568922259546) (lf 1794139) (lf 1794139)) (node (lf 3318163) (lf 7305676342096147333132) (lf 3318163) (lf 3318163))) (node (node (lf 103914386186389) (lf 9372062965723380514840) (lf 103914386186389) (lf 103914386186389)) (node (lf 69823216705591) (lf 117660227125306) (lf 69823216705591) (lf 69823216705591)) (node (lf 7181492323) (lf 1130507969470382092) (lf 7181492323) (lf 7181492323)) (node (lf 3391789) (lf 936849888703545382) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1597573) (lf 3457393) (lf 1597573) (lf 1597573)) (node (lf 11879637129) (lf 9371783753541599313964) (lf 11879637129) (lf 11879637129)) (node (lf 5436416071) (lf 109958276939848) (lf 5436416071) (lf 5436416071)) (node (lf 17047609574) (lf 1130525563401519142) (lf 17047609574) (lf 17047609574))) (node (node (lf 1140957193) (lf 102259682131975) (lf 1140957193) (lf 1140957193)) (node (lf 91882494649641645491191824) (lf 8265042163909842763828) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 101553901350691461298454544) (lf 131955757547606) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 206716307161176) (lf 693629111553441800) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 18143619768329) (lf 810731502924365848) (lf 18143619768329) (lf 18143619768329)) (node (lf 106115288719513) (lf 8486466144289054965814) (lf 106115288719513) (lf 106115288719513)) (node (lf 794715) (lf 9372063005305799114848) (lf 794715) (lf 794715)) (node (lf 3293453) (lf 6272631656766815633428) (lf 3293453) (lf 3293453))) (node (node (lf 53330676293661) (lf 819740901202378780) (lf 53330676293661) (lf 53330676293661)) (node (lf 1441187619047604256) (lf 981886980462428218) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1099004218327990436) (lf 1130514567077117972) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3359031) (lf 855780692129726512) (lf 3359031) (lf 3359031)))) (node (node (node (lf 9463472261) (lf 3416479) (lf 9463472261) (lf 9463472261)) (node (lf 90067113590792198824411146) (lf 11543593004) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 110514274869385) (lf 8412697192288196706376) (lf 110514274869385) (lf 110514274869385)) (node (lf 1153054011731607728) (lf 1130514568956166192) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 5570256915) (lf 1080969471201902603) (lf 5570256915) (lf 5570256915)) (node (lf 12282405043) (lf 8412697181293080428596) (lf 12282405043) (lf 12282405043)) (node (lf 14698569875) (lf 126459138850916) (lf 14698569875) (lf 14698569875)) (node (lf 1941693) (lf 891787498916200456) (lf 1941693) (lf 1941693))) (node (node (lf 84122707067016) (lf 7896107267041817853976) (lf 84122707067016) (lf 84122707067016)) (node (lf 1414164371814629418) (lf 9150620988537844842550) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 12913153249393756520526) (lf 9372063008604333998182) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3277079) (lf 101165136347158) (lf 3277079) (lf 3277079))) (node (node (lf 12013838499) (lf 9371810766343270563868) (lf 12013838499) (lf 12013838499)) (node (lf 6644392003) (lf 1144016568390074426) (lf 6644392003) (lf 6644392003)) (node (lf 1108016365720846502) (lf 1130525562327777302) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3522881) (lf 891817185730150462) (lf 3522881) (lf 3522881)))) (node (node (node (lf 9739988966106397196292) (lf 1080947480969019403) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1351106279510458380) (lf 8855473077860397006892) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14631395522) (lf 1117002666804592712) (lf 14631395522) (lf 14631395522)) (node (lf 2056403) (lf 1130517868430622782) (lf 2056403) (lf 2056403))) (node (node (lf 99516071190675) (lf 14630469643) (lf 99516071190675) (lf 99516071190675)) (node (lf 103916265447589) (lf 9371783759039157452854) (lf 103916265447589) (lf 103916265447589)) (node (lf 1108007568553951382) (lf 981902373625217110) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 17249018097) (lf 8191020978444014092300) (lf 17249018097) (lf 17249018097))) (node (node (lf 102814874558611) (lf 8265105198911463276568) (lf 102814874558611) (lf 102814874558611)) (node (lf 12685107357) (lf 9150449853951027707962) (lf 12685107357) (lf 12685107357)) (node (lf 6510338129) (lf 1130511267736879112) (lf 6510338129) (lf 6510338129)) (node (lf 3277089) (lf 101166210138144) (lf 3277089) (lf 3277089))) (node (node (lf 11611185315) (lf 126454307012636) (lf 11611185315) (lf 11611185315)) (node (lf 125907571876035) (lf 123158187999296) (lf 125907571876035) (lf 125907571876035)) (node (lf 61030076604459) (lf 137999715434528) (lf 61030076604459) (lf 61030076604459)) (lf 3244369)))) (node (node (node (node (lf 155655) (lf 3178857) (lf 155655) (lf 155655)) (node (lf 10847144907794593103878) (lf 7379508371979579588652) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 127008023060679) (lf 9150620994035402981440) (lf 127008023060679) (lf 127008023060679)) (node (lf 69826438324303) (lf 1130514568150859812) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10470137988) (lf 864790088797028363) (lf 10470137988) (lf 10470137988)) (node (lf 4228243499) (lf 102266661453876) (lf 4228243499) (lf 4228243499)) (node (lf 7449731147) (lf 125351439925324) (lf 7449731147) (lf 7449731147)) (node (lf 17114800375) (lf 5682227753418909384712) (lf 17114800375) (lf 17114800375))) (node (node (lf 118207768879251) (lf 131948912394247) (lf 118207768879251) (lf 118207768879251)) (node (lf 105015777091735) (lf 1116992771199696950) (lf 105015777091735) (lf 105015777091735)) (node (lf 6107586635) (lf 8855473103149164445786) (lf 6107586635) (lf 6107586635)) (node (lf 3547567) (lf 1071957875780075532) (lf 3547567) (lf 3547567))) (node (node (lf 103364630364300) (lf 7379508363183486566428) (lf 103364630364300) (lf 103364630364300)) (node (lf 11732696719620923899950) (lf 126456320278586) (lf 11732696719620923899950) (lf 11732696719620923899950)) (node (lf 15369789603) (lf 1130534357749841932) (lf 15369789603) (lf 15369789603)) (node (lf 3178801) (lf 855775194571587622) (lf 3178801) (lf 3178801)))) (node (node (node (lf 106663500726404) (lf 3424627) (lf 106663500726404) (lf 106663500726404)) (node (lf 12416491657) (lf 864785693569187884) (lf 12416491657) (lf 12416491657)) (node (lf 4899528713) (lf 117661166649416) (lf 4899528713) (lf 4899528713)) (node (lf 7583965233) (lf 1130507971483648042) (lf 7583965233) (lf 7583965233))) (node (node (lf 2214731785) (lf 981886979388424199) (lf 2214731785) (lf 2214731785)) (node (lf 16174686381) (lf 12080218164) (lf 16174686381) (lf 16174686381)) (node (lf 16107839688) (lf 125358956118106) (lf 16107839688) (lf 16107839688)) (node (lf 136905708437688) (lf 828753600028393480) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 48930482233365) (lf 7084369463003828371480) (lf 48930482233365) (lf 48930482233365)) (node (lf 136901614297241) (lf 8412697182392592056374) (lf 136901614297241) (lf 136901614297241)) (node (lf 794653) (lf 9371981942711529554020) (lf 794653) (lf 794653)) (node (lf 3244303) (lf 747678907909849108) (lf 3244303) (lf 3244303))) (node (node (lf 10625756950164750401552) (lf 837755297698627612) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 106115691389105) (lf 9371954898024021098554) (lf 106115691389105) (lf 106115691389105)) (node (lf 7449927751) (lf 137998775877654) (lf 7449927751) (lf 7449927751)) (node (lf 3359035) (lf 1071961177267748926) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10000375941) (lf 3441023) (lf 10000375941) (lf 10000375941)) (node (lf 102815948431523) (lf 8043744281021662281772) (lf 102815948431523) (lf 102815948431523)) (node (lf 936859236700815496) (lf 1008916274808094792) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 811059) (lf 134702926594110) (lf 811059) (lf 811059))) (node (node (lf 14161191059) (lf 13422362635) (lf 14161191059) (lf 14161191059)) (node (lf 12550856883) (lf 1144013269855191092) (lf 12550856883) (lf 12550856883)) (node (lf 52232775721031) (lf 139653278580836) (lf 52232775721031) (lf 52232775721031)) (node (lf 1720444884563640414) (lf 666609712812425228) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 101165338624136) (lf 10201169944) (lf 101165338624136) (lf 101165338624136)) (node (lf 105016045559963) (lf 1144014369366818870) (lf 105016045559963) (lf 105016045559963)) (node (lf 123710025195735) (lf 9372063014101892137072) (lf 123710025195735) (lf 123710025195735)) (node (lf 3424537) (lf 828753600967917590) (lf 3424537) (lf 3424537))) (node (node (lf 12013887651) (lf 8265042150715703230492) (lf 12013887651) (lf 12013887651)) (node (lf 15235326147) (lf 109964048269376) (lf 15235326147) (lf 15235326147)) (node (lf 9076870067985174806694) (lf 1130494776270176282) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3227973) (lf 7674737355146901635140) (lf 3227973) (lf 3227973)))) (node (node (node (lf 9740205143287027277830) (lf 837755296490422283) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 95119232770189) (lf 1116987273641803820) (lf 95119232770189) (lf 95119232770189)) (node (lf 14631395522) (lf 14362001484) (lf 14631395522) (lf 14631395522)) (node (lf 1728691) (lf 1130514570298343492) (lf 1728691) (lf 1728691))) (node (node (lf 99516071190661) (lf 15301640203) (lf 99516071190661) (lf 99516071190661)) (node (lf 9002839869819446395028) (lf 8043645207327418089526) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332287348809) (lf 8412724221582542372950) (lf 53332287348809) (lf 53332287348809)) (node (lf 17248952513) (lf 7305586270103599759372) (lf 17248952513) (lf 17248952513))) (node (node (lf 120409073868947) (lf 981868288764755992) (lf 120409073868947) (lf 120409073868947)) (node (lf 12685058221) (lf 8265042167208377647162) (lf 12685058221) (lf 12685058221)) (node (lf 53332689952801) (lf 137997836812296) (lf 53332689952801) (lf 53332689952801)) (node (lf 3162407) (lf 101166076330020) (lf 3162407) (lf 3162407))) (node (node (lf 125906229436579) (lf 139648446742556) (lf 125906229436579) (lf 125906229436579)) (node (lf 1026930679425286276) (lf 131954281152576) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1630361895557480490) (lf 16845832224) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3408215)))) (node (node (node (node (lf 286731) (lf 3391851) (lf 286731) (lf 286731)) (node (lf 12282290339) (lf 8043600165833586163756) (lf 12282290339) (lf 12282290339)) (node (lf 126458200129735) (lf 1144019866924957760) (lf 126458200129735) (lf 126458200129735)) (node (lf 110620845065368920025317422) (lf 1130500274633703462) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 139271) (lf 1080962874132037643) (lf 139271) (lf 139271)) (node (lf 7449600047) (lf 105565196386356) (lf 7449600047) (lf 7449600047)) (node (lf 1712209) (lf 1117019159478976588) (lf 1712209) (lf 1712209)) (node (lf 17114783975) (lf 666607513789169672) (lf 17114783975) (lf 17114783975))) (node (node (lf 12282159251) (lf 9150287705672744402968) (lf 12282159251) (lf 12282159251)) (node (lf 9076653869361651925142) (lf 123157516910646) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52232909840411) (lf 9372026973210245202010) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227913) (lf 675621310113693716) (lf 3227913) (lf 3227913))) (node (node (lf 1564827) (lf 8486313007608072929308) (lf 1564827) (lf 1564827)) (node (lf 140200686117047) (lf 8043744288718243676218) (lf 140200686117047) (lf 140200686117047)) (node (lf 1876069) (lf 1130493676355878932) (lf 1876069) (lf 1876069)) (node (lf 3309873) (lf 1071957877793341482) (lf 3309873) (lf 3309873)))) (node (node (node (lf 2483101701) (lf 3408249) (lf 2483101701) (lf 2483101701)) (node (lf 101166211170440) (lf 8043681230626878980140) (lf 101166211170440) (lf 101166211170440)) (node (lf 5973286981) (lf 126457259802696) (lf 5973286981) (lf 5973286981)) (node (lf 141303419363505) (lf 1130517867088445482) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 5436088337) (lf 105558217064459) (lf 5436088337) (lf 5436088337)) (node (lf 1466419) (lf 119858847760436) (lf 1466419) (lf 1466419)) (node (lf 6107619411) (lf 136354072559706) (lf 6107619411) (lf 6107619411)) (node (lf 2056379) (lf 101164197281800) (lf 2056379) (lf 2056379))) (node (node (lf 10330573011789929414664) (lf 102264782405656) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12416622745) (lf 8412724203990356328502) (lf 12416622745) (lf 12416622745)) (node (lf 53332690034775) (lf 9150666049822886068324) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178773) (lf 7010555462912068419604) (lf 3178773) (lf 3178773))) (node (node (lf 1335331) (lf 837755299711893532) (lf 1335331) (lf 1335331)) (node (lf 1153027620231151792) (lf 9150611983537613340730) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 56631493189671) (lf 1130500273559961622) (lf 56631493189671) (lf 56631493189671)) (node (lf 3522875) (lf 111063023157322) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13221666949) (lf 774702701744422923) (lf 13221666949) (lf 13221666949)) (node (lf 102266125508770) (lf 9150566939844758159404) (lf 102266125508770) (lf 102266125508770)) (node (lf 50033081294923) (lf 1026930673317609544) (lf 50033081294923) (lf 50033081294923)) (node (lf 2007267) (lf 138002669437008) (lf 2007267) (lf 2007267))) (node (node (lf 1220629) (lf 622603) (lf 1220629) (lf 1220629)) (node (lf 12550824083) (lf 102266795671606) (lf 12550824083) (lf 12550824083)) (node (lf 52232641372183) (lf 139653412798566) (lf 52232641372183) (lf 52232641372183)) (node (lf 9445881521099734106334) (lf 6493920523659648335884) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 50031738724379) (lf 119856968712216) (lf 50031738724379) (lf 50031738724379)) (node (lf 9224227824150620029098) (lf 7379562422871689527354) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15101321431) (lf 1130488177992351752) (lf 15101321431) (lf 15101321431)) (node (lf 3244315) (lf 855766398478565398) (lf 3244315) (lf 3244315))) (node (node (lf 29140078338083) (lf 1035913683047907356) (lf 29140078338083) (lf 29140078338083)) (node (lf 14161633475) (lf 8412616123096857378880) (lf 14161633475) (lf 14161633475)) (node (lf 8121098343) (lf 1130507970409906202) (lf 8121098343) (lf 8121098343)) (node (lf 3211591) (lf 936857580050448454) (lf 3211591) (lf 3211591)))) (node (node (node (lf 109961364447364) (lf 1008892084880637963) (lf 109961364447364) (lf 109961364447364)) (node (lf 130303739076749) (lf 9372062976718496792620) (lf 130303739076749) (lf 130303739076749)) (node (lf 5167996997) (lf 15435874380) (lf 5167996997) (lf 5167996997)) (node (lf 2007221) (lf 1130517868967493702) (lf 2007221) (lf 2007221))) (node (node (lf 810731505810817156) (lf 16107044875) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 34638307680279) (lf 864791191127326774) (lf 34638307680279) (lf 34638307680279)) (node (lf 48934106505241) (lf 9150621006130030886998) (lf 48934106505241) (lf 48934106505241)) (node (lf 3187075) (lf 7231817308207136849932) (lf 3187075) (lf 3187075))) (node (node (lf 18143888236557) (lf 8855464059666025971736) (lf 18143888236557) (lf 18143888236557)) (node (lf 1564735) (lf 9371846811632964010042) (lf 1564735) (lf 1564735)) (node (lf 140752589668560) (lf 1130485979237498892) (lf 140752589668560) (lf 140752589668560)) (node (lf 3309863) (lf 8191210142822503530532) (lf 3309863) (lf 3309863))) (node (node (lf 12148056197) (lf 9371927859933582409756) (lf 12148056197) (lf 12148056197)) (node (lf 1630279) (lf 8265123235300205346880) (lf 1630279) (lf 1630279)) (node (lf 15906676909) (lf 138002265882656) (lf 15906676909) (lf 15906676909)) (lf 3277145)))) (node (node (node (node (lf 548899) (lf 3162479) (lf 548899) (lf 548899)) (node (lf 11879637157) (lf 9371765739143089799212) (lf 11879637157) (lf 11879637157)) (node (lf 48933166964805) (lf 13422395464) (lf 48933166964805) (lf 48933166964805)) (node (lf 139654084813030) (lf 1130512369261789222) (lf 139654084813030) (lf 139654084813030))) (node (node (lf 385031) (lf 1026920777309929483) (lf 385031) (lf 385031)) (node (lf 62126769446957) (lf 9371810779537410097204) (lf 62126769446957) (lf 62126769446957)) (node (lf 62127843418185) (lf 123159664394326) (lf 62127843418185) (lf 62127843418185)) (node (lf 16577781943) (lf 675614713043927048) (lf 16577781943) (lf 16577781943))) (node (node (lf 1253401) (lf 774702705905336344) (lf 1253401) (lf 1253401)) (node (lf 106115288719541) (lf 131953610063926) (lf 106115288719541) (lf 106115288719541)) (node (lf 1126021967331868826) (lf 9371972933313251541088) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3178765) (lf 7305604288900155785236) (lf 3178765) (lf 3178765))) (node (node (lf 1827007) (lf 819740899189112860) (lf 1827007) (lf 1827007)) (node (lf 17114325175) (lf 9371909862027747311674) (lf 17114325175) (lf 17114325175)) (node (lf 125909316706469) (lf 134702523645972) (lf 125909316706469) (lf 125909316706469)) (node (lf 3424565) (lf 882798991359115306) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4630618117) (lf 3506553) (lf 4630618117) (lf 4630618117)) (node (lf 32438747504683) (lf 119858310889516) (lf 32438747504683) (lf 32438747504683)) (node (lf 48933703852041) (lf 139651399532616) (lf 48933703852041) (lf 48933703852041)) (node (lf 1153054011731837136) (lf 138001058758704) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1812111379) (lf 1008911876090232843) (lf 1812111379) (lf 1812111379)) (node (lf 3557187603) (lf 12080463924) (lf 3557187603) (lf 3557187603)) (node (lf 14698602707) (lf 15033253984) (lf 14698602707) (lf 14698602707)) (node (lf 2105589) (lf 855758701897170952) (lf 2105589) (lf 2105589))) (node (node (lf 101715094462613) (lf 105563317338136) (lf 101715094462613) (lf 101715094462613)) (node (lf 16711622809) (lf 9150611981338590085174) (lf 16711622809) (lf 16711622809)) (node (lf 52232909938767) (lf 1117019159479009382) (lf 52232909938767) (lf 52232909938767)) (node (lf 3326229) (lf 999900282278887444) (lf 3326229) (lf 3326229))) (node (node (lf 3422871587) (lf 7896071240443822080028) (lf 3422871587) (lf 3422871587)) (node (lf 4765294659) (lf 9150620990736868098106) (lf 4765294659) (lf 4765294659)) (node (lf 135805726941383) (lf 1130512368188047382) (lf 135805726941383) (lf 135805726941383)) (node (lf 3375425) (lf 7305793463174249873470) (lf 3375425) (lf 3375425)))) (node (node (node (lf 319495) (lf 83567984181259) (lf 319495) (lf 319495)) (node (lf 26941055131661) (lf 8855464070661142249516) (lf 26941055131661) (lf 26941055131661)) (node (lf 58829979623499) (lf 1035937872572366920) (lf 58829979623499) (lf 58829979623499)) (node (lf 2023651) (lf 138004682702958) (lf 2023651) (lf 2023651))) (node (node (lf 29138736029701) (lf 131948912148491) (lf 29138736029701) (lf 29138736029701)) (node (lf 169328347856916) (lf 8412553067204515938358) (lf 169328347856916) (lf 169328347856916)) (node (lf 103367511432038939215052822) (lf 136355548954736) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 17249067257) (lf 7305577262904345001996) (lf 17249067257) (lf 17249067257))) (node (node (lf 10404369013426366930954) (lf 10201415704) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 9224227823600260169882) (lf 8412580091001303466042) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 17114587351) (lf 1130496974085505032) (lf 17114587351) (lf 17114587351)) (node (lf 3522845) (lf 828753601236353050) (lf 3522845) (lf 3522845))) (node (node (lf 55528894275589) (lf 117658213859356) (lf 55528894275589) (lf 55528894275589)) (node (lf 55530505183301) (lf 1116998268757835840) (lf 55530505183301) (lf 55530505183301)) (node (lf 7584129097) (lf 1130517866014703642) (lf 7584129097) (lf 7584129097)) (lf 3342663))) (node (node (node (lf 614411) (lf 1144000075715018763) (lf 614411) (lf 614411)) (node (lf 8707709976289488486540) (lf 100067638165556) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5436448781) (lf 17046683724) (lf 5436448781) (lf 5436448781)) (node (lf 8121147479) (lf 138002265997386) (lf 8121147479) (lf 8121147479))) (node (node (lf 47832447000599) (lf 1080981565829988363) (lf 47832447000599) (lf 47832447000599)) (node (lf 65424633159703) (lf 900819986133090358) (lf 65424633159703) (lf 65424633159703)) (node (lf 66526963769369) (lf 9372026971011221946454) (lf 66526963769369) (lf 66526963769369)) (node (lf 3252619) (lf 891789696731185164) (lf 3252619) (lf 3252619))) (node (node (lf 18143888187405) (lf 1080947480969691160) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738356211759) (lf 1035930175722324026) (lf 35738356211759) (lf 35738356211759)) (node (lf 17181712592) (lf 1130494775330652172) (lf 17181712592) (lf 17181712592)) (node (lf 3244331) (lf 855785095410728998) (lf 3244331) (lf 3244331))) (node (node (lf 125906229502117) (lf 8486529180390187106332) (lf 125906229502117) (lf 125906229502117)) (node (lf 56630687883331) (lf 9371954901322555981888) (lf 56630687883331) (lf 56630687883331)) (node (lf 69826572574827) (lf 138004682096672) (lf 69826572574827) (lf 69826572574827)) (lf 3277151))))) (node (node (node (node (node (lf 155653) (lf 3391845) (lf 155653) (lf 155653)) (node (lf 56628540137507) (lf 1144000075715657756) (lf 56628540137507) (lf 56628540137507)) (node (lf 98531217821735768159698950) (lf 9371972915721065496640) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 69826572574799) (lf 1130507971080994852) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 81000834017446539126980612) (lf 1008900880973791243) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4228259887) (lf 9371765743541136310324) (lf 4228259887) (lf 4228259887)) (node (lf 6376005711) (lf 1117015860944044108) (lf 6376005711) (lf 6376005711)) (node (lf 7986798679) (lf 138004682096728) (lf 7986798679) (lf 7986798679))) (node (node (lf 10256777044238889312262) (lf 125351439925259) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 11437512784544503480342) (lf 9371846809433940754486) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 6376087635) (lf 8855464095949909688410) (lf 6376087635) (lf 6376087635)) (node (lf 3449251) (lf 7453250294686092181516) (lf 3449251) (lf 3449251))) (node (node (lf 103914386137229) (lf 94568469331996) (lf 103914386137229) (lf 103914386137229)) (node (lf 69823216705583) (lf 119859250413626) (lf 69823216705583) (lf 69823216705583)) (node (lf 7181459523) (lf 1130512367516958732) (lf 7181459523) (lf 7181459523)) (node (lf 3440941) (lf 101166210547750) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1335443) (lf 3482023) (lf 1335443) (lf 1335443)) (node (lf 12416508041) (lf 105564659515436) (lf 12416508041) (lf 12416508041)) (node (lf 44535120453641) (lf 1080973869248512072) (lf 44535120453641) (lf 44535120453641)) (node (lf 1974385) (lf 1130534359494672422) (lf 1974385) (lf 1974385))) (node (node (lf 2214731789) (lf 102259682131979) (lf 2214731789) (lf 2214731789)) (node (lf 11216124835161333678096) (lf 8412616116499787612212) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 132506252353737) (lf 136353804124246) (lf 132506252353737) (lf 132506252353737)) (node (lf 140754200477940) (lf 101164196823048) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 48930482233367) (lf 9150395792063801491480) (lf 48930482233367) (lf 48930482233367)) (node (lf 136902151184567) (lf 9150548930943806783542) (lf 136902151184567) (lf 136902151184567)) (node (lf 745549) (lf 1035953265735155812) (lf 745549) (lf 745549)) (node (lf 3326221) (lf 6493992585651732906004) (lf 3326221) (lf 3326221))) (node (node (lf 35736342700049) (lf 9150404801462079504412) (lf 35736342700049) (lf 35736342700049)) (node (lf 175926223028272) (lf 9371927876426256826426) (lf 175926223028272) (lf 175926223028272)) (node (lf 9003074083391570215076) (lf 1130525562193559572) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3408183) (lf 8781505959779352690736) (lf 3408183) (lf 3408183)))) (node (node (node (lf 10000343173) (lf 3359103) (lf 10000343173) (lf 10000343173)) (node (lf 90068884478223274941366282) (lf 131952938975276) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912455614601) (lf 8855419050058031251528) (lf 114912455614601) (lf 114912455614601)) (node (lf 1153054011597390000) (lf 1130517867491098672) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 10134659219) (lf 1144019866924613643) (lf 10134659219) (lf 10134659219)) (node (lf 12550840499) (lf 8486511179185817124916) (lf 12550840499) (lf 12550840499)) (node (lf 1761367) (lf 15301689444) (lf 1761367) (lf 1761367)) (node (lf 1153058959936815292) (lf 936823495189987336) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 101165338640532) (lf 8265042148516679974936) (lf 101165338640532) (lf 101165338640532)) (node (lf 1414164371814629402) (lf 9371981917422762115126) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 12913288357932669026382) (lf 1117024657037197418) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 3293463) (lf 855766396733489174) (lf 3293463) (lf 3293463))) (node (node (lf 15235063971) (lf 900805692481929244) (lf 15235063971) (lf 15235063971)) (node (lf 13356277955) (lf 9150666026733141884986) (lf 13356277955) (lf 13356277955)) (node (lf 1071983720075411622) (lf 1130534358420930582) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3547567) (lf 936853182003937342) (lf 3547567) (lf 3547567)))) (node (node (node (lf 79791760533807327459983364) (lf 1143997876691730443) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1351104630041640972) (lf 9150620983040286703660) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1663170) (lf 9150666034429723279432) (lf 1663170) (lf 1663170)) (node (lf 2056371) (lf 138001460691006) (lf 2056371) (lf 2056371))) (node (node (lf 99516339626131) (lf 15033171975) (lf 99516339626131) (lf 99516339626131)) (node (lf 101716973625493) (lf 7379562420672666271798) (lf 101716973625493) (lf 101716973625493)) (node (lf 1108003719927611542) (lf 8855419057754612645974) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 17249018081) (lf 8781316788803793485836) (lf 17249018081) (lf 17249018081))) (node (node (lf 120407060603027) (lf 8412679151501408124952) (lf 120407060603027) (lf 120407060603027)) (node (lf 12953559221) (lf 9371810782835944980538) (lf 12953559221) (lf 12953559221)) (node (lf 6510338081) (lf 1130512367248523272) (lf 6510338081) (lf 6510338081)) (node (lf 3326241) (lf 909820588183601184) (lf 3326241) (lf 3326241))) (node (node (lf 12148056227) (lf 10469851164) (lf 12148056227) (lf 12148056227)) (node (lf 125907571875973) (lf 125357211287616) (lf 125907571875973) (lf 125907571875973)) (node (lf 1630363545429098570) (lf 137999849668640) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3260753)))) (node (node (node (node (lf 286727) (lf 3211625) (lf 286727) (lf 286727)) (node (lf 10847144912192639614982) (lf 98967589650476) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 127008023044291) (lf 9371981922920320254016) (lf 127008023044291) (lf 127008023044291)) (node (lf 69826438324271) (lf 1130525563267301412) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 11543879812) (lf 12080021515) (lf 11543879812) (lf 11543879812)) (node (lf 7449468971) (lf 837768493851426868) (lf 7449468971) (lf 7449468971)) (node (lf 6375989319) (lf 1080989262411497548) (lf 6375989319) (lf 6375989319)) (node (lf 16712130791) (lf 630578716770140168) (lf 16712130791) (lf 16712130791))) (node (node (lf 12282175639) (lf 131948912394251) (lf 12282175639) (lf 12282175639)) (node (lf 105015642742935) (lf 1144014369366573110) (lf 105015642742935) (lf 105015642742935)) (node (lf 6107521051) (lf 9371981937213971415130) (lf 6107521051) (lf 6107521051)) (node (lf 3383707) (lf 891789697939456012) (lf 3383707) (lf 3383707))) (node (node (lf 846763051944411276) (lf 810733699934355484) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 106115691405495) (lf 131953878499386) (lf 106115691405495) (lf 106115691405495)) (node (lf 15504007363) (lf 1130485979774369812) (lf 15504007363) (lf 15504007363)) (node (lf 3211569) (lf 7453376409769309945894) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1089541) (lf 3539315) (lf 1089541) (lf 1089541)) (node (lf 12416589961) (lf 9150449846254446313516) (lf 12416589961) (lf 12416589961)) (node (lf 48933703852101) (lf 119860189937736) (lf 48933703852101) (lf 48933703852101)) (node (lf 1657386792661942320) (lf 1130511270018580522) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 3288473609) (lf 102261695397895) (lf 3288473609) (lf 3288473609)) (node (lf 132504104607917) (lf 1008905279020564532) (lf 132504104607917) (lf 132504104607917)) (node (lf 16107962577) (lf 126458467762266) (lf 16107962577) (lf 16107962577)) (node (lf 140754200461496) (lf 7453250292487068925960) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 48929945329673) (lf 100065759117336) (lf 48929945329673) (lf 48929945329673)) (node (lf 12953526453) (lf 8486484158687564480566) (lf 12953526453) (lf 12953526453)) (node (lf 630813) (lf 1080989262411546724) (lf 630813) (lf 630813)) (node (lf 3260687) (lf 6494019607249497178132) (lf 3260687) (lf 3260687))) (node (node (lf 10625756967207516209176) (lf 102265050841116) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 869299194305118384) (lf 8486529196882861523002) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7449927719) (lf 1130493676490096662) (lf 7449927719) (lf 7449927719)) (node (lf 3391803) (lf 1071964475802632260) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11074117765) (lf 3473791) (lf 11074117765) (lf 11074117765)) (node (lf 102266125508770) (lf 8412679162496524402732) (lf 102266125508770) (lf 102266125508770)) (node (lf 110514207752328) (lf 8855446071655795523656) (lf 110514207752328) (lf 110514207752328)) (node (lf 679987) (lf 138001461477438) (lf 679987) (lf 679987))) (node (node (lf 10403111059) (lf 981894675969933323) (lf 10403111059) (lf 10403111059)) (node (lf 12282388643) (lf 7084387493895012302902) (lf 12282388643) (lf 12282388643)) (node (lf 52232775720983) (lf 15435907174) (lf 52232775720983) (lf 52232775720983)) (node (lf 1720444884563640382) (lf 6051198665889813790732) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1269787) (lf 1116976278525280280) (lf 1269787) (lf 1269787)) (node (lf 103916399648923) (lf 9150666024534118629430) (lf 103916399648923) (lf 103916399648923)) (node (lf 140202833862875) (lf 1130480481410842632) (lf 140202833862875) (lf 140202833862875)) (node (lf 3490073) (lf 7010555464011580047382) (lf 3490073) (lf 3490073))) (node (node (lf 15235113123) (lf 8412616103305648078876) (lf 15235113123) (lf 15235113123)) (node (lf 13624729795) (lf 7896107289032050409536) (lf 13624729795) (lf 13624729795)) (node (lf 7584145509) (lf 1130496975293464602) (lf 7584145509) (lf 7584145509)) (node (lf 3260741) (lf 891820484265033796) (lf 3260741) (lf 3260741)))) (node (node (node (lf 10268778629) (lf 864776894657298443) (lf 10268778629) (lf 10268778629)) (node (lf 130303739125901) (lf 1144008871808679980) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535388921925) (lf 14630469708) (lf 44535388921925) (lf 44535388921925)) (node (lf 9224480056518695862450) (lf 1130525565414785092) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 99516339626117) (lf 15435874315) (lf 99516339626117) (lf 99516339626117)) (node (lf 9002857884217955877012) (lf 8265006136212335362102) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 66526963769431) (lf 8855446079352376918102) (lf 66526963769431) (lf 66526963769431)) (node (lf 17248821441) (lf 8781325796003048243212) (lf 17248821441) (lf 17248821441))) (node (node (lf 981886983818403986) (lf 9371927857734559154200) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12685058205) (lf 8412616119798322495546) (lf 12685058205) (lf 12685058205)) (node (lf 6510288929) (lf 1130525561388253192) (lf 6510288929) (lf 6510288929)) (node (lf 3211559) (lf 1071957877390688292) (lf 3211559) (lf 3211559))) (node (node (lf 12148121765) (lf 8265105201110486532124) (lf 12148121765) (lf 12148121765)) (node (lf 1026930679425286276) (lf 136352327729216) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13355938164155175485482) (lf 138001460477984) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3424599)))) (node (node (node (node (lf 548875) (lf 3441003) (lf 548875) (lf 548875)) (node (lf 15503515811) (lf 8412535047308448284716) (lf 15503515811) (lf 15503515811)) (node (lf 126458200121538) (lf 9150666030031676768320) (lf 126458200121538) (lf 126458200121538)) (node (lf 110621361578709332299202606) (lf 134702523793446) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 385041) (lf 864791188308672523) (lf 385041) (lf 385041)) (node (lf 1450033) (lf 8412580087702768582708) (lf 1450033) (lf 1450033)) (node (lf 53331750412361) (lf 136347495776332) (lf 53331750412361) (lf 53331750412361)) (node (lf 17114783959) (lf 828743704423596040) (lf 17114783959) (lf 17114783959))) (node (node (lf 118209782145171) (lf 9371648634557661675544) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076626847213796245654) (lf 125356540198966) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610245001371) (lf 9372063002007264231514) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260681) (lf 828744804740546580) (lf 3260681) (lf 3260681))) (node (node (lf 1826971) (lf 6863008536317934354460) (lf 1826971) (lf 1826971)) (node (lf 17114341567) (lf 8265105217603160948794) (lf 17114341567) (lf 17114341567)) (node (lf 6778806309) (lf 1130494775867523092) (lf 6778806309) (lf 6778806309)) (node (lf 3326257) (lf 855777393594843178) (lf 3326257) (lf 3326257)))) (node (node (node (lf 4630585349) (lf 3424633) (lf 4630585349) (lf 4630585349)) (node (lf 101166882275464) (lf 11543347244) (lf 101166882275464) (lf 101166882275464)) (node (lf 48933166948361) (lf 13422641224) (lf 48933166948361) (lf 48933166948361)) (node (lf 132507191877809) (lf 138000118513706) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 5436219409) (lf 12885426187) (lf 5436219409) (lf 5436219409)) (node (lf 3691421747) (lf 123157382692916) (lf 3691421747) (lf 3691421747)) (node (lf 5839151171) (lf 139652607492186) (lf 5839151171) (lf 5839151171)) (node (lf 2105595) (lf 1071957875511640072) (lf 2105595) (lf 2105595))) (node (node (lf 10330573015638421454856) (lf 837753100688637976) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 16711622837) (lf 8486529194683838267446) (lf 16711622837) (lf 16711622837)) (node (lf 69825498701915) (lf 9372026978707803340900) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195157) (lf 792714904183635988) (lf 3195157) (lf 3195157))) (node (node (lf 2617548835) (lf 7379562406379015110684) (lf 2617548835) (lf 2617548835)) (node (lf 1153027620231119024) (lf 9371972912422530613306) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 61029808136231) (lf 138001058545686) (lf 61029808136231) (lf 61029808136231)) (node (lf 3244351) (lf 114361558040656) (lf 3244351) (lf 3244351)))) (node (node (node (lf 13221798021) (lf 819738698689216523) (lf 13221798021) (lf 13221798021)) (node (lf 12483649698) (lf 8412724198492798189612) (lf 12483649698) (lf 12483649698)) (node (lf 58829174317131) (lf 8855464086054305038408) (lf 58829174317131) (lf 58829174317131)) (node (lf 2007251) (lf 16443179096) (lf 2007251) (lf 2007251))) (node (node (lf 29138736029715) (lf 119852807847947) (lf 29138736029715) (lf 29138736029715)) (node (lf 6863008549520194945170) (lf 7896044233139708969014) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 103367511432038939215151174) (lf 16107044970) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9445881521099734106302) (lf 828743704692031500) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 50031738707987) (lf 123155503644696) (lf 50031738707987) (lf 50031738707987)) (node (lf 9224227824150620029082) (lf 864793388137316410) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 17114603743) (lf 137997836353544) (lf 17114603743) (lf 17114603743)) (node (lf 3277083) (lf 936831191771381782) (lf 3277083) (lf 3277083))) (node (node (lf 55528894275619) (lf 1080949679992700956) (lf 55528894275619) (lf 55528894275619)) (node (lf 15235375299) (lf 9371846814931498893376) (lf 15235375299) (lf 15235375299)) (node (lf 7584145481) (lf 1130511268944838682) (lf 7584145481) (lf 7584145481)) (lf 3227975))) (node (node (node (lf 106507) (lf 1026906483658555403) (lf 106507) (lf 106507)) (node (lf 6936768500368374268044) (lf 6863008549512073887796) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 42336231399437) (lf 868428) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023543) (lf 1130525565549002822) (lf 2023543) (lf 2023543))) (node (node (lf 810733704834072708) (lf 16643981323) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 30239992635415) (lf 8855301946572114755638) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526426882073) (lf 9371981935014948159574) (lf 66526426882073) (lf 66526426882073)) (node (lf 3195139) (lf 7305604284502109274124) (lf 3195139) (lf 3195139))) (node (node (lf 2214830107) (lf 9150611964845915668504) (lf 2214830107) (lf 2214830107)) (node (lf 35738356244535) (lf 12482871354) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101313232) (lf 1130488178260787212) (lf 15101313232) (lf 15101313232)) (node (lf 3326247) (lf 8781505953182282924068) (lf 3326247) (lf 3326247))) (node (node (lf 15369412773) (lf 8855446047466539712540) (lf 15369412773) (lf 15369412773)) (node (lf 47834058006599) (lf 981890278997311552) (lf 47834058006599) (lf 47834058006599)) (node (lf 131957302001836) (lf 138002668584992) (lf 131957302001836) (lf 131957302001836)) (lf 3342681)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3285391) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416508069) (lf 7084387488397454164012) (lf 12416508069) (lf 12416508069)) (node (lf 4899528773) (lf 981894675969966152) (lf 4899528773) (lf 4899528773)) (node (lf 16108085478) (lf 1130514568285077542) (lf 16108085478) (lf 16108085478))) (node (node (lf 647175) (lf 1080963973643681803) (lf 647175) (lf 647175)) (node (lf 62126769446929) (lf 900818886621462580) (lf 62126769446929) (lf 62126769446929)) (node (lf 62128917192781) (lf 125358687682646) (lf 62128917192781) (lf 62128917192781)) (node (lf 16577650871) (lf 828744803935240200) (lf 16577650871) (lf 16577650871))) (node (node (lf 18143619768341) (lf 9150359763266782461976) (lf 18143619768341) (lf 18143619768341)) (node (lf 12416639157) (lf 136351656640566) (lf 12416639157) (lf 12416639157)) (node (lf 1126021967331803290) (lf 8855473106447699329120) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3195149) (lf 101165002129428) (lf 3195149) (lf 3195149))) (node (node (lf 122058542629014) (lf 100066027552796) (lf 122058542629014) (lf 122058542629014)) (node (lf 1144019871287689398) (lf 8265123232001670463546) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 130307497435301) (lf 138001058529300) (lf 130307497435301) (lf 130307497435301)) (node (lf 3473717) (lf 909820589123387434) (lf 3473717) (lf 3473717)))) (node (node (node (lf 2483200005) (lf 3539321) (lf 2483200005) (lf 2483200005)) (node (lf 58827026571307) (lf 123156845821996) (lf 58827026571307) (lf 58827026571307)) (node (lf 5436416009) (lf 8265105225299742343240) (lf 5436416009) (lf 5436416009)) (node (lf 1153054011731837104) (lf 1130507971886301232) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 5570207763) (lf 105560230330375) (lf 5570207763) (lf 5570207763)) (node (lf 3959873587) (lf 131953475846196) (lf 3959873587) (lf 3959873587)) (node (lf 14430134467) (lf 131956428636256) (lf 14430134467) (lf 14430134467)) (node (lf 2105581) (lf 7674728314962298044424) (lf 2105581) (lf 2105581))) (node (node (lf 101715094462601) (lf 9371810764144247308312) (lf 101715094462601) (lf 101715094462601)) (node (lf 9150449853405433594008) (lf 9371972910223507357750) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 69825364451415) (lf 1144040757645885542) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162391) (lf 1071957876316946452) (lf 3162391) (lf 3162391))) (node (node (lf 6644097059) (lf 8043645193033766928412) (lf 6644097059) (lf 6644097059)) (node (lf 5033730115) (lf 9371981919621785370682) (lf 5033730115) (lf 5033730115)) (node (lf 131407143297191) (lf 1130514567211335702) (lf 131407143297191) (lf 131407143297191)) (node (lf 3408193) (lf 7674728344649111994430) (lf 3408193) (lf 3408193)))) (node (node (node (lf 581639) (lf 10200743943) (lf 581639) (lf 581639)) (node (lf 24741897609229) (lf 9150611975841031946284) (lf 24741897609229) (lf 24741897609229)) (node (lf 58829979639883) (lf 8855473093253559795784) (lf 58829979639883) (lf 58829979639883)) (node (lf 2023635) (lf 1130511271360757822) (lf 2023635) (lf 2023635))) (node (node (lf 83417800140907063963435012) (lf 139646433067019) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 169328347742228) (lf 8486340043499488362550) (lf 169328347742228) (lf 169328347742228)) (node (lf 122609976533143) (lf 139654083887216) (lf 122609976533143) (lf 122609976533143)) (node (lf 17249067249) (lf 7453151215494289850380) (lf 17249067249) (lf 17249067249))) (node (node (lf 10404369013426299748362) (lf 131951596797976) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 12953559227) (lf 8486367067296275890234) (lf 12953559227) (lf 12953559227)) (node (lf 1144037465621479638) (lf 1130500272620437512) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3178785) (lf 7453250302382673575962) (lf 3178785) (lf 3178785))) (node (node (lf 10773348927599370608674) (lf 119857237147676) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 11953832472922519257092) (lf 1144019866924712000) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 8121000009) (lf 137999044771866) (lf 8121000009) (lf 8121000009)) (lf 3195211))) (node (node (node (lf 1155085) (lf 810742494416699403) (lf 1155085) (lf 1155085)) (node (lf 8707709974640019669132) (lf 7896026217641687826484) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5167947789) (lf 1026938369496236108) (lf 5167947789) (lf 5167947789)) (node (lf 8121147447) (lf 1130525565817438282) (lf 8121147447) (lf 8121147447))) (node (node (lf 47832446984211) (lf 1144031961552699403) (lf 47832446984211) (lf 47832446984211)) (node (lf 11437260579116744491030) (lf 109963377180726) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 66526426767385) (lf 9372062999808240975958) (lf 66526426767385) (lf 66526426767385)) (node (lf 3260675) (lf 8781388846397831544844) (lf 3260675) (lf 3260675))) (node (node (lf 2214830101) (lf 1116976278525526040) (lf 2214830101) (lf 2214830101)) (node (lf 69823350956087) (lf 102261695545402) (lf 69823350956087) (lf 69823350956087)) (node (lf 1859683) (lf 1130496974353940492) (lf 1859683) (lf 1859683)) (node (lf 3260715) (lf 882806693175001126) (lf 3260715) (lf 3260715))) (node (node (lf 125905692565637) (lf 1026906484061798428) (lf 125905692565637) (lf 125905692565637)) (node (lf 98530627489893313900199942) (lf 8486529200181396406336) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129856929871) (lf 1130494776941264932) (lf 62129856929871) (lf 62129856929871)) (lf 3318163))))) (node (node (node (node (node (lf 286725) (lf 3424613) (lf 286725) (lf 286725)) (node (lf 56628540203047) (lf 9150666010240467468316) (lf 56628540203047) (lf 56628540203047)) (node (lf 118210990497987) (lf 1035933474525855808) (lf 118210990497987) (lf 118210990497987)) (node (lf 69826438324327) (lf 1130511269615927332) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 95118293049477) (lf 1026915279751708679) (lf 95118293049477) (lf 95118293049477)) (node (lf 7449485359) (lf 7084387492795500675124) (lf 7449485359) (lf 7449485359)) (node (lf 5302214727) (lf 1144037459110920268) (lf 5302214727) (lf 5302214727)) (node (lf 7986798647) (lf 1130534363252768862) (lf 7986798647) (lf 7986798647))) (node (node (lf 10256777044238822162438) (lf 1080989262411497479) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 101717107957911) (lf 12214435894) (lf 101717107957911) (lf 101717107957911)) (node (lf 6376087627) (lf 9150612001129799385178) (lf 6376087627) (lf 6376087627)) (node (lf 3482023) (lf 8191120057635816423436) (lf 3482023) (lf 3482023))) (node (node (lf 86321998758028) (lf 8043555121041219354652) (lf 86321998758028) (lf 86321998758028)) (node (lf 11732417495893935570990) (lf 123157785346106) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 15504023779) (lf 1130514566540247052) (lf 15504023779) (lf 15504023779)) (node (lf 3457325) (lf 999900283486847014) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1597587) (lf 3359091) (lf 1597587) (lf 1597587)) (node (lf 12416589989) (lf 8043645201829859950636) (lf 12416589989) (lf 12416589989)) (node (lf 5973286983) (lf 1117002666804346952) (lf 5973286983) (lf 5973286983)) (node (lf 7584210993) (lf 1130500274902138922) (lf 7584210993) (lf 7584210993))) (node (node (lf 3288473613) (lf 12482723851) (lf 3288473613) (lf 3288473613)) (node (lf 11216124835161333661712) (lf 8486403092794760036404) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 131956429430984) (lf 139652339056726) (lf 131956429430984) (lf 131956429430984)) (node (lf 1153058410315284664) (lf 855758700152094728) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 48929945346057) (lf 9371756720948718764056) (lf 48929945346057) (lf 48929945346057)) (node (lf 12416639129) (lf 9371909859828724056118) (lf 12416639129) (lf 12416639129)) (node (lf 745501) (lf 8855473108646722584676) (lf 745501) (lf 745501)) (node (lf 3162383) (lf 828752501322055700) (lf 3162383) (lf 3162383))) (node (node (lf 53330676293657) (lf 9371765730346996776988) (lf 53330676293657) (lf 53330676293657)) (node (lf 175926223028256) (lf 8412724206189379584058) (lf 175926223028256) (lf 175926223028256)) (node (lf 1099008066820014244) (lf 1130534358286712852) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3424567) (lf 882809992917844030) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11074084997) (lf 3383707) (lf 11074084997) (lf 11074084997)) (node (lf 90068884532267570048622602) (lf 136350985551916) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 114912455598217) (lf 9150566955237920948296) (lf 114912455598217) (lf 114912455598217)) (node (lf 974947) (lf 1130525564072607792) (lf 974947) (lf 974947))) (node (node (lf 10403094675) (lf 109956263641095) (lf 10403094675) (lf 10403094675)) (node (lf 12148170915) (lf 9371972909123995729972) (lf 12148170915) (lf 12148170915)) (node (lf 52232775721043) (lf 131956697071716) (lf 52232775721043) (lf 52232775721043)) (node (lf 2089087) (lf 5534689831825006821388) (lf 2089087) (lf 2089087))) (node (node (lf 828746454143238280) (lf 8412616101106624823320) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1414164371814563866) (lf 1080963973644107830) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 12913288357932668993614) (lf 1144046255204073578) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 3326231) (lf 82469277925398) (lf 3326231) (lf 3326231))) (node (node (lf 11476983971) (lf 109961632350236) (lf 11476983971) (lf 11476983971)) (node (lf 13624713411) (lf 9372062984415078187066) (lf 13624713411) (lf 13624713411)) (node (lf 1108012517094375590) (lf 137999044313114) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3178821) (lf 8781587032269226901566) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9740205138888510980100) (lf 810733698323546123) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 97318390292645) (lf 9371981911925203976236) (lf 97318390292645) (lf 97318390292645)) (node (lf 1786059) (lf 9372026963314640552008) (lf 1786059) (lf 1786059)) (node (lf 1859795) (lf 1130525565012131902) (lf 1859795) (lf 1859795))) (node (node (lf 86321931657349) (lf 15033171979) (lf 86321931657349) (lf 86321931657349)) (node (lf 9002857885867424759972) (lf 864791189114060854) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1108007568553853078) (lf 9150566962934502342742) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 17249018049) (lf 6124994649384040972300) (lf 17249018049) (lf 17249018049))) (node (node (lf 120409073885339) (lf 8855401009271242670104) (lf 120409073885339) (lf 120409073885339)) (node (lf 12953559213) (lf 900822185156345914) (lf 12953559213) (lf 12953559213)) (node (lf 53332690018385) (lf 1130514566271811592) (lf 53332690018385) (lf 53332690018385)) (node (lf 3178789) (lf 12348751904) (lf 3178789) (lf 3178789))) (node (node (lf 15369281699) (lf 131951865233436) (lf 15369281699) (lf 15369281699)) (node (lf 125357748953282) (lf 126456722931776) (lf 125357748953282) (lf 125357748953282)) (node (lf 1630363545429098538) (lf 138000118136864) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3342673)))) (node (node (node (node (lf 548871) (lf 3342697) (lf 548871) (lf 548871)) (node (lf 10847144912193109417990) (lf 8412526040109193527340) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 117661167575234) (lf 1080969471202246720) (lf 117661167575234) (lf 117661167575234)) (node (lf 69826438291535) (lf 1130534359360454692) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 11544002701) (lf 1026919677798285319) (lf 11544002701) (lf 11544002701)) (node (lf 4228243495) (lf 9371783757939645825076) (lf 4228243495) (lf 4228243495)) (node (lf 7449731143) (lf 1117018059967332428) (lf 7449731143) (lf 7449731143)) (node (lf 16712130775) (lf 5534689829625983565832) (lf 16712130775) (lf 16712130775))) (node (node (lf 14429659287) (lf 7379400274593406222360) (lf 14429659287) (lf 14429659287)) (node (lf 7010591510958326464662) (lf 117659958689846) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 52232909905995) (lf 1080983764853407834) (lf 52232909905995) (lf 52232909905995)) (node (lf 3178761) (lf 8191246158425383026700) (lf 3178761) (lf 3178761))) (node (node (lf 103364630315148) (lf 98966515908636) (lf 103364630315148) (lf 103364630315148)) (node (lf 12953575611) (lf 136351925076026) (lf 12953575611) (lf 12953575611)) (node (lf 15504007331) (lf 1130488178797658132) (lf 15504007331) (lf 15504007331)) (node (lf 3244337) (lf 8781559997477323096102) (lf 3244337) (lf 3244337)))) (node (node (node (lf 872488965) (lf 3252619) (lf 872488965) (lf 872488965)) (node (lf 101166882275492) (lf 900814488574951468) (lf 101166882275492) (lf 101166882275492)) (node (lf 5436416069) (lf 123158724870216) (lf 5436416069) (lf 5436416069)) (node (lf 132507192107217) (lf 1130512369530224682) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 5435957257) (lf 102261695397899) (lf 5435957257) (lf 5435957257)) (node (lf 16174817457) (lf 1144013269854945332) (lf 16174817457) (lf 16174817457)) (node (lf 131956429430984) (lf 14630600794) (lf 131956429430984) (lf 131956429430984)) (node (lf 2089211) (lf 7010555456314998652936) (lf 2089211) (lf 2089211))) (node (node (lf 48930482233353) (lf 819738702179123224) (lf 48930482233353) (lf 48930482233353)) (node (lf 106115288703129) (lf 8855419040162426601526) (lf 106115288703129) (lf 106115288703129)) (node (lf 1567305452923486236) (lf 1117018059967381604) (lf 1567305452923486236) (lf 1567305452923486236)) (node (lf 3293455) (lf 7453250299084138692628) (lf 3293455) (lf 3293455))) (node (node (lf 10625756967207516209168) (lf 8043618171436002656284) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 9445602264933595545776) (lf 1026922976736215098) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 6912794663) (lf 1130494776001740822) (lf 6912794663) (lf 6912794663)) (node (lf 3440955) (lf 108863999901766) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13221601413) (lf 3506559) (lf 13221601413) (lf 13221601413)) (node (lf 11544125602) (lf 9150548925446248644652) (lf 11544125602) (lf 11544125602)) (node (lf 114362699792520) (lf 9150593976835685220424) (lf 114362699792520) (lf 114362699792520)) (node (lf 1666396739890462770) (lf 138001998348358) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 12013723795) (lf 1008916274136809479) (lf 12013723795) (lf 12013723795)) (node (lf 12282388627) (lf 7379535399074901999670) (lf 12282388627) (lf 12282388627)) (node (lf 48934106488855) (lf 131956831289446) (lf 48934106488855) (lf 48934106488855)) (node (lf 1720444884563509310) (lf 6124985642184786214924) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 32437539397651) (lf 1143997876692156440) (lf 32437539397651) (lf 32437539397651)) (node (lf 103916399583387) (lf 9372026953419035902006) (lf 103916399583387) (lf 103916399583387)) (node (lf 15101321435) (lf 1130484879457419272) (lf 15101321435) (lf 15101321435)) (node (lf 3162395) (lf 855785094336987158) (lf 3162395) (lf 3162395))) (node (node (lf 8338730055520019054755) (lf 10469605404) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14161600707) (lf 8043681241621995257920) (lf 14161600707) (lf 14161600707)) (node (lf 8121016421) (lf 1130500273828397082) (lf 8121016421) (lf 8121016421)) (node (lf 3342661) (lf 936856480538820676) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13490004101) (lf 85767007469579) (lf 13490004101) (lf 13490004101)) (node (lf 97318390243469) (lf 9150666019036560490540) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436448843) (lf 15033172044) (lf 5436448843) (lf 5436448843)) (node (lf 2040053) (lf 1130534361507938372) (lf 2040053) (lf 2040053))) (node (node (lf 702645114753925252) (lf 868363) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 9002857885867424645268) (lf 8412580088802280210486) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53332287348761) (lf 9150593984532266614870) (lf 53332287348761) (lf 53332287348761)) (node (lf 9482770504547611443392) (lf 6125012663782550487052) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 1286173) (lf 8855446045267516456984) (lf 1286173) (lf 1286173)) (node (lf 12684992669) (lf 8855337977568157040698) (lf 12684992669) (lf 12684992669)) (node (lf 53332287299617) (lf 1130534357481406472) (lf 53332287299617) (lf 53332287299617)) (node (lf 3227943) (lf 7305766427282834440228) (lf 3227943) (lf 3227943))) (node (node (lf 11611185285) (lf 8412679153700431380508) (lf 11611185285) (lf 11611185285)) (node (lf 125357547602052) (lf 139650862661696) (lf 125357547602052) (lf 125357547602052)) (node (lf 16175177957) (lf 138001863180320) (lf 16175177957) (lf 16175177957)) (lf 3490135)))) (node (node (node (node (lf 286739) (lf 3457387) (lf 286739) (lf 286739)) (node (lf 15503646887) (lf 819749697295401004) (lf 15503646887) (lf 15503646887)) (node (lf 1646665) (lf 9372026958916594040896) (lf 1646665) (lf 1646665)) (node (lf 140203907735783) (lf 138001058676774) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 647185) (lf 100060658843659) (lf 647185) (lf 647185)) (node (lf 35737416622125) (lf 8486367063997741006900) (lf 35737416622125) (lf 35737416622125)) (node (lf 62127843434569) (lf 1117024657037197388) (lf 62127843434569) (lf 62127843434569)) (node (lf 17114783927) (lf 7010429355525432049672) (lf 17114783927) (lf 17114783927))) (node (node (lf 14429905047) (lf 94568200896536) (lf 14429905047) (lf 14429905047)) (node (lf 9076653869361651826838) (lf 126456051843126) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 120410684874907) (lf 1026943867457142880) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293449) (lf 7010438369321756573716) (lf 3293449) (lf 3293449))) (node (node (lf 1564823) (lf 7084369465202851627036) (lf 1564823) (lf 1564823)) (node (lf 140200551866551) (lf 8412679170193105797178) (lf 140200551866551) (lf 140200551866551)) (node (lf 6778560549) (lf 1130496974890811412) (lf 6778560549) (lf 6778560549)) (node (lf 3375413) (lf 8781505956480817807402) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1409392645) (lf 3449251) (lf 1409392645) (lf 1409392645)) (node (lf 101166882259080) (lf 1116987273641558060) (lf 101166882259080) (lf 101166882259080)) (node (lf 4899512329) (lf 131954818023496) (lf 4899512329) (lf 4899512329)) (node (lf 132507057660081) (lf 1130525563669954602) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1204243) (lf 963875879145439243) (lf 1204243) (lf 1204243)) (node (lf 3959857203) (lf 125356405981236) (lf 3959857203) (lf 3959857203)) (node (lf 5839151123) (lf 125359358771296) (lf 5839151123) (lf 5839151123)) (node (lf 2056429) (lf 7231979435594699227144) (lf 2056429) (lf 2056429))) (node (node (lf 10330573015638421438472) (lf 9150422813661565763608) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 12953526425) (lf 1026920777712959542) (lf 12953526425) (lf 12953526425)) (node (lf 69825498701911) (lf 9372063007504822370404) (lf 69825498701911) (lf 69825498701911)) (node (lf 3227925) (lf 855785094202769428) (lf 3227925) (lf 3227925))) (node (node (lf 2885984291) (lf 864776895462899740) (lf 2885984291) (lf 2885984291)) (node (lf 1153027620096901296) (lf 1035930175990972474) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 131407143526599) (lf 1130507970141470742) (lf 131407143526599) (lf 131407143526599)) (node (lf 3277119) (lf 122058139484248) (lf 3277119) (lf 3277119)))) (node (node (node (lf 73735) (lf 837753097467133963) (lf 73735) (lf 73735)) (node (lf 1417261) (lf 8486529189186280128556) (lf 1417261) (lf 1417261)) (node (lf 50032947060803) (lf 9150611991234194735176) (lf 50032947060803) (lf 50032947060803)) (node (lf 2007219) (lf 16845832280) (lf 2007219) (lf 2007219))) (node (node (lf 29139004465171) (lf 123151745384459) (lf 29139004465171) (lf 29139004465171)) (node (lf 1482805) (lf 8043618185729653817398) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215151126) (lf 16643981418) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9445881521099733975230) (lf 7010429357724455305228) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10404224881745549475850) (lf 125354526933016) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 9224227824150619963546) (lf 105565599039546) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 140202699612375) (lf 1130493675550572552) (lf 140202699612375) (lf 140202699612375)) (node (lf 3293467) (lf 891797393312579610) (lf 3293467) (lf 3293467))) (node (node (lf 29140078338053) (lf 1116978477548535836) (lf 29140078338053) (lf 29140078338053)) (node (lf 8338874188302428700867) (lf 12885524544) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 8121016393) (lf 1130512368456482842) (lf 8121016393) (lf 8121016393)) (lf 3260743))) (node (node (node (lf 221195) (lf 85769020735499) (lf 221195) (lf 221195)) (node (lf 8707709976289488486564) (lf 7084369478396991160372) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5167996941) (lf 16107044940) (lf 5167996941) (lf 5167996941)) (node (lf 8523817079) (lf 1130534361642156102) (lf 8523817079) (lf 8523817079))) (node (node (lf 810733705035423876) (lf 1026938369496236043) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 34638307581975) (lf 9150449851752004452406) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526963769417) (lf 1080981565830152278) (lf 66526963769417) (lf 66526963769417)) (node (lf 3219847) (lf 7453178237092054122508) (lf 3219847) (lf 3219847))) (node (node (lf 15944730714125) (lf 8855473066865280729112) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738356244527) (lf 981886979388571706) (lf 35738356244527) (lf 35738356244527)) (node (lf 17181712606) (lf 137998104789004) (lf 17181712606) (lf 17181712606)) (node (lf 3162411) (lf 828755801064947750) (lf 3162411) (lf 3162411))) (node (node (lf 15369281669) (lf 9150593952646429409308) (lf 15369281669) (lf 15369281669)) (node (lf 56630151028807) (lf 8855419045659984740416) (lf 56630151028807) (lf 56630151028807)) (node (lf 1957999) (lf 16845045792) (lf 1957999) (lf 1957999)) (lf 3293533)))) (node (node (node (node (lf 1204357) (lf 3309935) (lf 1204357) (lf 1204357)) (node (lf 11208532105) (lf 8043618180232095678508) (lf 11208532105) (lf 11208532105)) (node (lf 40136939708425) (lf 1008916274136842312) (lf 40136939708425) (lf 40136939708425)) (node (lf 17047617775) (lf 1130517866820010022) (lf 17047617775) (lf 17047617775))) (node (node (lf 647215) (lf 1144014369366392843) (lf 647215) (lf 647215)) (node (lf 11215908654132681342992) (lf 109963242962996) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 62128917192777) (lf 126458199326806) (lf 62128917192777) (lf 62128917192777)) (node (lf 2039929) (lf 7010438362724686807048) (lf 2039929) (lf 2039929))) (node (node (lf 13745439023113) (lf 9371720692151699734552) (lf 13745439023113) (lf 13745439023113)) (node (lf 101717107974297) (lf 139650191573046) (lf 101717107974297) (lf 101717107974297)) (node (lf 1126020317460381850) (lf 9150621011627589025888) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3244301) (lf 891794094777696276) (lf 3244301) (lf 3244301))) (node (node (lf 35736342732825) (lf 8043600157037493141532) (lf 35736342732825) (lf 35736342732825)) (node (lf 1581121) (lf 8412697184591615311930) (lf 1581121) (lf 1581121)) (node (lf 1099008066820260036) (lf 1130507970007253012) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3506485) (lf 101166881636400) (lf 3506485) (lf 3506485)))) (node (node (node (lf 4630683653) (lf 3187075) (lf 4630683653) (lf 4630683653)) (node (lf 58827831877675) (lf 125355869110316) (lf 58827831877675) (lf 58827831877675)) (node (lf 5973286921) (lf 8412679177889687191624) (lf 5973286921) (lf 5973286921)) (node (lf 1085498367919390896) (lf 1130511270421233712) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1812127763) (lf 105560230330379) (lf 1812127763) (lf 1812127763)) (node (lf 3691405347) (lf 136351522422836) (lf 3691405347) (lf 3691405347)) (node (lf 14430134419) (lf 136354475212896) (lf 14430134419) (lf 14430134419)) (node (lf 2105533) (lf 882780299661443080) (lf 2105533) (lf 2105533))) (node (node (lf 101715094446217) (lf 900803493458673688) (lf 101715094446217) (lf 101715094446217)) (node (lf 1531963) (lf 1035927976967716918) (lf 1531963) (lf 1531963)) (node (lf 69825364451407) (lf 9150666050922397696102) (lf 69825364451407) (lf 69825364451407)) (node (lf 3211543) (lf 855765298966937620) (lf 3211543) (lf 3211543))) (node (node (lf 11208532131) (lf 8265006121918684200988) (lf 11208532131) (lf 11208532131)) (node (lf 5033746499) (lf 1080966172667363386) (lf 5033746499) (lf 5033746499)) (node (lf 135805189808295) (lf 1130517865746268182) (lf 135805189808295) (lf 135805189808295)) (node (lf 3440961) (lf 882809986475393086) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1122313) (lf 10200743947) (lf 1122313) (lf 1122313)) (node (lf 26941055082509) (lf 9371972904725949218860) (lf 26941055082509) (lf 26941055082509)) (node (lf 58829979607107) (lf 9150620998433449492552) (lf 58829979607107) (lf 58829979607107)) (node (lf 2023603) (lf 1130512370872401982) (lf 2023603) (lf 2023603))) (node (node (lf 10182728842672787832836) (lf 14362001415) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 101716973740197) (lf 837769593363054646) (lf 101716973740197) (lf 101716973740197)) (node (lf 1108007568553951430) (lf 139654620758136) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 17249067233) (lf 7674512144379207122956) (lf 17249067233) (lf 17249067233))) (node (node (lf 12550643867) (lf 136349643374616) (lf 12550643867) (lf 12550643867)) (node (lf 12685107381) (lf 864793390150582330) (lf 12685107381) (lf 12685107381)) (node (lf 1843297) (lf 138001058430984) (lf 1843297) (lf 1843297)) (node (lf 3211553) (lf 101165405241370) (lf 3211553) (lf 3211553))) (node (node (lf 10773348923200854310916) (lf 123155772080156) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 97926681079912863791333380) (lf 117660629778496) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8121098313) (lf 1130525562596212762) (lf 8121098313) (lf 8121098313)) (lf 3391821))) (node (node (node (lf 42334217805837) (lf 819749693805658123) (lf 42334217805837) (lf 42334217805837)) (node (lf 8707709976289488437388) (lf 8412535051706494795828) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12248998395249496195084) (lf 1117012562409111628) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 8523800679) (lf 1130534361910591562) (lf 8523800679) (lf 8523800679))) (node (node (lf 10256632912558071889926) (lf 1080983764853276683) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 11437512784544503578662) (lf 8265042165009354391606) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12691792317210438467608) (lf 9150593986731289870426) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3285391) (lf 828753600296828940) (lf 3285391) (lf 3285391))) (node (node (lf 10477894764999764770828) (lf 1143997876692402200) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 69823350956079) (lf 1116994970222952506) (lf 69823350956079) (lf 69823350956079)) (node (lf 6913040483) (lf 1130500272888872972) (lf 6913040483) (lf 6913040483)) (node (lf 3309867) (lf 891813892429758502) (lf 3309867) (lf 3309867))) (node (node (lf 125906229436549) (lf 9150620974244193681436) (lf 125906229436549) (lf 125906229436549)) (node (lf 98531217785703672605851654) (lf 1026926275271098432) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129856929839) (lf 1130496975964553252) (lf 62129856929839) (lf 62129856929839)) (lf 3342687))))))
set_option maxRecDepth 524288 in
private def p34898 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42ce41f873c8def1ae435b905504ee261c0cd8197032642a403c828d0dee38046d68dc91bc63834058849121621bfc0918e03044a355a858c16f02e202240258d928def261c82a90a9051a01e40cb819b0dee37a46d98e47092242ac8588d5c8dff016437f50b1844a38ea855c059006602ac09190a780c6418605090610e1d1bde4c39055214e42a40db828d00f2064c0cb819b0d721adc13b86b30d621abc330865904b21bdc8558309073a08641cf829f0b821e2c80b86f30eee09142f18dbd00b2427a37bc6b1012602c437b90af88ce37ca856cdb51cb2016424880a0a1571ac46da80590dee119c72850a98326065c0cd8e271b9a36c471b8de7050e01dc02c84910162028439386f30f1638a414386b30d5e0c241ce839f0c4e0a92528c81d0ea91bde14680790d62122c2f18a51048a1de437b8729014202c46e385131bf1429e01086b90d6e4154852c2770119381e7038d57083e382284fc28d00f2390c7058df31cfa0964058849120cd415635990a0930f1ae435b86b3130e415483c909f214709dc850c1c704a9427e83c90991cb5427622083eaa13716a420250998d661abc1d5909186120e7283cce252132392484d8987212209a471c828900f2016c35986af03363a1c82d80a10e561bec3b7906905e241e284dd0991c9237ec35986af015635bc0cb909b20f341e41ce509b8cca19641168314a13341547078e25036a261c12b81931bc201dc84d9099016237ea84dd05b03363a1a84cc28300b61acc35780a120ce1cac1cf86fb073a1dbc1788208a0ab42444c382570d661abc135826f1c72392403c82810336065c7438dc51bf6416c02c80b101421cac37d876f20aa38948339069212f0e7c178839ca0ab42444c3826b1c7201e41378e490502066c743905b032e371402c8dfb0162028439386f30f16095c14f86b30d5e0e7c82a839ca12b20fc3b550919b16261c8478dfb014a01d435c86b7212238e413e819b032e064c7438dc51bc205cc84b81232129425e02c905b092e0284144821b1c4942561148d6ea12721043a850919b16261c8478dfb014a01d412b86b30d62099c12a8e0f005200e40c98de102e6020438d86f30e9e066c0cb846b1d0e371473f80bf0a260562847c6b90d6e1acc13d908d84fe422e0e08254a11320fc3e8508790821ca24c3c9871cb542163ae81aa892f02fc02c8496930f41dc71c86b30d5e37ec4c38e4907560e74178830b06123714712805903720a24113822d0412383c6b7876b006602ac0918e6f8de61c3c0314987a0ee38e44c382591c1e096c6c5804d1bf608ac6b78e6f02de0222737c05701620a0403c819b032e064c7438dc51bc2416c09186ff817e028424bc7270e521cac37986f70df61d743a8874103560564299810087ef02c402d81a90eba1d843b186f30df61bfc393876b0e261e44050820b00d6018c15285a907ee125c01a8e771d063fd47375083841242063a1881d0ee141fe07f806320fb1cf441f870ea0f71d7c829c8410e69261e82986b10cc619640cd819703263a1c6e289871cfe405c73b84e909a6292a83cc3ab1cb541de3598250a0eb010c04650738e061dca838c51308ce39fa837c8491027210c409506d8ee641ae05087030e5d41a60dc8208a0cf0a7c832c0a120c71e2c830c83f0e4d261e6f08dfb1b4e1ae43588513130e417e0c58189009602326d3c16f02e205cc6d38d8b20bb012c044505b8d62123424488239cee405c73f47078e0e208a82cc6610cb2085c2e1505783ea3b0a82ac3091cb5414e0cd81931d0e14246f050518d5e188a3d4c6230c791b5636e86170da91c2e38587a8a05f40bc3d5504fa0721c363868844a09b044418a504b8cee1b3a815d02b0f55412615b90478d460b6c822c8330f33210c3cc50438ce6410a382c8350e0a1efc1d2470d8e1a20c4351504385860ba2192c6910cde1b9c19286a8a08319bc37186a6a07f19bc37186a4a07b19dc351503b8e1a1eea81cc6830d9d40de0d383a6a06b1c343dd83a6a0671eec3d1c8470f451e6e3cd83a70e0a1efa818c845205f211c3cb502d856a0b6a415c0fb06011d36415864e8e131c243a6502b908e20c2814c66f0d49409e38287a706011fa642387e8a04b1acc1aa835705a2093a811c8370f35408607d84d69fcf19843298fe6853b0a740d283a8a03f1a0c1be82fea03b007c01383e88387070c0e09010a037404480cc1c1049d405e1e6846a9d8719cc196836505cd32266448ec30b9a17646494ec3992e173c6484c89991e32342e98c889d833b0476284231d851ab637286ac9d8310e42138ec0a02b0a84809c76b107e1e2a1acc6b306c20d62808c6b306b1403e3eb900d903a1d0a805c35f058a0b9a270c69908221382804c65b0cce138a803c6e70d59401634686aaa00719bc35650018cde1a2c3544fff8d5e1acc5e14ffd907e1f82273c4e70cba13822b8c5710d893fee6b385131ad93fe633981f50b4d3fde1e384629feb11047f9c3c508213fc622284109fdf111c0394fed888a103a7f5c4bd097e19ac32a82e703d707fc0f5802a9fd30dbc3624fe786d21b12126c1c70499201642188049fcb1b347f1c8311fc3211c4224fdf8cf613d43514fdd997a13b46514fdb8cfa1a8a7ecc6a30c920b622ffc5fd0bfe02827ebc2bd06ea0d0a7eac1c70431127e24d849f1909) (ReplayFast.packedGroup 6 0x360c12e825b1c0a086c71e40dd8d621acc8a48d9f01ba05bc0b6801f0111452635886b32291452e35886b3005e00c46c18d9f2293031c0c0816ca28f015c03c8193032e066c6d48ddf1b8e02ac09180ff0e86207439680a1228b122486c8dd8a2870c841968a82a2830af41c18344908b211c422904aa27f1cd44208710a1bf37342f18dd89ff73fec6a940b5816a0a5435c86af0d6a1acc86f80b51b1e199432c913d832e0c5289dc6610cb21abc89cc5c70c4544de14082831c2144d68728e111c5e16bc107512f852a08d26c7c2950de61ae435a83b7054f1abc359839d042e414205ad077052a1abc35980b50de6065c0c9819b0c46187c85c86251b1e089410b85bd223e0e741cf82a70f1e20bc38991351b6235446e1828100ae44bc8325135a23e01648988de71bf237c4140848d20c944c602c9133050241948978e75226235b2899c0591ab638bc898c123085601aa897c48d0912448e86c8e709b1f1ac433086591b5e38446f28e230b8e016414080b1202e41942448e1c992312342448c909ae3448c6c78d7102e235d26c7c17b02e6363a891cd911b8e05dc6bb40b5a23a02d287fc0b11aed02d68989123040641dc33086590d5e44bc05380b50162188c6bb8df521fe171a6c9cd93023a36b2898d12320ee447c897c2830406016c33086590d5e066c311861f0c4a064c2e390b907e644bc832912b091238da897c28300b61abc311861f0b52189480a90dca2470a54379511ba246446c6be512d8246018a895c6b11c62405c7175129905e1dba891c25f04b637fa88bc761222b20bc389509f80b6445a735c07722453916358848b091e324670e90171c35299e02c80a1218e041a4bbc0bf22451bce379809d1922436470e46f3832e02748708c91032e261c722809d0d6e1ad43308659223a1bcc115863d0b8643646de8d670c4e16b44bb81231be51bde42387aa8de73244722809d130e1ae435b86b50cc2196431e85c30de6382c89386270b5a09dc6ff909f14cd1bce33086510d6e1684118911d0d7239ac379912704ee189c37b825904be4452893c6b30d624482379c1b500b60a1c88991270416189c3b586f30f160a840588df29cd71ac480b91270c4e16b437b8d27211e165c0218e6b088601ca893c25704b2449683b8e30a247064c6e5512184aa00a4235511f816202b46aa50cb8d5e301c86586011825447635986af066e0c9c1ce5115a0ea35f2648d115130e391404e86b70d6a1ac433086590c7a170c31385ad1a1634e422d8c90a23709646bc51198d5e2d2c5a38601167d445604e91151c2d445e0188062a22b02746f28987013a39140cb91151c22178c6d78059091601ec14386b70d6a1acc35780b101421c9c379878b0c7a189c83282a504b20e7c6fe839d04560c9c6ac812312f544566d78059091601ec14386b304a2095c6f2830981620c22889ce1d0b6a39c2888c8410e39419683282a0a21f16ac70d510d8d62372c6ec85b5202e375a885c0b11bc9442639380a0a20f3f844015105809a0222881c07900b606e486e82450eda44064208778a1ff010c2228072a18b43143b750fd80b6437284fc6b3213e34e2533c6af14c2299c2fd86f6a1f705cc050808321f31c9c41f871aa1ef010c04450f58d661abc5de85fb176d43ce35c90f100e604e40c450f18d72010c022818ca1df122c2478e708e071dac3b986f30e061c3c3ec90bca1db1cac05046fb81421c9c39586f30df61c3c3ea90bda17a019a875c0a107fe1cac874c82f0fa9439e3b987fd0fb1439602d805d1c35438e0d98254a1bb06e41054e45832e391286cc6b108cd427e11f8bb89c8b36cc86c909f130e29c404e8e130522198432c819b1c8e37a405980ab1c8a3574870822b0b8616b486e50e18d721ad435986af0cca196418a90df876e0e7286ec04300b61ae435b86b31c0206d410587730e061f6486e802904aa429286ec6b108d63fc47218e4121b70efc2698404a1b3261c538809d1c260a4402d86b30326373c03b80a10e561bec3b785ad041606cc0dc82551c4d427e4c38a71013a384c148805b211e35fc83b8e27213e06e4148805b0e561bec3b790a98b5a082a84fc075014202946f44a718d62122c2478e43202e39023bbc5e3077e144c23046f78d5e298c3bb8a68813b261c85486f701391dde3038a70813b1ae435a86b30d5e02741db839d061a066c71d828d00f2360412d80a71cb236d424880590613028439386f30f16189c150409d851a01e484790770d661abc10e8309044a0e741cf819b032e027484f87771aee35cc6bc90ab1a99427e6f48e011aba42ac6d9477780f2096c0538776813b1ac404e848b0922123c84f90d7a02e39d2854c6f7211e41dc8548986a1ab1d0407f50d3817e064c6e650d180c6001407f50c1a1820282856c71d10821e3237bc6f7043a1bdc82a89870d721ad435986af0336065c0c983b7073a0bc410f8db5215a38ea867d0c7014142b685c90aca187430c05050cd905e1d02865c6af182e303c3038c08a1931adc35a863ca18f1d04862c82f0e5542b66af8059050e02b46f58dd1215a048c05f90c38e5a403407f50c18e5e0a8c85fc7030f2542f600483fe8eef0a1c358829f20ce1e2c006805900ba1bcc6d88dbb0eee405c12290bb8bc636f285cc07700f2373285bc04d011942d670182591c51)) (q (ReplayFast.packedGroup 6 0xaac332865914b2085c49a831094b31abc30d90cb1bc1285e4918dd30476194433286610cb21abc35b8a6d06f20e0c5158a17055e0c8453483110436085c2d08a610b9a2962491c23b0cca196435781911246088418c8a9915e60aa459bca6d0706285a579c6af15e60dd41c18c1295e71abc5a5837915e52a6633086511246089c35b85a10322199432c822106321ad449a8a99142e2cdc1558b470bb240a45a44a9984760a5415e8a8d068924d63308651044e1adc2d08935044219643578a2b17fe0aac60785cd125e301a546c3a520761eaa49ac2a906720abc5348a590bb229aa491c1910476199432c86af0626248c1548a6d126a285a491c6650cb20c4c11d86af12462bcc609893587063932491c6650cb20c4c11d86af1c9a0de41ba8b4a8477199432c86b31ffe288415582a9177e2d7c11d8923032224d41898a98926b1acc5df86510cc2196435786b70442089c2d08baf0b9a2edc497c61f0b85248e7ff86510cc21adc3598dd306fa2b7c6e88227065216845e085d9175d08ee0c9892281bb03740c980dd125e08ec491cdd11b8e1acc88e822d032e248c49a40dd925e08ec7ff86510cca198435b86b301ba374c6e882271b9216845d781d9151a3b0c18e8b5f15070df456f496b84360c4206ecfff0cca1964359819101ba0c4c56f915915062d7a06ec191052a3ffc32886650cc2196435b86b30442089c18c85a115be2ebc06e8b5f06720abc5e085d9177d037612b907703220df41d28db71c5638643de828905ea1e6406e492f84763ffc32886650cc2196435b86b3125e25ac0c89147229a38f48a78b5f06fa2b7c18c831d043a2a3470085a103b22eba8a7c6b90d6a0eca8a6c6b30d721ad48a683b316bd411682282d8a29b451c0c88fff0cca196435786b50d6e1acc14d8bbf229a0df456f8319042e1ea28a6c299052e095c83b81910d6622bc4568db71c56453412c825b1c3238146c181b9045645241248d611b3e1dec8a5811f105e1c4c031514783223ffc35c86650cb21ad435983af06262d7c54ccadf15070df4726496b9ba2373c11d892f1ba60a14359823b115e22b47ff82570d5e09446e68259229e37246a9821d015a372c0dc82490ef61de441788410ede1e3483490dd06fa16a42d682a51bc2189430d492f84ae1acc83b81931b9a374488e8197229e24d46e389239b52048c6a9423b9506064c11d8dd085831a0429b86ce84772a0c12b907715320b043d588470f2e1ac4357911d032e064c0cd8dc71b52373485c8ddf0476453c6a9812312fe24bc4b5831d0a7e248c855915295072a6454182c10f56211c3dd91471c7a45541138e05074a459a8aaca831c99451e54c8a831ba606446db825720ee38ac11d82c10f56211c3cb825904b6360c8a48d9f0172451c8a9c2b705b12a6654182c10f56211c3cb8257057a2a640c990771c5608ec06e8e1922a339348a6c21d0442381412c8e3c81bb064c12b90771c5601e40c88db71c9a037412c8e3d045a35840ca8e671bda42ac8a1c489227f4364730509f9cc2122c73440dd9c9a095c3598e0505b208ac1138d611c7a03746c1825b1c562b2e0e0825281bb02b48a581911b6e45246cf80b9023e427c89f80dc95330af41788a8305821eac423879704ae1abc3598dd320ee0e746e681971b52371c6e8911d065a0eac8a78dcf1aa6096409182d912452a0e357915115060e0c1ba8c130d5e0dcc12b86650d66455c7618acb04a2194433086af0d6e45746ff4a83a2a20b043d588470f2e095c3598a8322860de454c82511c51450e8a88373229a06448b04a998ca2198435b914306420c7454c82d903a216848b151438ca2198435b8af322860b640e89152950745441b986650cb22a0a160c6650cb20b041b9915106920af4541c2b722c206448a683791506455410e914306322bca541c6650cb245948a18ec306262a0a8b2c6b90ca2199454c8af3063a0b9a8b0c2570d66457e1288dcca2a3095c8a8916122be0de48b28dc91ba2459e32886610d6e16848b18af3166e07648a1516386420c7454c81d917fd457e32886610d5e1adc5a591631b92459c18e915ea2cf1ae432886650cc21abc35b82e722bd458e6e8825722c545868a882570d5e0e0c1ba8c1322c245966e89163844e373c12d90b71ae9458632886650cc21abc35b8dc91d86457e565915d83b21684698515186e61ae432886610d5e1ad435b915107060dd4609915722b20ce46a483b3055e351c2d0915b8bb234c28acc6b90d6a0ec28abc6b90d6a0ec435c86b5044e0eca8a8c19106e61ae433286590d6a45341bc915122aa0874113831907662bca8aac1910d72199432c86b522a945460c886b90cca196435a915122ab0c4c1d88af2a2a306448a88b18a2a707642d08b36a2a3194433286610cb21adc18c83210652085c60885a1180e173c5ff514d8ca2199433086590d5e1adc5a5831306320ca410e82171a92168469e85cf1a610b061a2834705820af415b823b228f451c8a681931aa637448a7c22d0456373c12c8dc8a29b095c6e98d61032236dc8a68d832292367c6f6811d032236dc8a48d9f00b203fc39e8743107e2074399877101ba41a401e8e19043e38128a6c25d04b638141148e3ca28f451c6e98ded032236dc05581232296015c12b80630e1e1c4441f88410ed61cd48348e1901ba) (ReplayFast.packedGroup 6 0x45841478aff113e37e40918b210ffa1dcc8348209218b438c71b4b2180ae1c5c3a290d095ff458414788a100ae02ac0518d77229244146c88de7023e02e4834908101fd227e8b0828f1142015c357889f103a1cb43b88209041e004c2d480a10c46286e248905a913f458414788a10322064c332865904060c640a680dd00ae1abc8b8916915fe227c50d82ab0c3e2d3c6fd85f90bfe2b8e862820e94371abc3598ae320ee286c11f8de695ff22840c881930cca19641018319032a198435786b50d9214f429a8dfb0c46187c31a85c71bea15e421e8b2108162bfa8b8c7630e86458445081910326199432c820306321ac43578b3122de1b245758d8d055e187c6fd5161914206440c986650cb2080c18c819500ae1ac435786b3229637b473380ab0246018c38787130e2a20fc417881d0e7a1d848b480ff020a2cc405b853722c145be35886af0d662cc41bc8ad6a2d737cc80b8df0a2d31d8c3a180570d621acc09180ff020a02dc299916182da05bc0d5515d9bce2cdc6f14d8d80ae1ac4359812301fe06a405b915c914345840a680dd0326064402b86b90d5e1ad43598dab1b6e02ac1478d8d076645641d08a8311420e0c4624a83832236ac0c98db7074206546e191630d5e1acc05090670e4e095c41f90770f1636c4152823f0c4a2a0c5b24d8d832206546e19163032636dc1478dab0156053406e80570d621abc359916701421c9c41f871b22d235cc017916b14d23634063816d02de020c040825708ce41dc6de8db108e2178c8b6cdbf106a37128b5c19122d235cc01781951b86458c0c98db7051e36ac055805722ce429a737ce6f0e4d45a60c881951b86458c0c98db7051e36ac055805722ce0284393883f0e1e45246c680310252018a8b3c07900ea36c48b2d1051ae5458e3588489091a36f480b8dbaa2c3064c02b86b10d660bdc8a58ded0156048c031870f0e2220fc42087270e7a1c748ad809905060a2471e8e2b20ee441412a82571b060094040915d82de05b28adc1931bda048c05581951cce015c358915b1b3e02e408084d31cbe405c730807b091202828adc1931bda02ac0ca8e6700ae45246c18075228602828acce3d05ee36ca8abc0bf00f20d0417b81571b1e43343a95155942e2d7a843c01d0142421c37a508b8d6638048458e26a29f453c6f04b3783822cda8a7c3411c7145362358e428f9720bc3e551478e62100c3edc7b90fb54416359826904a143e687c80a0a2071ca40504ffd8142128c7fe8726a12302ac6f25079817602e46e581911b5d40ee71383411c7940d635786b32121405654c83a89b0305bc0b98af31b012cde359826704a529a608f8b3694c329a45304fff8682055a6fbc057014602040328dc1a22a1c7a6c7c0bf01fd351e03c82429a7b0de41d24c078e5e028424490d91be52f0642487ad90861eb25a5c057015606a407f8b47a19a1d823bec81d0ef92cde0948daa95e709bc8824a998fde1efa3bfc77f003a1ff43804a8383221abc0ca861f1b861b246e24a6d903a1cb2534ca691b5604bc6a84a69824e04946aa4a619b8237dc0918d6a92371ae435a813f0761213e35c86b502760ec241ac6350c3d200635786b307560e723d5d0350f551fbe41b88348c37374c0c88db686131fbc400884e854f047416d423b856e0b6a06ec6b10d5e1acc06e823b0c36246c0c882a71c7a36dc02c8ded0162065473383091c56095482a80291c3211ac1418e6100f6122483286250c3e29663138e68861302c4357807905020c24734861f0c4618942d490652206123470c85bd1cbd0c262488308945711ac7304309850201e41844a21843a3932491c2551c550a9e0c886b90d6a0a9c49183b31269248e35c86650cb21adc18c831320aa0874190827712450a9e35c86650cb21adc1cf8923142e0c641899055054d285e1cf86b315e62a0c7ff49358d6624d2491c6af0d66288453683791455246e30d823b01ba1ae435a89230766246a491cdd30d721abc35a86b320aa248c50b8a2114da0de45158321075d285e35c86b7142d248e6e986b90d6e248c50bc277043a374249acaf316bd248e35786b3166e288248dcdc71b96016c11d8dcf0c36374c14280dd0d62199432c86af0d660e840588b5f117e2fd46098af320ce0c6429f81991bbd186e11d80dd0d5e1acc37981931b9e186c6e5805b0506246c1ce905105e216a430f8dc7041e18940589014923708ec06e81931b9e186c379839f1b960a0c02d86b10336371c89d8ddf0162405c6ec807b0912419a30dc0b50d721adc82a8d8f054f087413b423b81ba08ec0c980dd04761abc35982a7073a0eac6e842a781ba248c11d86510cb21ad415382a907560abc83b8a691b9a186c10b86a714c2174c535461b8d5e372c14491030b52180430d9078854f037411d8dc70ca2199433086590d6e065c6d482a7062a4474113822d0652354c2d0812312e2246c4be82ab0bb225ea153c19b1bbe065c6d48dc70436088c15390551b92354c4c38dcd2172124414690aa924708ec32886650cc2196435786b70d6629b415582a91a8e0e740cb8a5915320c5211dc23b0ca2199433086590d5e1adc4918dd3142e0aac1548af3126a0de46a38a5906222a6610d82170b4234f42e68d3094b3194433086af0d6e089c19485a122b6352249ac23b1246374c50b82a915e6))) (q (q (ReplayFast.packedGroup 6 0x83609180ab01fa015c35781b515fe2c8414887fd1bc21dcc1064241972a090409180ab00ae363c39e883f0e1e22546bf802f00c52e5609180ab05062bfa44ac0570246363c3a1881d0ee21cf441f870f01561abc44a8aff00c60a440038033172a08361068d8d8b52188a678c17301012e5671c8b371c1d225609180ab07170a2457f43778c46392211ec23d0d7203f40c5824180ae048c1208d8f0e7a20fc3878743103a1dc409180ab00ae1abc57f806305060a2414880070066422c10691050b52188c71c4241824602ac07e8aff05060a246e791051b9908f607e816f024602ac07c80570d62372c03b80bf1b1e1d0c3a0881d105e1cb43a9815702b208f42338e1c847b01dc33286590a26388c0cd83191c32285c1bb845d014103f635886650cb21acc0c88193032a22541c580fd047a0c648488e191c4637948ad91711c2241dc12a8257004a00a40b6846b02de387403d8241074245bc7099169220a20746bd872101010906091915b212206a45a5876320f220746ca8721229202046bd423d8d621abc82a823d14d2426c1204a6980f201ec1c2d0d91c61090611e905501fa0e2c0ca81930322015c1208e2b1bce02ac091838501421cac534882f000a43521c2d0551bce196435786b50d66198c14982851c72389c311861f0c6a16f42bc8e3309d238bc2b584d319e20e145ca4a69871641546f38123015639ba120c38b0326064402b86b10d6636341208a69024637ac6f68dff1b220a2c01780c7014205b4393816f107e1c6c040825b226109066c680fd0716064c02b8241000a452c07f828b219d363602f80ab223e36346f4424180be09048b08193048242ac02b90a6a1570a2c1408e3c848308f41c5814d01ba06540c9819100ae196435786b50d66198c6c68e6f01420a2c14682411bda39a4311861f0c6a16f42bc8e6309d2397c2b584d3172939be02b8e6e9bff35dc8a48d909b1b053406e86af015602bc6fa90d91bfe37ca11ed05501fa0e2c0ca819300ae399c6fc8e37015601e4145823d01421c9c395883f105e1d743a08d8d074239641108e46847b06548ba90d91cf903f61c58895032a064c02b86b105e208f47118e671bf2415405581231c6e396403c828b043a383401981b72156018c387883f0fa21bc48ba8e7d202e11ac73a802907720f1c10c801d1cda16a407e841f080145d63578487091639d474391738b7a188a38ec5e31cf908f61c588950326015c35886b3047a424470c8de5024632448ad91711c2241dc12a8257004a00a40b6846b02de387403d917310821c740408d7b220a384c1d0828520cd45ce394875f01420dec0d45171912a456c648838b1bca048c0c98e192122015c03c828b214d456e01780311af645246ca512d80ae00d421b806499231ac4648423d8d621abc11e909b89121244246905b0c4616f42338e70847b0e2c0c9805721361f4441f870f047a00cc8ad912d1bd9456e11e803321361f4441f870f20aa0e2c02b915b1bce44b6055912ca2cf0a4c71c515ba1361f54417872b00ae017c03c828b22e20284055911f226308846f44dff8bc620d46fd423da1361f54417872b0326015c11e821d1bfe38146f180790516459a11ed09b0faa20bc3959055032638a411e807922e2381211ec19307164154714909b0fae20743a187d5105e1cac3e8883f0e1e0bc40a680dd032a017c35781bf0432086c86c8e5100f6178c72d861f0b7a18948b88ded22b638f4055823d226145c602b828b1bd6459e05580a0a1c7415435a86b70c4a18f42de8e2f1c8237c472f828b015a42f61d082a4a1370bc41c580570d6242f484d8e07037e087410c8e510b52405c2358e4f077210ac1ff4e0780ae017c3588e0b202e11ac70483b9078e134c70383fc9bff4154714821d1bfd426e1c5805703260bc485e909b20aa1ac48b38e312256438c235509b8d62398480b846b1cbe00a41dc84d3213608628b3c079217a0e2c02b86b1051642ac6f9901708d637c4871c3b909a610ac1fe50bda0aa0e2c0a680dd032601ec85e85e31c56379c1498e29043a436e8558dfea17b0bc41c58057217a438c2d490db1cb616f4704821d1c9d396e707821d1cb5438e35782190c4606fc70750bd80f641541c581930d5e438c311807b20aa015c2d490db0b7a397c6f890bd1c5d438e7348dfb1c7242f614590aa871722540a680dd032a064c0c880571b5e36ac6db8dc320aa02ac8b18db100f20a2c05087270e5620fc417870f0faa0e2c17890bd1b7a178c4508dc4a17b015c358901708d636ec01483b9078e08646dc85a9180f107c1ff438b832206546e19163032636dc44a8daf20aa36c41458dab0156015c03c80a10e5a20743db872b105e1f54393883f0e1e22846e286c907160e846da82211b65228602b86af0c4616f42d48dbb085642f244fc56b094522560ca81930322015c450889f1b5636dc6e180ab051e458c44a916701421cac417876f15071acc834820921c636c244ac1910326227c6db828f1b5602ac45086650cb2080c18c814d01ba015c35c86b5076636cc1d088951505227e02f889f180e4586055911f1bd1301e45081950322015c8b0828f15fe29a40918d911bf245246bb807521a21dcc3fe8c06a1a31acc834820920ff438c6f34aff80ae2c843fe87730412005c003907e913f22840ca80570d66) (ReplayFast.packedGroup 6 0x371c1fb83c305060a241488de91bce37ec83b82ad0c3d0f0e02b86af0d6637ac1d58de9015a0f0c6fd86230c3e16a431282a50f1e20bc3b7820b21ba41fa202c2551bcd0f0e2fb86f285eb022407e873d07460bd46e343a3833637b217ac0f901121cf46fc839f07ea1abc35983f710020bd4141828905221e448ac42fb8822105c03342f590020bec17a8923017e015c1e1820b0ee61ff43ec84051cc2122428983a2880b1ac480b846b1cbe0ee4269848d08090f0e35785a90c4616b473443a380ee015c39787010eae02840ac80ad02de45841d1801d0f7a0f041e18829908620a432748019246015c40082090ee61ff43a28d8f024e3992400c6af0d660a0c14482911c7a1e467158e690f2209421fbc3f501121abc359839d05e20fdc1418289052237a46f38dfb20ee1e46155861e8e7b0fd4044860381fa371c17b828f07ef03e402b805f14c20fdc6c7449784ae090a1fbc743103a1dc486843f581123792179c6b10d5e1acc8b7837506fa2e9211ec6b10d5e1acc5758bf907062d62044c23d05e602241fa83f705e2200470b43f787ea08f417980890336388c64889771cd603f46e581230156015c3578d8f16961cf43a18173107e20746bd875d0e5a44140d880a11c2215ac1468e1f106a38921fac2f3033608f40448e2312ee048c05580f900ae4384106806b087e3882106c70f0e2620fc417873d0ec2040424b81b08113066c09180ab00ae0fd4590820d0ec21d8c417881d0e261d043b7872d0f22018c0918057000a040426281230156015c03584170112422c723828921ba134c2d484131c8102260178007000600b405580570d5e0a0c04482a50142082c0b786250c06187c1fb420d87ea048c0558057035205bc106873d0e8620fc40e870f0f161cb43b88063005a000c003802f1b0202263578283053e0a94050820b04ae189430180890c3e362a6c0c08b1afd08360558123035205bc0d88b210d6a1acc357820d05e20e7435c83f5076e066c07e80571b0202fc0b98101092e36247068d95809a022a6c0cddf0ad23772590c6b50d661abc10682f1073a1ae41fa83b7024602ac07e805707021c3c389883f105e1cf43b0878f036206a45908dcf05060a7c12b825922bd2c860b7819b017e05c40b98101092e391c6c48da505060a7c12b905c892f1ac435785330a6e44744b643f5841a0bc40cd8123015603f402b88011ba2396405f83f51c060e04387883f0e7a04042668e5687eb03f46e88077024602ac02b8b371b0238a424b82890142122486c8e508703015c59042f3847a048c05580fd00ae0bcc1c08b9507ea374c71e80bf1b1e2d2c39e816f02e620fc8988d830e1e019457980331c090fd61798381024602ac1478afe87030bcc07c80fd033a08f409180ab00ae372c70c80bf1b1e43545a587411af605bc0b8882f1b2a1ed482e91711c220a2c17cc341070d0bce07c80fd033a14c411e81230156015c1fa8dcb1c3201dc05f82f905e643546bd838102de05c46ca905d04ae45c4708828b068245dc5798dfd006606dc71082430ef61de441788410e261d043af8065020213ac0d8517781fa372c70c8e1106820a2c12b8d951c2e01dc02b86b90d6a1adc3598e13076609dc1728a8705b61e843e288510d661abc5b290671c8a1b2a8b8c25700ae44141358e131bfa0a14019829f00c6456e88a878e870343546bd80fd1b9608f409180ab00ae1acc0d488950ec60e041a0881d1c221e44128910504ae0a7c70950d581fa372c03b823d024602ac02b86b302e606a444a876306822074708872104a2095c0178080912b02fc03b8e6f02ad0fd607e81230156015c35c86b505ee374c726892300ee02fc44a816f031643540d483b30ec21d8c882882f103a38ac37c87130e821cb41448101014213148ad8065003a105c1fa83b9081e397a8adc033044e381244ac2f722b508f635786b3073e08f4178839d112a0bdc86a915aa2d303f46e980bf01f2067409180ab00ae1ac435786b500ca1c3c41f873d020213142bd855ca2b744c407e8dd3017e03e40ce81230156015c35886af22c20194387883f0e7a0404262855d0abe456a8b0c02d005e022c6c1515b81fa374c055805700ca1c4c4178761229606aa491c6b3036606e44915131882e456c73191311cba10d4732515b88763992898c0fd1ba602fc09180ab00ae44c4080873d107e1d748a581ab0abe12a28a5c17102e6367c1208d82a263131473284cf226e397a86ac0fd0d661abc178839d05ee374c05f81230156015c0b7913103561d8441787130e8243540808417098a399426784351cbe397489bc3c5081d44c607e86b30d5e0bc41ce82f71ba602fc07c819d0246015c358855f0aba1314080873d107e1c3c86a8e65082e157c2b784a91cc543560919091815641e602b806a9cdf1ac435787530ea220bc42087410ebe04046c8c1ab19e313142af855c912b0e7c35986af047a0bc41ce8e1906ea0df45c842418096022a11ec123015603e407e8057047a08346e580771b1e1cf43a1883f103a1c3c3968241014222546fe8b218066018a44ac0ab00ae018c016802f1af62bcc0448e1304d644da1c5c02f19e1090635886650cc219643578e4519223894711862303360c6470c916f142e117470e90170b8d083609180ab01fa2e541208dcf041a372459b838b1b99)) (q (ReplayFast.packedGroup 6 0x20fc420882f103a1c3c3a8876f0ff6018c0ae8159041e0e0c0d0854492471894391820b090a12243b58e79107e18d43c590bd1c85231605083a10c37418c15240898e7a1abc17d86230b5217fc0cb83870112015c30d8ded1246399c03b80ab22861c8a39ec6af05f6187c2ff81970d661cf41478283051238ac3048e3c8e7b1abc17d861f0bfe065c3598e1905160a147088e130c130aac12842fb8bfe065c17d838b87160a441498e18871738941478e6885f718242ff8197070e03f402b86b305f638946f08dfb1cd23a1c82d807701421c9c41f870f071638e412a81c11c1e0e040978e848a130abc1d9438b81fa378403b805720b6028439488410ef21d4435883410372090c12b8da720e2056a17dc6090bfe065c1c380fd0d620e2c7118e671bbe0bec71b83410a12122c2478549a1ae39f2284c2fb1c6e06e407e8ddf00ee015c35880a10e521cac420882f0ef21f5412485e31cfa405c2358e7507720f1c2da83f5980e39b217dc0fd1bbe01dc02b86b10d66095401481b3038211ac7068e7d0066122c39180a10b5216d43938e75107e0bea1c5c6090bfe065c02b86b90d621abc35a849107160ecc1fa88c500ee0284395882f0faa14242a48de51c32387470986c90e7915262a486b50d72065c1d986b10d5e1acc0d981b51246095484586c91bce38c439ec3a10a262fe22a4c49100ae01dc050872d103a1fec395882f0ede1c9c41f878b0d6a1ae40cb83b30e4608242da82f10a921b24530873d1be6144c17945498b5212443598e611cbe38ac71e851304aa09440148257082a0a8426286010a912986364873d07422984179473d80ee124435886af17f21cf4530c5131c85231635a86b90bfe065c1d9849101fa1abc3598dcb1ba6371c6e78dcd0d920e8412a88c503661cf21fac6b50d7217fc0cb838b0766124407e807907ea372c6e98dc71b9e06e41d0873c8717124430480fd00ae1ac41c580dd1b96298485c8dcd21be02842f1901708d61cac8868dd707720f1c4178dd50faa301a530c0fd00ae1acc12a9105005206cc6ba8075005e028439187270b5216d441f8dd705f71c3c17d438b892218242ff819700ae1acc03b80a10e4e1cac396883f105e207438787d50ede1fec1fa8509071637946f68df31bce4574364851304aa0e042a4802521a2046c26282f102310e2e248860900ae01dc050872b105e1f541fa85090e5a20743fd8727107e1c3c38d85ff032e1acc57586c914c2144c7188251220a095c1c58d8695d701dc3598e2b04a2441412b838b1b05298630485450ad2298471a4a838b86104a530c0fd0d721ac43579105166e062c4f981a102e60e046bc49778d92144c2b285448a13015c35886b308a211ac01483b9078e09547168e110a1244aa1fac4910c12015c03b80a10e5221043ee87510bfe065c358846707e914262da8c0687eb01dc24886030a12398428985e307e9142635886af0d661b241a085091749180e35886b30c0637b2400c5e3174518262ff8197070e03f435886b3015602b40518dc71bda37e46fd8de91aee441486c8de70c0737cc1a085e30a262e8a2ffc387011203f402b86b31b5236bc6e180770bfe458c3018db104aa00a43048dc50522200439180ad014645946d948018cb2198c2d485b51b76138c20a4609811203f46d483871b861acc3018db11b5e09448b185ff00ee015c35786230c3e16a4304872305060aac6d94723a0da082a301c089070e370c8b18daf0bfe03f46d4807700ae1abc14486031b8a188c30f85a904161dcc3fe872f0142182605680af1b6618d46df4603811236bc14483871b86458c07e8da900ee015c86c8dbd0a26178c6d580ab01421ca442087510fba0fd6230801902ea05621c3c089033236bc2ff80fd1b5201dc0cd8db7051e36ac05586650cb20c6402b86b10cc21abc1c383a1142e0bcc6d983f51b8a188c30f85a90c6a082c2e38dbf0ee6405c3fe8dbd0e5e120405043f58bfe03f46d48077051e02ac02b83f50ee61ff439780a108ba43646de43f5851e42a21c3c089033236bc2ff80fd1b5201dc0cd8db7051e36ac05586650cb20c6402b86b10d5e0e1c10585a90c06188c6d98dc50b6a36ec80b8dbd091602843938729107e210438d877907ea36c41a085e30491180e2ff80fd1b5201dc6d580ab1b6e015c35c86b5052a0ecc49a83f71b8a182439e45ff8d6606cc0dc82551b610e1e02b80890332066c6db80fd1b5236bc6d580ab070e01dc14786650cb20c6435c86af0d6a1dcc3b587fd107e1cbc3c5860322b20ecc15289350c4a17fc30f8dc48c0706640448dab015603f46d480771b5e066c6db828f00ae1dcc3fe872f01421dbc41787b50ef61c8c35886610cb21abc1fa8db103720d041c482490c163714311861f0c6a171c6df9017090236f21fac0fd033236a403b8dab01561acc128910504ae0e2c6b9438780ee0a3c35886af0d662a0c3b9876b0ede1ff441f882f0e5e1e2c3da80a1070e0d046d8825504a200a412b846b053e36f46d9848b090245b217ac6b10916123c8b5408981120fd430182f48f23095c12843c38d5e188c30f85a90c4a0f0c10742f585ea02246f6473d8522015c05680a10e4e1cac41f882f0f161dbc152820b0c4a17e42d490ca87ef0a0c35786230c3e16a4312820b0787404c15242f581120bd41fa80fd0d5e) (q (ReplayFast.packedGroup 6 0x14c40cd82a31cc6048c05f8a2307fe1f443eb883f103a1f843a184a319e20402511c00922d1083604e8089041a399c84c8e58841b10ac04e86af0c3e18d431286230b52015c5158197144602fc1064a2b8d62398c2b584a30fc620bc3ea83ff07720efc5154a23813a022407e819d144342646da4377a22a1f8a106c0570246288204ec08901fa015c357820d1b9e0ddc71e8197033602746f48db31c8e188c50e8123017e16a4720842b091a28862698101201e100a1bbc089041a1ac41bb8a711c922874720848708ce390a1bbc08920aa083471380fd1b9e0d0435886b306ee390480b8e43143a39242f18604943b1abc8b948a185160d0400c801b02ba117c124437781fa022482a90b9041a389c145805701421cac41787d50d6210ac1bb83ff07720efc8a643778d5e16a42d583768e2f144c891420d91420a1435787170112188c2de85a9041a03f482a90b90d6237c421586fb090e42ba37dc0570df5228638b80890d5e188c2de85a9041a03f482a90b900ae0e8c6f38ded1be237e41408197085612346d580a109a6451a38bc20d011202746f687170112415404e8387041a03f485c80570d721abc35a86b31bf60bd4050872b1b8e379c1d9882f06822d945af87d50bc6287238bc20d1bf6015c07e8089041a027482a83871bda42e438b8de70bc60bd4050872b105e1f5450e88a11b8d287617a80570d62181c6f9901708d637c41dc83c707fe107c6f743f580ae1ac473e901708d639d41dc83c707e922861a0820d0112415435c86af0d6e1acc6f5821d1bc609dc12c8a228e2f42e406e8de706821c5c3bc88410e520bd4050473da02e39f238bc6b50d6e1acc123829b0c7a2efa302c50d174517f604490551c5603f485c80570d6200cc0db801d048a0ee42f18a2a841b0224357820d0c3e027438b85fd074229622fec20d01121abc30f809d0d6a1ae41d987170e7a41541c380fd2172015c35886b30c0a17f48a78b5916be419c22e90d91cfd17f607e808920aa42e402b85fc8c0b03f404490552172015c73485fda0ce1abc2fe860518251cf6357861f14b20a6c357861f0112415407e86b30e7a2d7c49a914f042e432a39ec29b0d5e187c04490550d661cf45b285fb1c72096472d473d8d5e187c07e808920aa189c8a747178d6a1ae404486af041a187c04e83b320aa03f435886b30e2e1cf460b8bf716c2303c11f8e391b9a38ac364815502a60e0c71b81991b62048c5a5473da0aa0e848a88e2a8e2f022482a86af041a187c04e83870d6a1ae41d980fd00ae1c5c85c86af0d66430460b8b61181e182c8a78e688e2f0e847348717091644fa38bc0fd0112415485c805720c9083635a86b7041a18f230dd0ef1cee121c73f42a39cce06646db420d841a03f404490552172015c35786230b7a0a8c12b861b0502096412d873d1142066c38b90d90e1e39f441f917522111cf6044873d0332383410e8e5891430a8c30d825b04ae022435786230b7a1c5c30d828101121abc311862501fa415485c80570e1e1c4c41f882f0e4e1e3c05090e3217a121c89f473d824636b410e8db48e2f015c0358063085600b40468d848c37022435786230b7a0834312905500be38dc0cd8199070e38ac6d890bd22b644ca151c0890d5e188c2de820d0c4a03f482a90b900ae43641518e371c5e38c40cd8487070e4192151c08920aa436435786230b7a083431280fd2172015c14087170336186c15183a11bae376424390c08e2f022435786230b7a03f482a90b900ae39d473e848720c90a8e14086b501121ae482a90d90d5e188c2de820d0c4a03f485c80570d621acc1d9861b07420d0486082a316b22d7c3c7878d08ba20bc4208e710e261de42158243000e019a30dc0890d5e188c2de80571cce397c0cc842b1b6e0a84091879300d61ff438b45ff87420d0450e420d81121ac4357909b0c4a1ad435b863d01fa022482a90b900ae08341c380a105f61c9c41f878b217a28821c3d0ab050a38aa17dc0a120ca1c9c41f878b217a38ac12c8e04841b022435786230b7a03f482a90b900ae0bec81a839f041a0a0430d80a0841b022481a839f032e415402b805f1b62434c091820d22650bee04486af032e415435c86b50d660edc1ce82f105f60a0471442fb81fa022482a90b900ae0284393872b107e20bc38787d50e8222840918d8f1ba1022607e80570d5e0e1c2ff819705f6187c312873d0112372c6f28e191c46324403b80ab01421c9c41f878b164242f47094b218112379405580fd1b9601dc39e8057070e388c64880a10e4e20fc3f086af05f6187c31286351c3e248e2b5843d0945022639e86af05f6188c2d4838701fa015c35980891246377c6fc80770156301c6c08e4707420fdc0d981b916413606357861f0c461ac433086590c6a171c7409017090239f2603c0a10e5620bc3b786b30e4643748624b2184aa38da491c73d0d5e0bec31185a901fa015c35886b31246371c055914515d6095401481b308d61c8c03d8dd895d742e46e681b90e45248e39e86af05f6188c2d4861f00ae1ac403b8923080a29843918489091a45aa530c0ad015e37a431a8df4880b1acc0d981b90809248e03b80890e7a1abc17d86230b52187c02b86b10cc2196435980ab0b8e0fcc80b89230366005c00381b904aa44ac244851301421c9c394872b0e5a) (ReplayFast.packedGroup 6 0x436a002c14f013a03f404490552172015c35786b302a2198c002819d041a261c14680a10e4e1cac41f882f0eba1d0412383891b86367c6fc4389848e022482a814f02a203f4002819d041a261c146809d0cc642e435885130bfa405c6f983891b7917f60a780fd0112415485c8df11b760e2609186fe848f03f40449055217202740a7866300ae0544002819d041a261c14680a10e5221043bc86b102de054c1c482471ce90e260a9816f01fa022482a90b9013a053c331805702a200140ce820d130e0a34050872b105e1f5439488410ef21ac42898717202e37cc6de817102e6368c6c38af320ba095c6ee420d813a022407e819d2132053c50e8e4e80d71c4c0354005811202740a7866320aa054407e90b900ae1ac40cb820d06820a2c05085fd0e4e1ca441f88410fc21d443bc83a302ae001400b82430492095c1c48e751d0e405c38e438981fa022482a90b900ae028439787fd103e1cb440e87b70e4e20fc387814f013a194433086af0d6e1acc289841f0d920e241cf82b10436189403385a10c2a17445da46638d62198c50d8e7522ea1cf2331c6af0c3e287431a8e75090a39ca2fec16f011241540a78151032e0834145834101fa42e402b86b101421c9c394872d107e210440e87e10ef21edc1d185fd1cea3a1c123cdf9202e05c40b98e7d1b4a36242f1905d04ae091a2fec20d05160d043588513083e1b241c485fd1be2405c30145fd8d5e1ad435981a30aee2eaa20fc6b110450e8e0a7809d01121abc30f8a1d0c4a18d473a8df1124639ca106c6b11cbe399c80b85131cc1054689585131c6d053e07e808920aa42e402b820d1456053c6f08dcd1af20a34050414f92ee083404490550d621acc0a7815117460e8c0cd8e2b1cd233a42f18e6087471ac40a786b302a22e8c3578ba50eee08341f980fd0cc219640ce89870c0e17045d04151829e1ddc4bb805702a2107c0cd83a307ea36da20fc7771456083407e808920aa42e402b819d130e17f4050828d083e02fc6d845fd94b205463bb8a2b041a05442fe819b083e360a0a7c14f0eee25dc515820d01fa022482a90b900ae364451080a10e860fcc35886590d5e198c274819d19c6261a510c77712ee027407e808920aa42e439488410ea2056405f8a211b6d36460a7877712ee28ac10680fd0112415485c805702aa3644050841f0e87066c715828d1cd1107e044905501fa015c358819d130e0a346f38db11c6e134c2898c171c621d0c235881d07720f1c3eb83fd083e38b26c8c9770d621abc393872b107e20bc3ae874114b214c40cd82a387460a8c0918d91182d2966395882f0e821c9c41f875d0eee027404480fd00ae1abc359819d213237ac52c8d9f824606a484b8d8e94b31ddc3588dc30a2636f42358a59078e36e23bbc9771456083407e808920aa42e402b80f9032e0a8c7158e69051a028439488410fba33a43bb8e6099d303f40449055217228ac02b8977041a39a4715828d01421ac42358a59078e39720a7c153029e17f40cd820d0bfa261c0cb83f30112415435886590d5e198c2748d8319c70a346d88e3709a6338c3068ce89b0717f40cb809d0112426451580fd20aa42e402b80a10e5620bc3a08deb1b6a305c2698e588bfb05bc4bb8a2b041a027407e808920aa42e402b8e2b1cd237b4146817102e602846cf8d830e522bcc82e88411c0a095c37a87790bf9377607e808920aa42e41218247036e383c70685e31c0d36a60508727107e1c3c0334d79841a03f43588c1308d629641e38dd49923379c0b88d96892f06dc24b4c1780ae048c080497781fa022482a90b91456015c1068b2101421cb440e87fb0e5620bc3a08727107e1d7486c8c13182e38e47188de7169625dc044905502de05c41208d96982f083486c8c1301fa022482a90b91456015c59080a10e5221043bc83411922090c12b8c169923083407e808920aa42e4515805716420284393883f0e1e001c2158066982f083486c8c13068210ac07e808920aa42e45158057041a2c84050872910821d44393883f0e1e027410d8067000a00bc01981571bc642c46bc4c138112415407e8c0781ba437c6f04b618bc611824bbc89512ee38da44ac0fd011241546e6805711292d2e04490551bce03f46e680570d7235f40c5817313e638dc44ac1991b62048c6c7889506ea06a24f9c6b10d5e1b2428989f296430a2c8b34a598e4e20fc3878057006a107c0334a2b841a0fcc37dd0d90c350fd60918894841b027435886af0c3e18d410684870906119c73c420d841a1abc31185a901fa022482a80570d6210ac1fa86fb07fe0ee41df846b1be51bee85c87d5105e1cac050828b1bcd0fd602b808920aa03f485c86af0c4616a4106842b1456187c31286b114b21bec251855f07ea1f543eb882f103a1cac3a180a10516373471b81990aba36c42628123017e04021fac0570d621abc20183ff098a0efc2ae83f48df710ac106809d0d5e187c31a86230b5203f4044905521721bea52cc0570112415407e90b90d5e188c2d4820d085628ac04e861f0c6a189444f86fb9c660a2c37d4a2b8d621f8c3f3882f0f721f5439883ff01420ee41df828b08d638c2511c56b1ff9083604e808901fa08346e990991ba108361068ded013a02243e8d0991bd50836215809d0d5e187c31a86250c4616a402b86b1041a))))) (q (q (q (ReplayFast.packedGroup 6 0x1cc618c8dbd05ee2b7459f8b4506820de42fd8e3115e21cc45a041a185ee06841a08db088ab1acc4bb834108a9115e0028d5b0682115a4d3c6af134e446430385f9169d2c260028d6f0916356402d8b76934f1ac45968b3f08b62c224cbc6af0d66269c4ca8379132d207e32c86610b96001435886af1ab235bc6b28ffb103e35b22fec5fd0e3d2dde0028d591ad2355c6a6828f007211c40548085a1f202125b0c22d1b692d2e5a58d6083431acc17b8dbb1b8a261c0d04457800a1acc6ac8d5108ae35ba4bbc6b10cc2196471785cb12ee14345964b4b845a3932568c45b15a12d1e0b98d8a95e73a1c35a857915e63a0a590c5e30c062efa57fc50d0fa12bce35886b306821f745ce856b1bf52b8e116831094e302cc3914a619cf202cc6f94a59800a35540598d689247248c14582891c31248e4918e2a94570bc4002823d1ff608b47288a218a2639620aec243002e06e40ae8e1d0a26388a39cc81d0e7128261d081a8930f261c6e24a059c86389c2f18e4893e712943224387a1560e1c71349878bc636c24bbce390b6a3842491c28f1c212286844870e85e70e845ac423d85e608f244ac3a10479213e5388e48906b189c689482384a238aa40fc6c90b6a3432400c6b10d5e344c68786071a151f7635886af0d660d043648ba48fa31ac43598e751c6e3a1c80b8341100239f23dbcb4703611dfe35886af0d662e945ce853717251dde57180a08e870a24834473d8d5e20d2398c2ad04a11c760b989f28e2f21043ee45498d62121424085488e27015c0508727107e1c3c03380070e451bee70891051af5198e05090c702011856358846a8c07189435786b31786180435990f51771125e23886af0d662df45c0860716f5115e17b84558bc62b7a20fc43109410fd61b986b90d6a1acc7208df107660e845af43a3874226d21c4c1b30e450bd617b8afe85470a8c0048e2e85470fcc24380091c61091e142828f1c2508362d58bb6834316d45db415b930e39a20a7c6af141228142fc8a0081fb39fc33086590d5e1acc2e59113177902766c3827b0113096c2ff40098cc2196435790552271001635780fd000a02b405780091b9e376c86c8835182501ae71b85130709002600280ad015602246f487d1000a02ac86c8df3011241546f380091bf6178c35886b31bda01ac1a08ba308ae2df2035c005015643646f9808920aa379c0048dfb0bc602b46f4809501fa42e46f68603068237e40cc8dab017e01ac10d8de280d7015c01981b70efe0922004c00501561abc530861e800b022407e86b1029e00146eb9017143a304a002c005029e03f404490552172015c35886af0d6606840cd8199054601ac0048615202e02740ad875110821ca4050873d213e0d045d28ba307ea182c6fd415b82b2056c05f83411b6d0276044814f03360a8c07e90552172015c24b87130141002603581a1033600140a786b10d5e1acc0b7820d00121bec80b909f06822e945d1860b083e11545bb400982de08340358089029e06840cd82a30332001404e80fd20aa42e402b86b101421c9c394883f10821c3c3a887790fba0bd41239017071202fc0ae83411bda3984898812316c2002403243899b6e36f44508b60848f397c1a08388841b01ac044814f0342066c151819920aa125c123406b8112053c0d0819b0546066482a8a1d1c5e185472f834100d506860449055034208340a782a3130e0a3404e90991c5106861068089013a053c331800501fa415485c80570142068484c8197130e03f404490552172015c050872910821f7400286b107461c5c80b871d003202fc5b08dbc8e3b1c5c1d18deb0d62405c07e808920aa42e402b80a10e5620bc3a0872910821f74393883f0e1e00146da8c170246131438e8b611ca11c7602b83b90012103c20b80648e2f053c72743a38112415471441a18e5a20743fd872910821f743bc875121721ac40ce81a102b6056400c83a30682397c734901716c239821d1c72d103a1fec7158de71c6e38e436485450ad238d20d0c16f03420bd41d1914b1bd90e8e35886af0d660d041c48ba51746405c364871c85eb37ec7348da70682095c0ae80170485068635886af1c56379c6488e371c721b242a281a303422fe4427896c841b022404e814f0cc603f482a90b900ae0e8c10687e7032e1ee41518731014105567438513083d00160a780890d6200140cd81990a4e0a8c0aa87170c2a405c50e909f06821cf41fa82f48e7b37142458dbc87eb015c1fa46158332066c0a780fd0112415485c80571be236ec30a80bf024639ba38bd0551c5e287424b42a385460a2c1468e5f143a39a2151d0551c5638bc50e8b2082ab149c00281990336053c07e808920aa42e402b86b101421ca442087510ef2185480b8a1d0e2605540ab8017017e092485d8dc482ab001429387130e5620bc3a08727107e1d740cd85310d621abc0aa834105451c4e395882f0e821c9c41f875d0336022482a8e2b112a379a30acdbb1c5e397c05f8ffe85eb0bd46fd45fd905e1be224bd12b091638e2035c14f013a03f404490552172015c357861f143a18d46f88dbb1c5e39cc21e812307121dec417806a871305bc6f8817102e636846c28af320ba125c704424781fa022482a90b900ae0284395882f0e821c9c41f875d029e0274715912b1bce36c471c8b4b15e6) (ReplayFast.packedGroup 6 0x3f41d986650cb21abc311861f00d6066418c823d0b52091c03b86b70d6609ec0c5814f068205540ab8de5011235ea0abc05b21ba06e402d87730ede1ff4417872f0ef60924121845d04b643fc05041558cca196418c86b31c2637a48ac86091afd053e1238e271c22379c6d8805b074202c417b83c280d71ad435c80fd07661adc0aa8157029e0d04322806b05e6388c28981a0829f1ad435c80fd07663844035814e813b38c472186b90d6e1acc04e42f986820e845af8b5908b62d520aec72d014101ae02d86b50d7203f41d9824700ee1acc0aa815700d60d0417981a10a2637e41d080b116be1174050872910821d443bc815d04b238341158e588343010c35a86b90766194435886650cc2196435b86b302a208f45ac8319074204f47f7822b0b4a37bc0d08de285e7010c32886b10cca198432c86b70d66391c2898151047a0c6409e8fef045638fc2d28e010343165c5cf406b80861ad435c83b3048e01dc33286591c4e379c71b806b01622254244815101420bc418c872b027a20bc039876f088a44d20abc6b90d6e1acc13d818b02ae0d040d082f30a2637e40448d8885e71ac43598b59143e0e8412d8d7683431ac43598de91afe391c0b98513135d055e3588e271afa379c71b81730742144c4de4155800a1ac43598d5b1aba35547fd834105e5054635c86650cb21ad418883af0479053e35a85790d62389c6f38e371c660e84289856b17e503f635980fd1ba637646e5807b00b60a3c0a78c071bc22cdc8828251091637246ba82570072054404280a51b8d05460028d5308ea11c46ea8ddb088e0aac255414f9b960a3c02d8dd900f61abc359873d0c46376c2d4848102a2441412a8d750366053a0a8cdd90e7a376c24086af0c4616a46e581510166371a0a8c28f00b62baa07ec0fd0341053e054872281fb03f40028d67045a394207ec157071603f435c86650cc21964359815106320be459b910504aa062c014814f02aa01dc00286b11ab235446b78d551aae353402d82f7091600e40b980a5134643ec22d899e829f1acc17c8255004a008412882570d7244140c58b370472199432c81510632055c03b86510cc21ad435b8b090c76170c2d086a508ae269c0a7897705ee387c24b86fa829f1ae40c58383029e054c6b8823d123603ba22bc6b50d6e18ec7418d8b08e2322217cc6650cb2054418c8157071603f435c86510cc21ad4359845705f211142a48043045201cc2e1811b045a3fc417383b1004e051407a816f1c520d0438e85e322a91c767128dc500b6455a2a4c6650cb20c6422b86b90d6a1acc0c5854906821c742f18a17103e2d7a38ec6b31c4a37ec6c58dc505ee18260b989948a931ac47088d7d1b62379c17b81730a1a267a17cc6610cb21ad435b86b30c76170c17c8341164238946e282f708a90be671c8e110b5a1dfa0aac5c31fe105460ab80fd07e61acc0cc8151041a111487982f90042010c12a815485f3198432c8073021e2a0a0aac6b10d660be41a081550fa21f744d78b471bf50556359851302aa37e46c485e302e626ca17cce391afa379c38e8e36841b001435c8d6f1ff635b46aa87dd1ab644140c5871d1a9905460cc815701fa0fcc35c86b5041a0be40a89105031608b41d88a2b0e6105460a88aff0a261f7457942f98cca1964571420d8d6a15e400286b10d5e35bc7fd8d6d1ad23554364856b1a01055e07e80770d5e1cf4311861f0b5218941068e1d00b60a3c2a48dbd017e0bdc3048341037208443b9876f0ffa20bc6f987450eae1ed407f8157033e0be2304c6b30c1238c22a4ce7907e606646f98a611cfa15240508727107e1f8444f84391cf50836357861f0d6618241064731847a11540a98996841b199432c820d06321abc31185a90c3e1cf403b89230e621dfc1a0899b1b5e387c6f28059017e120405980a10e5221043a8815702de0aac047499b800a115417b8b611aa11dfe03b8e331bce38446d8848101661dde02d82f70eed1cc635c86b303161dfc1a0845512ee0bdc70f8de50e6235ea4bbc6b31b5636fc3988d728eff38cc6f38e111afa36c4238817305ee266a106c6af0c3e1acc30481990e7a03f41f98077124608340a883410bfa25dc71181b90efd25de35c86b50a2608f440fc22d07611dfe02d81990d5e188c2d4873d1b0237e45388e8082a31ad42bc86b10d5e1acc7198de702a238dc2b58b291a020e0c5ce473182e611c44d545fd8d6a15e400286b10d663fec6b68d691aaa15ac5ce44558d621acc56f8ad115ad08360cc873d0d6a15e43328659022e0c4411680051ff635b46ad83410efd03f607e81a1800a2d2a07ec659227619842e586650d5e1acc0d08e1d1cfe444c398913b1cfe444c32c86610b961ae435886af033239f436480fd1a1a0d040a98e31140244140c541a1a2760e2c32c86610b96186c87280770d721994359881f063225dc0d08239166e441412882550316095c0d9820d08aa386c6d78de50df637f41df80bf02e600e4052801d0bfa020222ac2f71b7636ac6b985b5014a1c8a106c20d221e16b4106c6b10d662b7459681531341068632c86610b961acc22a81a11c3638441a085e3041925de32c86610b961ae435886b31c4a371473b82f70b5e2b74596914f02a644140c589a0903f196489d86b90cca1ad40cc881f045a0c441d88a210479)) (q (ReplayFast.packedGroup 6 0x47407f409d800a027411082231abd055e01e801c82ab00146af409d800a02745a5415182a208f204ec06b0322199432c8319013a08b435c86b5076201ac0c886650cb20c64728823d0322053406e815188b636d40a882f71c2d05460aa8ae681fb016402d8dae813b053406e8191000a1ac43578d591ace35546a8805b051e01ec17b809d1ade122c2f18d5b20ee2cdc88282571aae35340528039010a116c0ca8b310d9235b204ec07b00b60014359873d1ad2296424080a10e5620bc3b7809d042206cc0dc82551ab502763578d8c80d70014035809d1aa608946e8409d813a01ac0028d61044a393204ec6b50d7203f41d9806b20aa00140a88d671be6027402190550d721adc17941518d6a1ae407e83b300d61adc0ab820b02a20834222863d0955083603580fd0d6a1ae41d98157041609241a0820d20aa0e1c35b861b05460bce10f90a485470d0482a90b90cc21964112821f0b820a8c1c486b90d6e09ec3598e491bf6446c2ff42498d6a1ae41d99055070e42e435b8e271c72379c24580b10742087c31e862711820bea0a8c20b00d603f435a86b90766055c82a86b705e60d04106821f04ee09240468150849312042458e8282a301ac82a80fd0d6a1ae41d9820b05e60d0435886b302a222ac456845b1145054635c806b20aa03f435a83b302ae087c32882250cb21a9c10582f306820e1c85c838b0492085c0a8862b1ca50e2e33086510d6e168422b83898492178c30142f38d6a1adc32086b11c4e38e46f38e33074218a42868bf6841701ac07e86b50d720ecc0ab9055070e42e435786b7143a187c311862504160d041068217044a087c11e827705460bcc046824984920be46f480a71aed0be605880a51afd0bce243845d07e90a8e02e8e4e84930284393883f0e3609246f48e011afe05cc01c825d0101092688d9064841b1ac43598045008643c46b889af1366116c4d5420b9c4e379c1518e2f016201744624157a0aa001435886b31ab6357417c8d5481fb01ac002820b00d600140ab80fd00d6088c106424388161392106d055000a1ac43598d6f1ab6178c1a0860481fb01ac002820b00d61abc07e86230b52187c3128a1d0e7a415485c86b1041a38c473c8a611ce20a2c02e848308460284393872b107e20bc3f087d5094633c4201420d80d61abc31185a9143a1cf482a90b9044600146ad8a591ad23594145848100ba0efc21190ea81fb01ac00280fd0417088c6b040fd80d6001407e81578446359a07ec06b01fa088c10640fd80d6415439e8223000a356c1a085fc80d701ac6e5805b1bb201ec07e8dd3048e373c06e86b90d6a1acc1d98dc7074202c40ab8c071bc2122c0508727107e1e2c83390bd04ae17e41c4825282af02c46e983a11b96016c06e815708ba225417883c282af01ec105862502ad082e058805b118906860248fee80d701ac07e8e61034214340ad8e3d0cc2196435a86b70c7a170c31388008343393471e8ded01623864141805b000a358435786b3045638140da81570c4a188c2d4820b0ed620fc3c582a104ae096441141578d5e187a0aac6af08aa0de45864153882e128a044cb2d165e1734595406b80d603f412380770d72199432c86af0d6a1acc1d980891c3a390c73f8df300b60e8405881531cfa066418c8dbd126a0bdc5668af90682182c2fd8e310f224302044c0fd01120664332865906321ad435c83b302a905463598a0520764552044c6b50d7203f41d9806b000a05446ae8e131bd2213c7248e4700b602220a9cdf31cfe01dc35886af0d66286c36480a117f22d943938153107e1d740d785691cf50556286823c82a31ad435c80fd076601ac358815502ae0e840a88e251c8a388c28988b90111055e35a86b10d5e1adc6fd8df90a261b2431e883482a31ad435c83b30d621abc1d081510a1a2fd45fc85fb21922fda0a8c0b100b6091c03b8e871436144c0508151112a1cac178882f0ede08ac10481b51c1d055600286b10d5e35bc6aa8ffb1ada0e843648bf8829f016c10541038d721adc359908d04a1022612380770d62199432c86af0a261b240a8823d17f20c6409e896d034e06942a280a114da1fea035c06b0d6609540d980fd0206022470e41038d6a03f435b806b0d66094412a81b30052095c33086590d5e188c30f814f0332040c0aa86450b8e11147f68553095105560028d591aaa447c02d83a107ed040e2d481b30052008412380050cc2196435a86b71aba384c6d9915900b602fc10886450b8e1dcc2228fed0ffa01cc26287450236040a0a7c6b50d720ecc0148021048e01dc33086590d6e06740aa814f0c8a171c2228fed021e01ca0a7c0051ada12240a741558052001433086590d6a1adc6ae8e470a2619142e3823d022e3fb20a7c0051ab2355488f805b0742419a035c0fd00d6387471881b90113016c7218df3074202c41fb406b8d5e187c31286230b5203f412380770d72199433086590d6a1adc35983b300d6066418c823d0112053c1a08155008619142e3844500e6046c0ab81a11bca442c6d783a1217a01645af879308ba41aa0d0c34100ee016c0dc90dd0ee61dbc3fe882f0e5e1dec124824308ba095c05090f7016205bc8ab8daa82af091c7098db322b2016c86e90811b1d055600286b31ab235746aa8d5107420bdc566414f8332053a044c6b50d72) (q (ReplayFast.packedGroup 6 0x14fc30586ca932b0e0c82749878672128a4bbc0e905d125b60f682e6926b1b9c36240f789761152078c0f7003e03c2491c5fb0d99246e1e68410918b15dc0cd83b091831b8c36243f18bde19121f3c3e700460fc245ec3c707d122e6814865b092d0d1e1bc8346915b07ec17648ab89ee1a8a451c6eb055e18f244fc36503ea0bba44ac6e90d89213e038814a908f1ba4252857a90870ad41be83009083199c24b83c300aa0f241f4483f86ca1b1241bc2c305d520d61b282e8905f19443c0482d8bf617a2413c16708a9209636186bf0c75208e37582af076d207e41986a2903b162c2c4802a90370d84362481795320e9a408c29b04c5203e15b8348900f01ec03c87fc90030aa41d747ff8fde1a8a3fec5810bd51f6602d87d921d241cc8768013029d122e03d848b0da51fee1ff88a100cd1fde0bd80808feb12ec1fa477981021de40d547f385ee03fa3f6c4bb0a960fd23f3c3c509ba103a3efc04f011916de2db85bb0cd91f762a885728fab0f441e7866c8fa30db417347cf809e1f263a083e884e309c404647c58a6606aa3e1c65b070d1ee616182e68f6b1a5436f855108ad1ece6e080828f4f169c38583008f4318d425546378c7218dc3624793809a1e46137808c8f1305bc06e478781de03dc06482e68f0715bc250477f87760ff23bec05507d11de6888875e8ee71b5438f476fa22e06aa3b5c06b02b11da615b83428ec711e4041475b85b21e643de83a48eaf15bc0d5401d8202403400e4755878a0fa21f5c02907d51d4636990848e9f165c0ef474d81ca0794015474b81be1ce400e45498776421a13cc69508b909d613c86c304e9033e01280cf05d208022a2c549210215121f6c3c507d91d1636a80de8e871ab41d3474187960f24336473d8db6400239bc6df0d2a154422e473585fe1cc63d187968e5f1b8c801472d80a203ca18bc1230a890c3e187865f062d1cae87383fe8e47016c3914729808a03ca381c05d0e05138627084e2883f02bc20f4727850a42f238ec0751bed019e02b806680c7015c031406980ae01a2032c05700c9082602d8208848b01e4122415980ee0562200c05d08010ffe02e83fe810301d404043fd80ba0ff2201c05d0805084602d8210841f016c107410780b2041a080c0590201041602c8104810701d4041446180f6118207ec66f01f91c0641b874c8dfb20dc3f646fb906e1e9a37cc8370e951bd641b88068de3210c3ef46d990861e0a2d1c82f0b451b5e41787688dab20bc39b46d3907e44222cfc83f0b3d1ad641f881a8d5b1f143e146ab8f8a1eca354c7c50f411a9e3e287888d4b1f143ad4659904a205a2d2c8470b49194642388108c9f1ee440746418f721ffa314c7b90fe9186e3dc87e68c131ee43e74605903a1fea301c81d0fe517fe40e87628b4321042d045fd90821f222d3c82d0c9d1696413864e8a5f1fdc297401d8dfa00722d1c6f90039168637a801c8b3f1bc400e454980b61d0a2a2c0bf01ff016407f4521809e022a28fc68d2051147635786d48a3719bc35645198cde4012251c66f200d125e33885a085d719cc17542ed8ce60bb222fc6af0db10d56359835488bb1abc36944578d5e1b5a22ac6b10a351016358851c87ef1ac428f43f58d6214621e1c6710b3d0ed633885a6875b19c42d1438b8ce21692174c67305d10bbe33982ee85cf19cc17343898cde1aaa1c3c66f0d510d6e359835a86af1acc1ab43538d660d4a17dc6b10a410be6346903e85e719cc80542a3879a103a002c0051ad509260028d62848f00146ae423d800a356a106c0051a99082e0028d6083671b7c3624157825e06aa0aac71110821cd406f415184ca1e74081c8250f0d03f634786a481bb010c04540a18efa1d5204ec3b50d7e0eb2035c83f0e9d00e601c8e5100723934035809d0072055403d814d0cca19640c8831301ba1ad435c83af047a11740509055043e0e1c07e83871c7637ac02c80b1074242d483340fd80f606446d58db304920e8410640a180d605343328659032200e418980dd0d6a027435c83af02a100e6035809d007200146b382251c3a08ac70581b51cc2091c0c88dbd00b20bdc104876b107e1e2c33286590632390c0a680dd0d721ad435983b31be602c41d08acd053e08fc12b91248073082c112822b007102162e682a08073064407e807b0d5e00e470c8ded1c7a381414180b1036a065473391430e4616a42d6862302b500e635a86b90766064407e86650cb20c64105807b029a0374123823d08ba117c22d8249007237a46f28de305ee101486887730ffa1cbc38080a1014e37fc05c81568073091c0c880fd007245240d980b107420284833872704ae20fc83b90f70eba05bc151403985f2040c01c83a12236419a01ccd7f1c02389c12e803901090a8e0d4811d1b2609646cb41b381fa384c6cc8e0122b206d484181b2849306446d58db31b5a02c41d0906704ae096483b8db0841701ec0a680dd0322001435c86650cb21ad46b08d5d1aa20a1402c83b3223e355410583a120ee415412b831920ce117444a420da0aa017445e8dbb143a261a105c07b032200146ae911f1aa2355402c83a10416353c05c811d032a35b424480a10e4e1cac41f882f0eba1d040d880ff02020bc4299823c841700146ad8d5d0d721ac435b91491a9a09ec12d8a27032a141c6b641b38172) (ReplayFast.packedGroup 6 0x12942b94e498a5614b46378e390ce231c42ee82ab1c8f27cc60d4e45852a09da721c2170b8d39061558e2c9bff0df46ff459187aa164271fc7a305fd38f611b80dd04fd38ee0a680f69c731ba440d416b898605ac22a4e37872e1a5c22b4e358d321702719c3cd08c938c62248049089d38be0b3845507a611923a1c74310a138b60f882769c5719dc33f8d289c530d640c983529c4f0ad4822481b8d66206a2e5c68d0b9517262e486a29c4b17642ed8c629c471ebc3ffc6770ffd205e1ba88169c430df440b4e1f804e008c0794e1d8cde1b943624e1b8cce170270cc4bd0055384e80a86a29c230aac13f4e0f8d060df43664e0d842e1712705c15f0315382634c84de9c0f40bc3b44e0587aa0f1c1e14e03897e00aa700c6670cb6137a6ffc79b205937e66fc8cd49bfb1a3c26f4dfb8d1a17026fcc601199937de81182dc9beb2a441be8a789be717ec3038cce9be313b427b8c2a8b9317244194def80560b4c6f6c4bf0cd9230633788c09bd71ba42bc49358cde24d2407c80f205e454a6f4c5f919a5211642286a28bdb160c30385ec9aff35fc7ed4de78cb221343664de59fc63f6a6f1cf371e7a1b2479d4de18c022b424d1c0591345377e0f883b49bbb01c40a14ddb8d16115a6ecc0c701e9375e27689509bab0e0c8a08dd397821b324cac68313291de605287788e9b07cc3a640cf818a033a2b3c05b0acd055e05581568a8f12142a34177817605da6cbc05b1b2d2bae2478aea94db173c536476381521d8a586c6df16191fde01b87f693e71ba44f9472781621c9a38ec02f0e3925de1b689769b2700dc6c94dcd86fa40e244fc32d113d11ae03b807b1bb201e48938dcc82db1ac4359816d004e11ac0c980389b770b146dd4b318dca2cc24d0c0e913412fe636e8bf89ba314b446b4dcb84da372c04641c3838601341004dcf88ce119401483d3104e094a6e5c021049d37263618dc782ce371622a866b2021370e03b8079101d37060ec82649b7f0b2c1884dbd8676400a6ddc35f06a536e633485c69af3048c6bc4db7a0fa01923fdc2c506be0d52381c7fb0e0536d634a84bb0aae137a6d9c55701ed36c636f84569b5f014407a46858d0a19ec3408d4298bf176c2ea85df1a5106f6760842b037931462e685db0bb2317a530cc5714c231426d6c045018a04e40774dab8b1e00aa0e3c1c7049d0f7e020842f0b2e0f7a6c1c36f0dd2360a0dfc1bf043113be27784f5197d342e2da8d0a8e1b1c343654da78eda053a6d2c17d0355368e05886629b431b743624d9f89a604021d4c29b0751366611384969b2705ec6c94d9780f206e42d04d93814a020a6c8c69d063105de01b817701bd363e36a87529aeb00dc0528d74972b0bdc5ca46418a8619043a34d8d847e3f5a6c5c60106fa2b426c4c67b0d45361e0dc87229b0b0a2487e4d838be21b126c0c16705960d526bfc8330f3240b20dec43d087e3f4a0ddc1bd037616926bec587092d35ee333865b09c935e614782f49aef1bac60345c98f320b722e2c5c90cb617126bac17b0ee535ce6b98f5702ee3bea6b9c17b02e23bd26b8c1231e3135be33b86ca9adb0bdc14789a29ad70de48254d699ad23a4c74481731d2135a66b48e8d02ee3a8a6b4c17b02e23a2a3b9c0830ee6037a6b3c79b04751fee00d80070ff535962f783c29ac717cc362475b856a1d6a6b0d15b0541357e1b983188db71a2c36d4d5d9d66049474e4d5b823a3a726accd59024604a478a4d599e3a047c7a14107842242040834d5786fa40e46aac3a51aa71ab44284d5186c6353e0b381889a9b161c2e34d1385061c8a381c703029d343e1dd841b07f934360da8d0b8522053a678c04300e5190e28a90168c7f18fc35e8642995f338c65786750976154467880f69a030f542324cf18aa233a60c884e299c732c42928c76995f19ec6514c91829a11442024c5d86420ec262ac14d0689304e55b89e101b2255a603c6b306ba1b125fcc6170d2611725fbc69d0cd92fd620a844c97e71a44194838697871a7427149a1863e26825aac69707262d525dfc6c320bd2ede2c383c29757125c1e1805511792e9634e84de974717e42c185e497430f8c1f2802a973b0df41d34b818d1a07325bec1ed05dd1476349851c96f70d941734b778706266a5b0c5ef0d892d7e15a80d905b5090e34c824296b320cc3cc915290571a244154b558dc2115a5a5c6590f612cfe33e8b3e968f1eb43d24b41a04e212a59bcb3706012cfe18086a3166f1c2c41e483f8ce620fa598c68f070d2ca6380884a96430a543164b0d8aa215da584c68f039b1b9c1c341cb839607343364aff8cda07348084af3811a0dbc0454aeb8b6a100a573c0bf0cc52b8e07b846a8acf0a3c87645478ace151a56fc26901192b4633f86cc95071ef43df87990fde3f62538c04700e529b62ee85d918b929862e985d70b9e3152422c8451061296625d8826945716042cc4a2788e211b476c4a21995e149463a4817902e3f6a280cee1024e3b1a182c5010c521c6217ec2fd0c920c1250fc5b51dd528762de82188db71b6c8144a1b807e037a0aac43502aa019250bc0b9017e3b22502c5a10e21198e02c866294031a3c4dec6e5205126ce2c6869b0cd926be24785ab07fd269e85682a09347433c08249a185860db4174499f8bce0dcc11c8352933708fc2fd8f96932f)))) (q (q (ReplayFast.packedGroup 6 0x1fae16d87eb09ad432e0ae86050a85432614d8d549e6f0d8c0128f36a18f14f46e650c5856a1a2438050c1829a06225c0c339170142f619a8388a17714d429b8ce4a173373481886f494fb1a043418a7c82a307640a84de79bce42d62c085e69a5b0764696826495ff1acc57f8e80a163059c1b18785104d373e0b383631b9d0cae19583868e931e643a450af856208c209dc13b031142b62948c70a1570cd439e50a98bea1b12852c189213f062c02580f2a137059c6e7d0110f0a373c2024fe59fca1a8a27cc4f9187142661629097866625da846c32f12ed422e0fa83aca10b03b40ff82eca107404c027818ca0ff0d8c637834d82ce1e141a6507397420f0a838c5fb1c1d41b61948388a0d71f542e3506987ca0eb2833c299052e0572831c5291555417682e8cbea0bf17ec34186caa0bb14a463c505b88ca0fda1a6c167069a1012827c4bb1bed31d62948c74a08b08e42f34e358b0e38d281fc2150b8d40ee35e83b4a06b161c1d64e35881638d2812c69b204940be2f78d7ca04f17bc1da50258816171a80ac3370295404e046818ca01f008401483e8a01701241185007983614a4617500583ee0ed2800c4f7197105460a882d89fff148c6164ffd998213dc61d4ffb8f46080c7f7c2b50cfa0bfa6f8cdf117c53f2e55f8ab509ee2a7a6f8c4f7179513ae7e58df109d53f660c4819102893f2e64d8cbf09e230ba7cbc40f0b8913ae65284eb18713dce33b867d0cf22d127b7c58b03ce0e2a7abc5830bf2179a7a4c61f0b813cf6010808c9e770b441aa494389f613b427b89429e6f058c7404f1d9e3a13d427e8c3c9e3b2514278896285a30b44169802a9e2b0a6c1d24efb83ee0eb277ac0df20f606aa6d0c6710bde3682775c3c708c93b0633b90469d4717ec6b74e059c0a11924cfc5830c0e267c5684e9d8d36085c2c385c29d2317bc4604e8d9aaa1b32745c53d1add37de20785c68f0b066c812426386c61e143df83a506e60d4c0c7823900fa098a696cdf70f093186165839706a91fae3cc87ea98a731842ec85df18a5318669685dd18c13a1e2fb863c9d0b17c440d4e838a52308a6ffc37d0581321606c819f1bfd31fe63f85250a46321263fccff0a5231fa677c53d0a6a33ba740c24f202132062918529190139fe15a90469cfb10e421984271f9539ee2c581e7092d39e62f78bb69cef1a6433649f7842a163c0e749d79cee275c29489f69cef14b42958c849ceb0df47ed8e21106215947f0903893f327e4643cbd90a5a26fa4fcc5290a5626da4ecc9d9190e14b44fc49d98a5214ac4ec4aad931a2ab42968990931b14a4295898c9c0b17bc7024e738c0e0d3c8378ad09ce314944e74e6f960e14945884ca99952148c29389de995332a429589dc88d317bc2344e6d97c214945eb4e65995a14946394e63996a394e2928c7a9c9f32ac71cc52518e11d6e1be875a9c37386c26f4dc98a4a31e2637cdc90a4a148c6374ddb98e614a465c4dc998da14a46544dbf956626162928aaa903f0d3c837880884c3098423344699c0a11a2404c6070cfe1b2a360c2b51052207a1e9c2171b7d098613086bd0d8217c42f7880917f20f4c6e4898513c2278c2e789e8930b393c729480984c217c46e48e491bb609842f88dc91c7227ac22885ef13c217c44c281d90b02273c29489df1cca271c1ed85991006202432886a9069e179437a89e30bee398c4ce4e6989a63b8a71cc2611cd238e2727c52d1c9e301a735c4a50c7d393e2ee8c1b1c9e38e26edc2610be23724345caab0a5a263a1e9c6b30d16376c2328d0107a611541a8866c9cd31af42bb4e678a6e1b2a6e4cdcf1b91399635e8e4e9cc738cc7064e61856a1a1c2d24e47855e0eba721cd551c1d38be25d8ba49c4f161c34d8e429bd707644f2ce271fb524d63718bf286971a6420584de84c338bc22882610dba2fe471b834d1cc20d2c4c289e513c626744f0898f03b2160c37a879d0cb217942e785f713d21a2c22e434b9c5e09841a68e61126a392436e8e3708a237ac603852d0b0228d4583834b18f137ae5fc8c070a5a173c6394c078a5a31c249ac52d15550d2e0ec82b50d160d2c16c434d9b9e1a9a1a5c79d0cb211742fb85e484c3398413086a7180e273c29489df0d6627841a5835d126a27a42ee89c7055e27ca1a5ce2f04c21a9c6038985131e27840ec89cf0a52277c4f58e330d6626e46f589e90cde2304232802900460f4c1ea82011bfa11544ed834b069a19b43488e63133937ae2ee8deb138d301e7308e2f04c238e4374852d18f62aac51a86a71c661acc63881d91c8e31e433788c1180e3944232802900460f4c1ea82011bfa1154635834b069a19b43488b071cc706441be8f491ee6134c7b74e4798e2177460d8deb894a37aa6e3c1d90deb0ad416c46a786c6371a1a7c5830c0e1792130ce2f08a208e4730834f04c2398c6e789e5130a273c4f081d90ffa205440c86f50d4e28ac23e826484c305bc2968e391c9228d45558c7118f21ff40ec88190d4e09842ee82951c8d195632a86c49cc738bc6e7898e9b7f1a6c6df434f8d6611941e988c1069e1152730ce0508c9396e71c89cf0a52277a71cc52b0a5a31ba717ce2f0d660d844608e391cb327a4729c52d18f139465eb852d1371392663a852d13c938e672489cf0a52277c3748e390ce227842ee89c71c9f) (ReplayFast.packedGroup 6 0x61a492c93712fa249448e9181847e203a8b7c3c700553d1e8b78b869ae33a847908d711d313aa605c81009d43047c75081291e8d047e08e811f1d51178e2f18244a2ff00a40c986158c2a00e28becb1309ee2bf23cdc79b05b145ee3d688290a220d120f5c36d03d545a68b48a7290871a0c4215179978e0dd45a8517789ce13aa8bac379074d416e261816520b545ce23283f48e631bd43988842a2e3058422a51578952191259bc677166e40f20f5c1eb22c645c289fd13f22ad45c607282e8959f0de45674f1d878a458a4a1c9431e3945be27b8b68a2db3e8c7b882591f2945ae5f68379171d45a66a4823f178d459e24b86690b12162c176916581ca00aa8b1c2c7059200aa8afc2cd22bd45860848142a2bf0b3c015515d8c4618fa828c6e9112a414431e5159928213ec6174fe58cee3f92386c6770e19455e5b1838315ed339e29b8ce689f3257c27c8cbea2ab44f41885151832606225eecbdd0a522fea810d02117d9453e34e84bf059e19b27fecffd19bd36460cd855d033236428a6cb9122a62b028a5c111061d452607482ee95ab0de41be8ad49be337c45f64ae19c1e2b8436651479f523e7c1d08f66a28b0dd449c514396ae0e0c574513f86fa2b861bc8ae0a277066c0cc830ea2731bec42540c98192032c3364b258cee2c9289ac2cf0621381e8a983791c0d44ce1bc8de0a263130c22a44e98aa6045c2744cf58cf233d2895ca7707062a1a6e2c1671b8a066c1ab5127994e25842798c3aa24b2f7c5e584f31275441627a90ff8a4a252a858c4c108c941ae27a895ca0432f7c27a893a9e6f254c27a8c989cd713f44a84e47947213d448b4e31994213d44ad4de5986a13c46504dcf979613c45ef4d5f993213c46164d478d32170a67dc191028532d6650895b09e630d262ecca512be13cc61c4a1981f62862519c4e50332137a517ca2f0a4a28ca5a7caa10a4a2a72557c6770cf633ea521c6770cfa2d3a510c16707ed267e2928aae900b1f7c0c747fd8dca2fca3bdc5810bc91c1611a8a71045d14262e88d3e86a31a046af426384c62014284870506a2290c87f450f8a7a40821a8d07f04c643fc287877b05a60b1435986ed06c6195c36291190c4a0b2c4cf87fd055e42941a883b28ef71acc83f82630dda0d8c28786572151143e83f82630dda43fc1b187051b9e20141cc85091442292433b85811476283450886c10d460abc41988310766204c7f087a306e61dec28786ce9443373c79b907f133f1bb41b18a21133d142683f86ed06c61422510d1250c4a0d8c6f58e4702be42924cfc99f0a130e34284480584c61c1487f8a21100a17645224a21a0fe1bb41b1838d18b9201640285d9163520166f587ef8bb22af2382c26306c61c143a6c32d10451c16131907f0d661bb42fa883e8a9303ec7a8426384c60b2c16290ff0a9242c44cf8a3a8a9344cc895426384c6373c51044738a623732131c399224e43fc3828dcf0e9a351c89890ff20fe098c4c285251cc6173c2ee88d30a92399460d8c6b094a43742058e3107de1122131c581156632d40ec86770d46172441987ef01a61774402881304c630b45158295094a18fc63685f708e617926a3cdcf1cd91d363828dcf0b021d346a38a3b149228345088de50a0a1b026a3c99f224a16042928e63220a2aaa4cfcab31bd62c423a6ca93144a37ac5744705a0fe1ba41b186b30ce61b146a391190e0a19cc1b186b31cc619dc351883310620c744098fe105ce0ba44cf874d1cca163434d821720d51c167358705224b149458347059fb6149473188310e0a3f8414a8e0f0bee18fc25285dd183539ae65a8b111fb61c1441882951fc217747078c2d0bee39aa6a3cbef17ae351c8924a439576290c6f58b18a267149455581d913ca2c1a898ca3b2257149451a5127a1fe373c2ec8ce2a24b14945f0512386fa0e9288fc0ab00cd1c161be8704a23b17645f5502189664082382c7051fb5446e39182fca233059c5df51138aa22fe287fd0ff222642c487251138cbe26f483f510f8a9a209a3eec6df0fb944362a58a58a2171a0c87ec37d21f944160ec86831b8e42e415a86a90a0a169a87fd0ff220944260b390e49e7b0d8c7408f3d031544166e790e4a1ff057c83f83630d662efc70e478586c6057c3c250fd8bf60a6c7464b258d021a0c59250fb9aa61b3287cc37d0e86383a87ac68d137943966e48cb287330d8c1cc90e4a1e713ec4ab50f189da32724cbc529160d152629e84b303b219dc2c086a30b9220cc41887ef01a620144148fe10fd2098c51582b90576265c26a8297053200fc02e8548a1df1a643368dab8b1a36aa873c36321cb057c1aa503f8b1e40fa6afc7e91fc212cc29e84d70d9e03e46af50e382ce0d526a3c67706c6059c1aa901106e608e487143098612135a3fed0d914891dee2c0833f0bca1ff411c828d06a60dcc7f781b91a8e1dec89485cf1b09391e86c8abc908b19dc42247ff8dd6391a160c2c10ffe212a871c6a3106620c44098fe10ffa412c2288531080943862768a3882a30ad40a850df83ca07cc01550dd8d36085c2c684090b8d37965128a111bca373286dc52918f5436619b8822a16319ac85850d78db21ef286ac4bd1365417e2fd905f20de179a647c525191d434e038844ca1a3066c5fc46c18cfa1b02867c5291295390e1be85fb1c85)) (q (ReplayFast.packedGroup 6 0xbb28e7c31d22ab0b0c34d821722a947360fa858705ce1b0c24b45c78b1a10342e34d018cce34041fb4b2996521b3a8e5c66b2393197c27151c7922e13ec51e51c59c8e291a4d9c67313651fe62a1815921261fe28e1c849109a204c3838ba3238311bc31651bf872202728d9c365236546f61b281f5236546ee15786eb205e1ea28dcc4bf09c946de1ae83b2a36b075c8a950438636410a8d9c31b0f7146c61b382ad0dd60eca3fac5570fe91cc63418730a35f144c7ad4b418d062d0481c4da980ae36a28d6c031017605c40558159124e01921efc46d07bd46ae2668ea89a1f123468751a98906133c68751a7890e0efc1fe51a588821f9a8d1c0bb02b146862b4815682ab00c40aa5181a3021ef28cfcf8505ee3ea28cec0ad00cd466e33d9048a32f059c3358354a307460c18c5195a06208ea62ac2bd18a946460b3918586c60d52395c48f036a1caa8c1c373108946063d6917d856e0d128bcc337029145de08e83a6a2af0adc2d24a05940a019a8a4c2bd06ea0bfa893c5f10dd60ab431e5125823a3aa2882c36d22911d361b2874ca10b0db48424da18d5e3682868c5f31bbd1fde05287f683d317cc0f450c386be460a195c6910dca0caa3a2c1210e8935b602d8d6c9a17016486146ff80ee1bfa395c5b50e56342a218c431006a0192573c07715cd32d636f8cb49f97014c80e80ee9f6b0114039496d86d625b27d9c6df0aed3e7e868851c9ee70f0c73d8ba09edf01c42554efb86d61b126acc05307d133fe15b8cfb81b2411a65ac54d0af1261616782cd0b0e43745d08efb22bd25fe61a84f7197509f612a827c925314d481c44698bde11a41b681f5092e19a48429166923f045420884e48f9f0c4c10e83188f93042418a44698bde19c4234836f03e20aac1da849704fe1984334865b0f9d1c0e34d82171bed19d61da84970b120fa2319c6690cb60c4a234c5ef0c6639e42348f6f200a0f0c2c486750dd21ea2234c5ef0c660f0c32d8669076a086c11391550f920abc14a85ef0c660f0c2c483b503a239e48028f6f0cea1ba4234870301a603cc062905b0aee10442988d7b196a317489291271ee6357c6ab8985220a181c59147038bde18cc1e18f6f200a162433a86e9011a24a2234c5ef0c660f0c8c88f6f200a39e41da81d10b120a5415787c9011a089c10d822904a6247c079905b08d210443814927a1261c4248fc1870322247a3e4c5ef0c6640141da822704520f0c2c48f6f124e19d68bc8c6e8c6717bc31986e90f9218f433a8f090c451a161b4818e8ceb18cc37485ef0f921f7c31e85f72322381480e88410ce21a1435c897f0aee14c467d80d300a635641f480290b120b5424b866d03a219d473189850d321b2c424879905ba439455c85d7153d261636588490f320b7487289851abd25fe33885ef0c661ba43e487df0d0a18f42fb8e0512fe356473185770a621c348724a778a6215da4bfc5ef0c661ba43e487df232218f40c3814d0ce217bc34283690bee188c4bf8d7d03a2398c872903d1fca20cc53b893986fa0de456947c98c6640743e487df127233bc67dc6e9125125fe0b08186927317bc193893907d2162424b8229124d24e60248053021a05023e4c7df0c661ba480e87c90452089c4938cef125315dc0ca8186924f1ba40a48925833215da48fc187041a05344928929127225fc48f9181124d24a681e8833107a29dc35683a5224620961bc89288f931f7c15785ef0ce235f424b86610cd2196c2c587c904320124029823319f60cf2319c633104a3c2467f48258c663c248c887df04a22092784c5ef1afa161c10b919303ee1d52412c5ef108220940fb859b0452086c11383e917560f1438184eb0d3a045c27247039f5e3e447848eb31f663e14243842b0b5e028c1448702904b17bc33884970cc219a432d87c900a6188c2548825031d18ce80e85ef10824644338863322ae0e748ca81d103ee166c0f383e917560b541e280390cda19d47cf8fcb1be23ff48be90b90e6214c407c91769f3f17bc3199191232a166c5d59157073a079c0fb83e9078a094c31291971f663ebc7c88fa900f60174243828b1f3e1f7c25491851e123ed40549064a32f08ac8cb5199a0c62b128cbc4a9232d465633885ef1afa125c33086690cb6162c3e48049043208c28abc6eb22ad18ce2f788410c66166c5d58c6f1d2b0fd431cc19507ed18ce2f786711afa125c33086690cb616243e480490c7218cc74a4639a32a18e42089197837a401a8cac4a90c75464e34d85c6a32319c42f7918f20fd45f68be8b1c83d3162c0f484968e5b063c0c580c70e5933fe254915c99df014c0794ce799de339c67f5179a0b600aa74ac4a91ab7188c31d4cf5a2f23062342c89503161ac40c9919083ff1a1467a41eb83fe07aa4d9c2c313653566029818307d20f241fb42478a9603da106cd591d4a356c74a40b5848e02d4106519188ce00e28c7c6b306c622528c6c2590749462e12c87689bdb1a646f651898d7e063a8c3c5ef092d46167c88f9f04b63c2286dd0db198144c60cd8354959b1afc31e4a8786f20d1253bc7ad0f322a1c8a0915314ed2a1e54389e51599413e2948bd6950b0dd45424f978cba413a0b2c16522612fde25d8bf69ed7351c7cb423d9ed63c2412f8f9e816b41dc05a825b04791d8e01d8762a3070b141744cfb99f6) (q (ReplayFast.packedGroup 6 0x66c7648ee300ee13348768105013e12240a78edb1dba16a448d4209820e3b3c14190cd225208240a782f70b5216bc76b8edb0326104c50b84c50201305e04b8e89182e35e48178ee11fea109c76d4d7980923b8421383ed1db5305e76c84331dc1025e04b80ab1d95159e31a84ae812f025c0838ecf0ace3b6c2d7842b002a0a3c76b850114ce288e83e90788acf2b9c2b34501832e14022b3ce331dba01ec04b8ee1062f041c76782111dc610fc83c870f222a42cc2b38ed7032e064c76384cd142e0402107cae7020e3b3c02d90a700ee3b240c88193041d0bd60e58254812f025c1088ee3091a122476d8e331db908460838ecf0332066c76382111dad083e17a8ed6813f027c0838ecf0b5e12341078ee30332066c763829f85ee3b5a108cd791d95041e60b8ae71daa089414f83172166041c0cb819314ce3b1c50b8edb1446040477282111439299e0cb819303363b1c50b8d9f1dc50c5e3878c1714ce02b483c843f1dc1041e89f8ecd14ce041c744803305e202b4031870f21660a7c116c19703263b2c18b8ec6835f3b845738e891d9604942b48ec71daa0644112822d1d923b3c769807700b60e8405892630eba05d40d74ae79dc204bc7654a2395ce3b2c5118123182f041c7444ae7820e3a2414f81231d950a7e14f8eca94cf299c7694a23820e066c771849103263b2474480ab144616f214fca67053d0c5e18b8ec8853f3b4c7448ed707420a14055913f1d9a0a7c12b8259038e3b42533c2211da9288e744809505260a1c76b8ed3032e064c0cd8ecb1d8e285c771812304363b3401980630e1e42cc20a8c168b7b2b9c20ac4cd1dc1084610885bd1cd23b6a108c4c5005210549308eda820f089476a401380b20bdc00990ed14ce44a400b82108027004400981068ee3121451141058ee24034082810105ee285c0c98ed6a4c70a143694fed879a3fb2734c19b1cd149862678ee0a4bf3b4c92ec22d1da9496e311861d08ca1b7401482551d0a093a8acc10d0625361e03c8d86a28b08ac76a42f59d8e140417a513f843a3b5287dc26f0fbd13e627c8f43a2b213f427b8954977b17c415590fa968b2f941bc8b8895e32bc45de837516892d6e59e8c0506ea2ed256ecadd15de0e0c5ad4add86fa0de456d493195e20df41bc8adc904b209449c9145127906fe0df8236904b20944984ea59ece3a940938f4299eb44fc67a49399272450a789c127025a04bc7894e2986c238a28e3d1c7148d051e0878146a4b3045c5e152018dba48027a0d2591e8211d476f525988f211b476e5257877626ba92ac4cf0209294602a83ee9257014c07a47c5a01a29442ff81010f8a0562412c8251255494e15383a695b30de41be8ad8a4a3165c6184dbd8dc636f2567c37d159d493e58f8b9106ea2fba5cdcb9b164e0dd45f8483f907e0da4078499995f614b44cc4fd3885e3f4a5d5cbab07cd49362968c72a4970abc11b5249842e08d241bc31f106d491e14d8a8ca48b3f6c8158fd69c4f102c7134f8d9f1a3732921c68d21793c9612e825b1e494906155863ca47f197c33485c0a47b08fc5464f1b8cd20eb26b9cd731e3536e632f8db8a4773b342cb8ed8a47305cc0d552378052009c16a523583da4412460c5f111814316259845b218a20542f25233832640425c2cb850a4e26b20d9c6af036548c6294852d136143ee1b581ed04ed09e62ab827885770de487d917481af0aec06b82daa3030de48c091748fe342243f848a19142469a917c39b0f6948b6296894a886314ac4ed40af815e10c2915c5551b6148a60cd8576a44f30c4912c5cf1865488e2a984dea44313f42ee8956a43f30c42ec8c36a43b1aec90dc5530aed43ce90d85cf21e632da90dccb909f625624f4cabf12be03644f452199992336c2e68cd0a42f14a46395215a15a32da909c5d30bb2330a908ccc7241f173c667520d8d360c621a4c2b7047e0d22905c32d0ffd200619c88009c8b0dd47eb83a504723912904c0c90055481e125835887d700841f552058be607ec6be520383e217cc24b52018d2a156c22b51ff845e08c4038833ca263065489842b985720b6a1c0c057015a0a040ae429f853e0e02184c68106121b3a77ac0b91de9185630a83c7007147f61c182bd068547ee2fd85e6a3f30c743dc51f7830e2bcc0c44c0d851e083a5aec699207e171c0154af1981a2d741c18af0a3eb133c89251f38146019a546cfd706ea2a327e8c321042e08ba7c7c6e1072a115a37ec6fb0dfa0c0432684d89f1b354c5ce4f1f9e3e3e342d58f8e9e3f16bc2d68fd09e373b6c78f81731e3547c601980649abb357409781231ea147be05f8100a3db02fc0ac515b86d2062a14fd15b053d47ae2209136a3d300bc03251e788a20fd21a2c2bd0689479603c80771de1365e849875e949f166c8e94a198512365a3dbc91d1432293a3a0c029004e0b543a040ff8f6e03fa836c6090e491f66348906c8eaf1b942bd43ff81661d5a00dc3cd082900563ec83ff002a006c391478388421e0a8f1cd0107ee3bac1d651e18bde228a6d3c05900b60c0a6cbcd971b4d477e3618644a3bb43342d184b51d51476e2a68454a3b3031408c4d61815a358403351d7864e0abc8df51d586d243628e9c05504011f0e19a81f523a60b9c36186bf0f86125a8e9c65f0cd20e1c35e8496858313b416051d186be) (ReplayFast.packedGroup 6 0x13c47354e11928213d46154dd7864e0c740784db781f60c0a6c3c203203d28661b181671d0106e60dc8a189af30b9c32f83869adb40cc17f484f81d2213a6aec2bd1051349e01d83dd20da020a691c4fb20791b3e1bc86771a461b3c42288510ada1ab48ba4d238a62159407b814d23012d665ac903c84cf099c2e14d0b89da3622634c5db0bb231a262fc12b1435314609491ac982f19a416782cd174235925eac0d913712e56371924096970e5490046e18dc20ec259bcf3f1e6a3c6474c8f21172a3caa575c7d5081d2b9e010802501dd2b8e07680e51b5529b64f1895901b22ae2533c5fb21692986246856909960ff43f8c7f109fd289e56a8bde94472dac0d38b52942f0dd41c18bd4935f10d48d091170035268e09583ff20f6286a0aac0bb02a925ae0c5804b031125160658e1882230c9c08843178bce2d2c1a141fb903a07ec18b474981b204c43a4902c82231a6410b904d22960444335819b09c514266738d22820f041c62f85090bba175c693450998be1424699491b8a9e45c2284c59318be1422468c333220922b640e83ac83f303b40fc47f38be207bc70847e181da04123edcf731cf620745d090048f8b1bd48188e0e8f731bac2f882ad0c891dde78d90568eeb0eb41da86690d860bb23b8c58720d10c7e161831f01d60baa3a3c36f03111c9e2058e0c8e271afc90d46298b1a10342e045e3892e1b0c3dc45bf881635321d7c36b03da47e218dc365058646cc18d896b075d07e60fc81048b7b15443da840b0ab7065c27345478ab62e92277c9e701b22af224ac4ef092a13ec64d45018d7a1b0c1d7449589de3292242c95f1bae255220cc6ed06d20ec220ac5f109550a261448d86880735747524341829a0d041fb84511ce50f7e15a8cfa87430dac16480e511590e2e3398efa85070b2c14143178be60e2a141c36305050bde0589064848b0c042669038814347f48a0824501420562152c383057a03ec27a8b36853f08fc8fe4283a262209a133c6690cb60c42116c5f303e235f2108c11b01e2083204fc0b1013d083e1b483b283630f146ac41af8326061a091c6350561043e1b29042820f29845368c5118c9041616291d081ff13b45ef409f850e43b204cc42b135d025e2dc85bf0cd9006e055812f00c9005614685e28027041c76780151dbe043c00980971d123b2c04f8ee30332066c0ca8ec71dae3b2450b828f05ee01dc04c8d0b092a006a04cc09f1dc6066476380991d95027e04b8e890026105c00a8edf013e046c0398049085e3b6204fc0151dbe025c7448ecb0ad6121408781071d9e016c04f8ec7032e064476b8ec9051e01dc0ae85ff045a06c204fc0151dbe12140098417021e027c76d81071d9e03fc0c98ed7051e0bdc10785a90826246c2628edd00f6268a07fc0971d12041c76780ff0506497a07fcec9002a3b7c242810f0b79004e00a8edf021e004c2428ee301fe084474440ff9dc2041c76780151dbe004c2428ee303363b5c0cc8ec705ee3b2c0ca8a17021e15bc092801b845a03fa009c0151dbe3b2c0098ed7032e064c0cd8ec7142e3b8c2b580991dc2133408281008027005476f810f0036048c74480131d96041c767805b051e05742ff820f1d8e0664771856b045a06bc0d8422d8742497a0d7c199035e3b8a107c1071d9e005476f810f00260a3c3bb4099824a3b82009c0151dbe043c0838ecf00ee02647648191032606547638ed71dc6105400941239d96005476f810f020e3b3c107807700060044764819103263b1c76b81231b6e1fca107cecb002a3b7c087801b020e3b3c10887131dc60a3c76b8197032614047638ec9142e41e438a81750f89043e0598eca803716a404f8edb002a3b7c0838ecf041e3a24765810f08863b6477085ad0ade3b9414f809f1db6041c767805b045a006c262826702ba181480b85030ab2150c7714267813e3b6c1e681071d9e0a3c76b819303362b8a116c0151dbe041c767805b1dba3d041de84a10fc61f843e586d307be0a241418ecd1da23b4c0e08267049d043e04f8edb002a3b7c0838ecf0822104c48d8023078a0f3c2628edd00e601ec513811b021e3b1c6b68ed70326066c76482fb1dc6144c60e420f841e041c767828f040e3b5c2808a230459083e7708ae7062e000c107429f80f601dc76e8ec9003618740c992010c45027e14f809e841310643bf409f802a3b7c04f8ec71d960664771856b1dc215d41048421099625140878c3c853f005476f8483013e3b1c0c88ec900ee041c767805b1d9602cc0cb8ed7051e057430290ed21d2066477184170ee2189477084cb0a8e100c57586c70b5218847724209813e3b1c0cc8ee3032e3b5c00a8edf090606ba04fcee11d96133c00a8edf084215bc092809f020b1d1c31484fe813f04940838ecf24aa299c14f4015802a3b4c04b925d1d11005604b8e891d96041c76782830162041420b8445088e3b8476d8ed90b5e0eec00a809f091a1dd477187db033210042678ec6820b12ac04b8e891d9602c40838ecf0506016c31291451d9a305c0da8105034201cc91d9027004623444a382090f1e1e2c89486d3029e027c2d48ff11db5082676580b1020e3b3c1418727054a3b5c0cf8193030e2732082c1071d9e025c74491451d9a06d414a822f1d9602c4141805b023604f47708ec704121e3c3938ed70326)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x319a572cc3b186e2f2c5188a178536448a389c713142e2b92567c62b1f89285e3898a1716a51cae7e48fbf1f163dc43958fc28e271c4c1ba8acf1609072e0e582528e93067c3a449c9866e38624e2c5550aed24fe60e89c4921f243c296893e938b272429289c4983f46b4296852b183d27562ec89d4a35b272c29489c496cf26a42968b66984b14b4612507d8a5a2f2222fc1930aaa187422f4c4d832648aa29dc3691dc9148e2918c4c89af0a6c7ef883d0d5a0e9441887e90f4619ec70981a509660ad44f280fb06f6174c0e984d7060614ec3914c5798ae251c27a8c3e96d741f45b547eb8d121faa622cbc90a522f42291c52318892a8e5518529153906be8c481af08ad2dc6039823296db2db45b851ab95ce0bb25aac55516a946866c18262a33f271c2968c1aa33b149460d5197858a0ccc4b64ec98aa23b228c6c54d2162476a5fcc6db17f142c6858840497f346348c08c311872401c2a68bf9244946561cd8db09acf067c06c8d669b6705346d9518da302401c2a68ec98dbe3b227c7c6931f1d3d1e7a38b709dcb0e4c7724b6d96da17645b74b958be22e5260ec52d0a4e30728c0cc1b22cb14946164a2186c6465c5104fb38cd628820fcc1f90d4d20fe361883e904f15347d946a78d4e209c12584c29dcf03b48b24a1f943e3b9a395c3bb0e55459e19783650dda0ec28a5c6eb07e145162988ff08fd703ec15a87eaa27f1ba45b04d8186c63602894d0950e1e4672875c48307f9438e15a868306fa383c424884b21f21e6437d82a7060143861ba918d1fad43062f98e44a16b0dbc2f98e1ca14f467c7a8509d858a438a847c6e90be20e2a370c3950dc141f62948b66815b069470980ad026d40ee81d90290cb60eb283cc5ef0dc622e2839c39b240138968708a3c98a7314c6978e251a8901fe03f80129fa710747e94ef780ea01ec77b4b278cf62c9a782c07900ea01ec782504d8be227ca242c4950909410e02e848f21d53f8e01f83e09fbb1ac433684c389863f72701c243097a380a7eec4c100553c962968c769e2f17ec7e44c839fba336a493cf55124e32a25bec26b23fd27d61b58b7c93ab27d44ea852b19053c0e8048d469d8f3f6c7f18e0e9d2f01149044e8f8a5a271a610cc210a5a273263dc52d18f539c62968c6a9adb24b458784f5163935267928012997f350c6a585cd1a6d32a601880ab0252018a5fdc6bd0af52f067638d4896f301e403a8f0283fb17cc0fe81e917411d0e3a18de096e7197c33485c2958b35b41d34ac38a4e2b0a3d5c3750f5633a2389cacf16e51a56389869506de32a24e9c52913a52a3e0f882ab204e07a42908e68950b3a5c0938f1694eb049474749f98d7e477a0fec1fd078527664b089eb01b22b024e1c027004603d24dfc4111af507f640e81fd076926c64d88760936f078c0f7802a936343348f749ada03a24aa4c7ce7113b91a5635f904d0d2926361be837914e91b3e5428a8e8d2b2b141b3836106de0dac4c7869513b2263429589d7135a1b3c4dc498f931e2b1434c865b197e32e490185cf196d263e4c790729357270c2958bfa931f41e44c7836706de27e24c7c98f06de0dac556498f86c20dbc4c7852b1355263e25d898f08aa14c41b789b11ad60de415b89b7109221443cc86ad05b60e9c0b889de93630dbc1b0923116f1263e0a6907d0a6241e44c7907293232e342e98b8a931f0d9c1b0836f06d6263c295852d136226445f149b186d62ad24c8c9b716f1263e4c78991136226fc4dbcd6b1782410a4c7c529136e263c4d5c5290d9e26aa83ec19120f712ec2715079958a0dbc4eb507386de1a544ec49f58a5214b44fa4ce986ea0d12562cac50d1e12ec123854b19d12b161b78e5a93272b142958992a0db19a41679072a0d3388c82146958d7e1a52765cecb20790a2e147828b1eed138625d80f7032213825add1951ad51a562ab8db30d2a064c22b4add95ba2d6a826c54b0aed410e1bc917c85eb197c32b82f4a067197c17ac6650cd60bd2818c4b30a7a1352593c67d0cee2c9a68acce71a292a660d38a988eef07d43bb49af806a26ba733c6811ccd20061b38800870301e41c050058bde46ea708c6671c21098e2c982629fe31bb42bb420989060822314c6990c5102d684780b4949f0ccc91a41c5838a293a7cbc0a323d13dce01791f28b8f1a642e34121824246aa687c4cb1a1d3d560b891a283ff1a7c0ff4f4180ea479272fce5f0d62405c01c4f3586da459a3a2c0b90e8938462608f968a1f1a0428740cf803e033a08fc121023d2fde3588bf683ff19dc0ff44e98d3a13a262ece1118b939062f98e408c83190475441bf837e08d2795c44109513c6e0529238827f111409f8fb4934f029c4d380809e33107492b4d23878a427254cd1751532348a784c3751db53bee37d82fe9dcb0c843704ee381f63d525b0c67116c13b861b788c09dbf161c7a44edd8dca0e1a76dc2bd10553b660cd84189daf034c8604ed58642106270dc40b1c351cb685b872c9da7180487c4ed18676146a6b1c6711ac5152627a85489d9f3c2473c4ecd833e3f7c765ca9922e93b2625585729d8f3b1c69f86071a893b1e2fd86011a7535266a18d4b0bf23522752c69909c93a662ac91709d131a5c1cd83109cd70d8c0b390128b1f163c12a4e6984fe09d41b082549c330d9c4114e119c22) (ReplayFast.packedGroup 6 0x5ac2ec8ca30b2a0d440b585d904ce14ec19180d9071a13d42ec904917190c8e191816b0bb22572191c3230b2b05ac2ca816b0bb217741a8862720d61ed229ec53d1ad51ed60b5826706a217742ec86270a762fac6c4895d107620f406c819f0e121ab42e48e13074e04dc0ed81d9050a3582313c62718490d461a8816b0bb2099c8e889e686a305ac1a885958bb2328a29dccaf155d0d460b5853b06a217644f3435186a20e5e0b591cf0fdd0d46133835102d50a0e27a82831d950d462ec906b239e085c2ec8beb0cf61a6c2ec8d89106620c441e87990d5a0d441d383731bfe2e34765839719b90d462ec869b11e623c44ae8d8910661e64418867b072e33741418b8d05960d8c6ff835106e632c442281670a62059485242839b1220f435688311fc220cc3cc867b2092454c6b583791a7a0a0c06d80d503aa1504366809f096a168a1cbc69b072e46545c68cb109660a0a29dd14509f705ac2ee921e8507454c2ca915684cf05ac2e785d904ce44d468e426782d6099c2ec85dd186d099e133816b0bb214ac65e426782d614ec14185d90642085c651826719790a0e29d816b0bb21ed44f3821702d617645f5816b0bb21a6c4b385f70b86199c65e84fb12de37fc1418373217621124b7c95d15322e324b3c4fb1fca1c341b983791bfe2ea429b8b988a771ed40b589d502d617644e8853b19b913ee27d8ced09ea25ba27dc4fb09da259a4e8c69f02d6176464191cf042e1a6c4ae8cbd19ba328c55e8beb1fbe0e5c419883d171a1e643569153206e07441b98d0a8f6b0c8c313416b998e47a42ef921f02d648544db840b0f6a154470084e7061a464a4dbc61f0e4d25a62a58e2e8f9314f433d8fe10fd235bc2d5903082d7331c2e987c902d625a44fd49b3864231824b4c69f0a5a32223e4d2150f922d543e4921502d6209c4b48c2113dd25a64d987c9242a05ac413821713a226dc904896915860b0c18e8e8892d319ec4b449d18dbe155471b496992d233fc2938b9e936f26dc4f849cd86e63c524dbc52513a126ce2ef87c90c4e2fe23e4c7c91939251e2a785768f9319ec3e4869b0bbe05ac34f821706420e347609201160a27345b6894718ae33fc55282c3021e26cc4db8c4293671ac470889b2a41313d44b4520186421a6c10b90dd021e278455b91f3071a19ec4ab8cff171147ce27a89569d830c8c3e4c7c9193930862938ce08f9305ac3e485df184126de29e84b306220c541b980f9061125a629389688f93085c34d816b0c4e1f2455b8be512ae304c4f08ccb033e13d47ef8ec107a620ec15983730e120c6407c81308f93085c34d82c3063a0c540cb89b68c4f437410b869b064e01c492482330c4e0b3e16787c882d705ac66391e98ba6330a0b5ccc7242a47940b551958a9a46528f2c6df138905ae90a91d117ca177c8f28957239e085c34d8ccb02d647a46ff837323e60f4a8f4c21723d247ce27a8c7d99c2149463e51e98cee1a6c81e91df10622e5c5cf87e906a240c41f98db882d732748f484f502d547a664e8b8909ea477a8f2d145186137fe1658dff230905ae1b18d8102ce0dcc422853102d642928efc37907a547461908391083145161938c6180e204340a4439785960d8c63083971bff064418c4c8d8a523232133c69b058229642fb837304cd0c8e1918dfea26b1a7c2948c889a17342c41d87090cf6437410b81a71c260a54118805f00de04d48af90ef81f2483283dc52918f92a0e54183a4936f085c34d8311226a43748af806f249208cc313c9b705610f4e81e883d0d5a3f9431383a4871b0e3419083d2925336ac7ee410f8586043c49480c50629409610b90249bff085c1c88c59821a0c3a18fc1f3063d30fe62485df1a31296629b84ed0e1924a686f91b283472fe462c837d1bfe24a40d18c3f188629644e64e83865a430c1628ec303ca07cc6f886730d66251473b90ef15c6038c7414e77928a39da825c4bd21dd3a0e162835d1d860cb40f9901b2186393606380ee98973a0c6254e4b866e307271dc3371db137c6162832d12d931561b9909c97a3047477a41f986c642740cd81f8979f03dc61c4bcd86ca482a543c54b20f52656374857681ef03dc8cf4535840617dc6a340f7a00e03dc6348afd102e2da48ea853518ba1bfe2a98ff08a6b45144ca4281831e360c85b40f795fa19f45fc8713102e2da437f82811be22f444ca86a3058214c429a8833179a2f3c3d68c5501ed0a060b78c2f15320b041408c2b150e2d6e2b68f8c950f14c42b485350f5638ec61646ff96d231a45fc839d0e262bf440b8c311796412c374855f057a05bc54f86ff023615dc2988b411aae3e345ad90b90162076c77a46ff953e0cf44a08e4b1c9a360c51881d91bd61cc4092879a85030af47ed89951d8e3b2c59f8833107a12443d686ad23fa2a1c69e82810dfd412e374904b1796157c15e88cb119230d44a0858123a2477c5a081251f19477e3748a76a3a30a9415e867d1fb626547638ecb1066124430681a522f6432a825c36d01d206240a691410d56214453b904aa37708fc6f351ad81f614f45a046ff81621bfa7e1c6ed041d3b6637683b698d3487c61c481797f230ea144c383057a19dc7638fdb102e20cc418883d132a1eb43d186ad092247f417f8d3d01620a22633c18f20ea052a60eced91fe12c165fc8c5918d2)) (q (ReplayFast.packedGroup 6 0xdcc2988cb108322fac056837913ce36045c6441982360c8420c80f109de378a073c10d11ce18640168559199e337466a895d1be6175c1938c3700e231dc29689e70c4e052c3ed80e70d7a17cc2bb808d0a623c2c23b881e921f1b0c3ed48e7821a13a401648e583ea47e2406c619157a337466a8df3063a07d41d782f3148a09445c6823f1f251a7640685d30d3a00b408684e90fde3992406c69d021a31dc2928cb10fdf1fb471989688fab1fb4658469d821a00b427485590b2b174c6ed4559821a0d42291c5230ba6177c61945238a4615162eb8cce89d3187c74e44e583ee079c015430b9afa39ec0fb802a822f14c48f3410d805a17bc2a2810d13e6129460b811704231ba46ad41178bde1f6c34d902f042e089c272410d805a151434f84691d9e17bc18586e90f5200b40fb85ef0ab2086c1148227022e13a46b289ad021a0504108859489d319a432d881d09cb044c18a4117822e1392185c02d0a8a3b3c37485ef0f5200b42f785451d9e1ba46ad802d0bde0ed42a2869f08d23b3c33a8049092e196c3348559135a21043748ff509d21a7419382210b2a31743ea830b1ae11f5649283188d3b04340a0820d0b29043634f810d0b2a317409444e58d3a13923dac071064e08da2a2c02d0a8a17bc3ed80271cb61df682d8c6e8e4f3f746374703974220741e14653970613b45c3462781c2458207fc0ff17c5156618e82c303ea3fe424b82eb0b123562272c5ef108215642728d65078a172230bc69d123d1516016869f08d2307c2a2802d0d3e11a42eb85378a6e32e22e4c5ef1aca1df424b43ab8dd60dcc1d58e871fc9165648785d712b104a67598f3902523d9a2acc589137d151e157914a8a8b3b3c016453d8d2e0e6c2aa84568a770aac2f8836f20a1135681e883d0d5a20cc3d6837916b2462c69e43fb8d6646820b5d1f31939035e60389e0805b00b40b5884701ad0dfe64f84f512b104de92689e2805b04dc01685d7186100b6016813719850ae65fe85d717a504de2ee802d2449035e06b8cb701ae00b42e78cb881af42b401685cf242d02b60cf8fdf107a1ab41d3837f10761c2441887e910661e6427a867901b233ec06b8137015a172415c864d006628146d483fb0a82135229bc52b13a514762eb900689f70da40b084dd92d602348ad430f89763a62183ce1f01e2416c0b0909e84cf43c465b41118d862b32087cee7031d00b60168111021e0c1c10b85c708ca1fb4133830f09fa4602187d0ff12a50c1e133810f005a04447a1426782d600b41338279a2261b7430b827918dd0bd65e585dd17c9099e016869b042e099c5b985c505ea0c1c29884dd23050c1e01682171a8e199c92c4267805a085c2fb82f51fca0dcc13381172419099e01685f70e1a14c47f283730cd6099c1838bc285eb043c14142cf80aa402a133c217022e0c3a087c16b005a085c20587271b72185c08785530ab23642087d0250cce102c5d2402d859e1a7c0b584fb021e00b417a8c5d0dd248a413342cf82d613ec087802d05ea1ba416785f70a3a05ac27d82f50505147653b870c859f085c34d905916e60b3a26dc92109ea2ac2218c2ab20990e3627a8323a45a2442188cca709ea258217ac16b09f6043c423802c859b065c0a4410f86420abc70c8fd12492043c8eb8a70821f011c19082170d36437408782cd040101b654f85dd156d00b6016806d239e2ad2036c02d00da473c558406d85ea00b48e78ac0805b00b45ef806d005a2f8c17ac21709da0c42036cbdd005b01b401682f506460e3467585dd18790e3683d85dd18550c8e4a18217062232dc2ee8c2e862340f441887e91fc219dc1608e670a6e0dcc19142f5805a0a0e61d85dd199500b6036869f090a00b4036816b042e0bd433b903d107a1ab4141837306163f941d285f7052a383431f8445046207442e48ea1219e2552141d03d10761c2433b821705060c4421889ed12c6036467d819f02620acc8774311a07a20c43f48fe10cee0e344ef8dd712aa03640cf8f208507085c34d8dff06220a0c64d82170d3637fc4a88a9917050a0e10b869b1bfe40f441887e91fc219dc1c688e5170e25544738282871b085c7338537064717dc7068b7307e6483407c84da86230c445cb8ceb15322592188c5a902d6189420b85e1101a424c0b7903d10623f841888ba720d2466c29e91a286232d1416042f580da0bd41b98cc1194e362441e86ad206e14a44a742f580da329c66089610cf63624685883303a21e642e49153190214ac0698b911aa227aa016c06d0d3e1214016406d80da0bd45f285dd18890bd61338373064e085c86e8071064626ac64382c10a5626ea036c69f05ea13ac03682f584ce0dcc193821700e24924119829503a20e943de879905ba034c0a542cd859a0e4418842cf8b8617143298aea80db099c1938e55042e3e1472b869b059e046c1788373071a01b46d5870323261f540cb82cb05ea064c7a88f910a8a3d7a27dc39b0a3900b686e82170d3600b41b9838d00de457c89e43978f1e0a821c6c217249208cc14a81d1150500b610b8f8521ba105c34d85a905e23ea41888c0d22be4254016806f0e1e3acc88f8f6686471a6c08683150282039c8af4267864e085c62c416b82d60c8c27d8267204a199c2058547136d0d4665e852918ed099e133816b064717649074267872e) (ReplayFast.packedGroup 6 0x1a5419b82a903fe3b6490f8c3f0bbe3232107c13d0d2a095c2d4802d0bb2177490f85f1055607fc81e8833106220f44098fe10d5a2bf417a8ec71b9a17dc248863d0dd2388489180b1050e0a843c586b50c26201c81e88311fc237347638491107a1ab47109123016239d4467906483ff17c470c82ad02c71bac1d583b2827b0a0c0ff813d24421a7c27c802d01ee306c29689c7221a459209ec1ff027a0c641078e8302c60dcc0168b15098a23ac4748957198a0bd47638e21108a183430581a5034e38e48654163805a0c647418b151b76071c2e382390ff61a64262816311d623a44ab82f51fb60df47638e21106621142fb860d0c1606940d388130b86432c2be85070bd5058e5ff89711d8e38840cf85f713fa170c0b18ae321be0412107c5a9041e1d3401683271629083e016869f01ee177c6298b3914b62ec47ed902b053d07fe09e802d0d3e07fc07b85dd199600b434f813d03fe03dc2ef85dd0666083c2198b15198e2e2422e838307ce3e9a107c02d0d3e04f40ff80f70bbe17741078cc708bb1d341ce420f805a1a7c07b85dd041e2b741998fa8864f00b434f80f70bba2e2414482f4841f00b434f80f70bbe17745e68cc683ff0ccc33986b3058a0bcc86181e503e6038c6d58e76827b0a0c09e81ff041e0c9c22bc4191861083e09e806d005a083c81e88310f460dcc42285311fca17dc34c8b151fde0ad41018b3f0b8603e4804420f8bba083a0ffc13d03fe0c9c618802d0bbe13dc6638cb718e214b429289e1195647541f8d10d07390c9e016869f0bba115c1f841ff823604f42d4802d0d3e0c6419381ff08af0e3c07b4327805a0c9a0ffc06d06320dcc1c7839b1c4607fa1cdc337005a0abc58a89e5207a07444188ffb045d0c66016869f0bba0e6c07b413d827a30c4016869f01ee487c1f882af0626467a107c02d207a20cc3cc869f01ee098c03689991b8e28c209ec13d0b52177420c820f00da00b433b8b15056a411c5f283191c420df408e8b3e883313f44ab420f8bba177c663820f00d90c4e7e1907e841f00b458a82b50dd60abc33b9047041e304a09ec313027a487c0738c3107e300b457e806d05ea28c415a81d91b8e1f1485c87310f2e17dc29880f90f46361c781413d8d3200b42ee85df086610fc27b8b15198e32dc07382f507ce31c41be8fa71d6e04f42928a8719550c4e08d85a9005a1a7c189921f01ee039c1cd8aa506322c021cdc263233d0c4e08d85a9005a17742ef8313064f2c540368319a07a20c43d18fe110661e6426282b513ca0b6c5f28e0f1086407c75490811a190c4e0738cc6859f2b6c5778a7f09aa2852073c33701cd07fe2ef85dd005a1a7c6298b3914b60a7c5d840e7855e0272068c08d031d02b65dc85d716dd00b605680d1063a00b40fa88e50d861a5c16182eb01ce1f447fc805301de031418940d1815a0b3c068411386de358a068c0d103fe0f82068c0ad073602b401680d10dba1a5c22b811303fe14746ed4113982e06643e740d183fe03441f04109a0ea063a068c0ad073602b401685ef230e19a433383190fb6042408985ef0fb61b7434b8457032a0342084c02d063217bc3ed91870b1204243be80f0863302b436e869708ae0664056802d230e0c9c33486dd0d2e0c6411083f0864f1b7434b8457033218ca0f3ca310bae2902084c0ad059e00b405681ff064e117420c81f703ce0f8434b85ef182e1c0c084831387360c4a20cc1ff015a00b420c83e088bb07fc01680ad07c2106436e83270d2e11741cd913b08ad117610d83f189520fc220cc3270d2e461c334839b22b107fe05682cf015a00b40ff81e703ee161c34b8671083226143934419815a3e7c80385df06a107fe056802d0d2e085c6a6822d1f3e07fc6be90350d860c7c2218ee5215d0c7e2c38d4d078a37da0ffc0ad245e0c7c0ff83e18b2a0d4218fd073015907fe0ff8e27005907fe05681ff059f1b7c29e41ff859e07fc18f80ad1fe636d4291431f815a00b42f7884103fe0b3c7f983e117490b3e0568b0d03fe0b3c05690730d7a0c7c1f0c55718dd0c7e34b861d08b90b3e01683c3076a162427281ff0cce185a0ffc02d0ce202b43578587229e3e7c10b822d0b8e0c2c27286c3206a0fa477282b1059d04360a68348815b07fc056869d021a00b418f85d307c20c7416191bd03ea0bcc3e891cd17ce26444f18cd31d9a327a1f0c4e915710c7e056810d005a2af418e82c3239a20320ffc0ad021a00b447381ff0ba62ae4073895883ff2af44ae80e7863a07d418f88370bc6038c40e40ad81ce046c05685d30d3a043447381ff06fe1a8c4188fe1199a334c64f85fb124629647458373197232b420c83e1132110662e98cff23be278c76a8be687c3360409b4149847e0d2464885e881cf02b42ef85d30d3a00b447381ff199a25646698c33064e039c2f981e903e2480c3ed906d0f6a196c084829505520c4c5f383731aaa248a073c0ad0ba6239c4ac85df186601c41938cd3199a17ec34e810d0c3200b452080e707ca26cc5f3829b1f4205242ce827104663db478581c704ba3e4a0a4c071064e1f6c084814881cf174c4ac85df186601c4193802d0b263eb475a803500d21c445fa85fd07720f82056c10d11ce186407382d70d3a333c66e88f111e633546f98ca31fbe175c52c84f5106232f47f2870d0f92))) (q (q (ReplayFast.packedGroup 6 0xd442af828303a21bd44f28f250f3213c427e87bd19462c3466e875b0f8a2e7414c82970c161d42141c06d016a177c0168b1b19aa2af41a68beb06a240d46be86c318ee14b44f3838f09e2328c34c8ec9050635641e28ede871f31dc52282b50cfa07fc8238b8d0a4a034c658816721050d3605a85df157a00b458d867d00da0d341c781d10dea1aa441e83ab073627921d5c8ab19790e3e55e8b1b056a19f481a8351071e0e6e27e8c1d066e25721c7d04701a6086a1a6c0b5064f177c18ccf2513cd0c4e807836d058a0bde0af8e8085eb0cb460e42cf86fa448c160cd5312450ab658688271abd0a0e3618804850303c400942798d3e25fc7fe8a3120fe0a7c7a3421b8fbe1a12107c69f12fe41fc1a48f46816b01b411680b481d71e5c3d1901e816b01b481781f501d602d434f806d1f3e40bc0e88e7908d217bc016821b1b9e13ac374820f0bee09e461d8afd0f8a2a7a13cc4f11ce2276a10dc69900da40bc73c80550bde0fa442083c509be066475240eb80da40bc0fa806d205e02d434f8f9f03a239e423485ef005a03ac59386a310661e643d6821b050209e4374820f0bee3f94386853104c2210472883f506fa39ba140cac113ca2c7a13cc27913ca2ab213ccb130a56267210dc279229a2aec5068a7b053e2a2a075c0b50d3e01b47cf84691cf2161c016869901d6086c72d40eb8ce20e7430a80ea84f327945748ad31422135458f424b8326406a10dc5ef1cf61acc8178e7900aa161c33886991bde12f41e29222841f18f410d820e816b02d4036869f1f3e11a48cf420f8c7647ac2e240b580da17bc3388d7700da40bc73c869f1f3e11a40fa82af1dd6092c27880b5041e276c2938d5e849701b473c802d205e3bac0fa81d1041e39bc4f28dbe841f40bc2f78e7b1cf2015409ec4c31d2902d60368e790d3e3e7c2348521005a02d2075c7410b9102d634c902f1cf2015433883e90b8e1d0410f80b50c2901b60368bf90bba177c6638f9f00d9039e5759237081d01b6036921f0bba141a036c02d01d62c9c34f806d050613ac62e8de50dd2092c07b80e7027a373c2f882ab0c7a17dc13c82391862083c13dc37d1bcd09e61b085f10d6638a413b827b0cae360c6ca424b8bba13c464e413d8d3e03dc60d85251abe3a3c1b1834c81cf0d7486c406d81ce01b42f880eb005a04f458a8283193a0bd4155837d1d8e0b042fb84ef196d04f61d5828281cf177403685f101d600b40738afd050630ac5e582ab06fa3b1c16085f709de30ba073c02d0d3e177407b806d0be20ab470c86eb09ca0a0a036c31901d616a409e806d08ba0a0c4758957198a327417a80fb1fb638841be8ec7167e211441881a50922183415f87a3223501b618c806d01ce426406b40e7863201b409e802d0666039a0d1c673212e0db407488d10cca0a0209ec74d00d9039e1ce8add1f5101b618c80e701d616a409e802d164e2c5414181a300da1a8c4188fe11cfe034c6a88c7d05ea431c65541a380da1a8c41e86ad10621e8c7f089e51cfe068c17a817d1c41068e15a898910ea27040e98ec71c423734891901f092202c4689413d8632039c016813d034630146988a5f176a07fe11f9244834700b40738319027a16a4193413d859e2cf2073c319005a03ac59380e7027a0abc58a81a3182639fc03641a3871e0c4a09ec283005a2c544ab8c9d054a2e22073c31901ce0dcc036839b050503ae0758bf90bbe1774663827901d704f434a81ff01d6068c61885df0832115c66341a38ce600b434f85dd243e03dc2f886b30346225427c41a38bba115c90f40eb850607fc09e802d0d3e092c075921f01ee2c0428e85f1034503ae12581ff027a095c016869f0bbe03ac6298b391212241c0f68fdb10623f843d185231be230047638dcd0c1a0bda291c02d167219dc2d48bb1057a0e0c7f282ff0bee080c5b98ec305123002075c0eb03fe19cc09e86950d3217c40f682ab177a09fc6788231042a428482a82c5020a012c4a280971465092e07581ff0ce604f434a8699005a1a7c2ee921f01ee17c435982c503da0aac5de810504fe092c0258cf1128a39dc11885b914651476016869f1d0603da0d1cbd3207a0df4418883d108a3f8435685311d8e17dc710912303460a5462484ef8dd218f2075c13d0d2a07fc27781ed06660bbc17380eb22c613de30f862889df04f434a845703fd0bde7ed883d0d5a3b1c2488e2105ee448a22bc67303da465c1998bbd20660b9a0ffc28303fe13bc22b869f09f200b42ee921f01ee306c2a982610fda4592277c1ff027a13dc277921f0a0f177c66344ef88ba40f4419879910621e8c4ab8ab7075613bc17a44f783fe04f42ee921f207a20cc41887990f46083c036894107562f2c277d02d1086047471043ab8be238641d591b089cb0eac8db41ff850604f40ff84e518e214942968cab061e2782272c4e5041e00b434f85dd243e03dc2748c2f0dd2487474244e98ac22d6a272c5dd243e272417a420f8bba00b457e41ff823604f412b84c5041e07fc22e903d106620c441e87991fc21e8c35684e5243e177c2748c0089cb083c09e845d207a20f435688310f463f8441987990236095c262862509ca13a66e68ec70922388489180b1050e0a843c790cd09d22244447906489d340b4754884289cb04f410781ff17c911760168b1483ff) (ReplayFast.packedGroup 6 0x6240e8843101ee1174016853704ee1aa441e86a30cfa19e459a4277a2a61bd456d40f781ee04f40d7869f005a01b42f881e706de0aac0c481e30ab2057c13b82dd032e45440c589450aae472471440f7835e1a7c016806d0be2079c1b782ab027a06240e8843101ee1a8c41987990ac20eac16091530a450eae15585590d4e0b760cd827685832adc2e78ab884ef057c1b7802d0d3e0d5c2ab818a831347fc7ea8276827b01b40d781e70ab20dbc2f8813d0d32102c1d5830f207e18c423382c1007206240cc8e02831319541a5413d831206bc03681e70ab210c4155836f0be200b434f848500e2141c2b081690a7a078c09e416986de05a20c4c1e703120c3c2b041898ab600b40d78f9f164e1a7c03685f10556079c1b7853d03a210c42b081610312034c35188330f320b7422e45958a26249a2b6c8251f51156e2ad819b03ce06bc2ac86a70ac301b40d7843118dd156e0f3815f0d6601b40d7855906de17c48c28f3b0cae197c33484090b8218c47f4455986de021c3f945579faa2df229ed0a323fd05a60b4853d080a19ac898453d82d20fda28ed0a3046108464988af0835f06bc036853d0dba12942aa8578821703840858ddc81ef19e407b41af8a3a17bc0d7806d0a7a1294108454583ea3cd229ec51d03ce17bc03687db004e1df229bc5cf1bb5148e6ed85cf171114760368847035e376c2e792148a0f38cc775844c89fb0b4c1af81f51d02031c08244e9855e06fa273c1911c66139a0d7cf9f00da211c0d7806d1cf20f8c0f385ef18de416c3ed445da0c62ad20d7c06d108e06bc0f3806d0d3e117403681e7035e41fc27e86a102de00b486d8c6f09ca13a434c840b097628ca274c69f01fe12542748e2489fb1a7c18944e989d2194c65d832715690d4e58f924f06a6292466c8d8d17210d4e57c8bf116ca3b6c49e41af835e0d4a272c99716250d361cd81f303ca0d321a9c02d03ce41fc27e90db18de40f441988310f5a3f842838353108a14c40b090b122e10d4e86d83530d9213944cb8ad915d9141e637830f03cd13f60f384f189f631ba272cdcd052d135634f845d88ba115c242445d8d32102c81f841908ba12f625e8a3288bb07cc1a683ef0456113222bc333109d10661b683b305da03b44a28a32876719ac51943ab88161a6470d85c1033235ea1cdc36d0fa20bbc076916286a7450c56a8e6715b10d361b68ee722c60ba2189d1d5055e1bac242840b06d20ecc160c19b0ab50ae637583b682c70da40b142ad98f627aa14bc2ad1449092e162835f05e6092c14b42ad96ae0a7c5f44297858a0d7c179901906a5080e16391aa83cf396c0d7c84700d90436583852d133902b634c85be80db01b4056831300da02b42ef8544815b02b4036869f021a06bc1b681e6835f467c086c0ad021a06bc2f781f51e6a461c3349084835f01b414b40f78cf619f459140ad80da03dc18980f7015a01b434f81af06de079e61985cf071e30c20d7c0f7015a06bc0f381ff8be22a3a0f3c6e90be201b45fc82ab0f5106be60f80f780da177c2eb8ccf015a01b40d785f101ed06be1b785f10bae177466182ab03e209fc043867481ef2a3c14b40ad81ee01b418980ad035e41fc1b180f70d6601b43748b61244d06be8cf80f78bae177c0368ccf0bae177405686b300da03dc374810d06c62d84661410d8bae01b409b40f78bae02b4036907f0a6d02b616080ad00da0c4c016869f01ee1ba48cf89c508d102b6036802d0bbe175c05686a109fa2ae40f38b8b162e333c666895918e614b44f1832723aa2f9a056c0ad0bae01b455c40ad8bae177c160806d055a0d3433e81af015a298c69c81ff18120da408641af869a1a7c10182b908d235fc4f280d303a2409c8c3865b0aaa1f7c0d742b98bae17740368a571a4a2eb40ff82b8871f3684234434d8bae01b40168b16864f08fc15a8fd706ea2a343d787ad0532408c37d87bd047646d418083a70ada3bd2160c2c1200d0c4e61985d3186d0b0603685d72002175c0368313052e46642eb85df00da333c016806d0d3e11a436e85d7162e27940e882c1230e17bc7f343138bae01b44c982ad80da0a5c2eb85df005a2c5c66782ad058301b46668be703ce07fc5c542ad8bde39ec1578d7f13ca29b40e88337043208ba14bc5d70bba330a141d23306a5086e2a6821a84f332bc521410da0921a8c069883303121eb4086421b832636c2107c1f511a1080e15780b58cfa1a8c41887a31f860dcc7f7820313ca39fc0e880d3046241d4342406d80da08b405a806d0b0e00b41418afd186a28c461b820f2116086c5e5829b233e0c4c91e8b6884370a0c107832d04363074803421b8506467a107c0b5050630dc518802d15fa2a7c10d81d10dea27943cc87bd041e2f2c57283a90ada30bc8ce82ac841f0a0c54f802d15fa086c0e886f50f2e1bdc4f2919f06d2083c60e83370e59083e518869f185e13ac10782791b663ffa10dc28314622a7c0168afd016a30dc33e8c3500da40d460d821b1796401c8cf82970a4a0ab461d8ae506fa0b0214bc2b50cfa411c0ff852501a62da46a88c2c84374074803919f183a086c19b8cee850701b405a85df0b0e0a0c84581f5005a2c6c66a8a45064e23444ae84fd052e2fac0ff831317190a5e1968c1d06a10a0e05a85df19aa29140168b1b11e623c455e834d17d6)) (q (ReplayFast.packedGroup 6 0x263a064c06d0756415c0fa80e30ce200cc2e981370b0e08b41838d7d0d6e1b0c176820301de394406580c9018e13f434991e3170a0a24156410b83d20e845d081fa80cf042c5d0403380ce00240168b1b006604cc036800900e2141c3f68ce2826700b4004826303ce04ec160827900da00cc55e82b519aa2fac6518cc718ee1604122827719ba209c099424584f239fc6f580d3148a37740c88746827700cc0368071005a002413181e704f22af415a801f01a603846bf82db0fb61e5c35e8fe10f4615dc2838c77048a14942a68cb0803f01c46ee814b032204ec36187db003e47da160ce4b006509166518c7719ba1494122838319620dcc5108b8c84c701b401984570581038e0fa83ab06660bac17380e3121d036e69a85cf1a8100ce03382c1001200cc1878ce2806700240198cc70b9e33542c0895d01ee23c4479802d04f2099c65180fb04c62af415a8fdf1afe1b044f28b3f1062036c06a84b503aa1e8c2d083030eda0a3c0a742638012328c1338033198e257407b82c11fbe20c43d187e906263374152850f171a32c40fc826286270db418c8beb1e122e34132c2c5073100ce004803306a1019e00483508067002403680670066074e71a819d0c3d00ce03684170b26019c2d485e1101608b4019802d001209e41338b1b19aa257447988f119462af452289e51cfe074c0eb80d50b3e161425a86c0826714946584067806600b403682c100ce00240ce86190dfe1a7c19e8b1b19aa2fac66e8c7706fa37cc2928fab07e232c2033c033005a002413c826700ce1a8c41887a3071a00b4004827904ce00cc03386a310621e8c1608b1b19aa25745f58ca3157a333c63b8f090b0639842928b8d0962443c65840678012099c01982c1005a09e4376836900ce2c6c4ae8ca3157a337463b82b5208e0a9429280d3171a353c658406780ce0da422f896a80cf0da43578d630ce206cc03380f3018e2efa033c08d0d0900ce016800904f2164c160806d082e0db40fa83ab210a0bb406980e5115a20745d09203062616a410a85e1015a073c327826704721c64351883310761b643848b1b12ba328c52280fb026604c40558f7300ce00cc1324313858201b41d590850a8a07d41b682ed01ca20749018313001200b41ef819d1636335463b8beb199e33741be8e730a4a11443ea43df805a002413c82c104ce1a8c41887a31636257463b8beb194614947848cb122322e321d5c669058e0b245d0908a8627227c82b877701da0c4a1c6c009005a2c6c4ae8beb19ba328c55e80fb10850c6619686e0827b079c036831902790e2e8b3819722f10c662c38333060e422c8e6831387c6458a0f3c68b03ce084616085d3026d079e09e806d1cb60844004802d0582043472483130632079c48884f513b638d43ee861e83cf14b4293894b18da13d441381e718d50c6633e8e4913ca1a8c0e888311afa3f8435e8319139e14944ee8573104e14c475182ac863319f41ef8322862700b4086867d00e20c4c72882dd23ca0ab2189c6ed0af50c1e0fb877085bb0ad42fd82cf1c1e1f1414a884b03a208c437d8d868583002418c427f8976152c1a5427786fa09dc26684c70f4d09de59484c91681099e8358ca28423084472d8827131e14b42938c6c833b16f40ce4211827a002403683190ba63924345821103ce04da108c0090632174c03682ad027a124c2fd8267131e08441f28eeb0882111c15683190bf604dc4ed816307ea0fdc29881911bb21c340a1838c8423174c016810d1cb604dc4ed9035176e074436189e50dea1f1427a879d137208444884267805a043400483190ba601b4156813d092614b4293924d18d631b413383e51dd61104223816307ea0fdc29881911bb21c340a184f51295099e72d9035176e074436189e50dea1f1427a879d1ca2252c108c707164238ea0f3c61f1c6906be2aa8f8e833b187439b41898bf634aa0b1c65d0cce3d220afcf4f024e3ac209ec00901af035c2ec831881ef00b458d85d9162900260d780f7001217c415586450c7e1b7431140f780da129400480f7035e079c2f8802d055607b45278559177a15147ea90f3045e08c41968445088e04f40af86af0dba0e2a0afc02d1faa01b420b8623073a1cac56e85cf0421002601681af00121ee47cf815f073a03dc902867303ce0dbc2f8806d055610c40f68a4f0ab22ef431f827f214240cc12a82ed004a060426a816302d3102c5ae41638bee04640ce85310e1a436a0afc1af03ce17c407b8673231e04f2004c0f7035e079c1b7806d02be17c415581ed177a147485084450b8a0024318838a82bf01b425281af03ce03dc09ec1f918dd03de0d781e706de01b4016869f01ee0aac2f8822d03e2377c72081891faa1ee4223823081ef06bc15580f70be21ee40f3855900da10c41b7802d0d3e04f429e81e318de058426183f71c6611941e38027089601c4852413d835e03dc036843118de079c0d7815f06de01b40b48e3308ca0f1c3a3844b00e20c1a07bc1af01ee449c09e8623072a46c209ec0f700da06bc0f385f108623e7c1558e190d3e0c4c0b190da81ef06bc0f3855900da10c4155836f0be200b434f813d031207440f180f721e601c428382c11bb631bc27286f50b9e130c3cb8be504ce42b41fa8fe10fea11cc68d40f7835e1a7c016806d0be2079c1b782ab027a) (q (ReplayFast.packedGroup 6 0x506074814086ff187c2e2431b86363aaa1a9c9810bb625d21a7c2231b710d2632e83d686631bb4462432f865e16b42d78fb0865f3dfc2d58f88864f127c66d431b9efe10947c143199f9e10f475f42cf8e9a0b3a0a0c32f06ca05041d843159ed23bfc12e8f76837b0fa425383c503790c463c382ee859f00241674141832e0502175c66907ad0b3e16782eb06223174198851a86230cb418882eb061e1bb412883150d360e4418d4315826e3d444af8313994a03ec58e431186ca0c62187c33109450c1e5c4823f147d0bae19684a313ad0b3e16782eb1cb10c0e11f8a4685d70d941978ed90dda35e4114838a859f0b3c4eb42dd8932325a167c32f09450b062e68ccc84a32f0412842ad8d1a0cd41c34117869e045c40442a597f22aa214bc3831bc10a3e5c3852916e90a268278be284f31ac48474277881a28ca132cbd51275098e153884284a318647dc42458cbe0ecc2039162843717cc24b8669210a3cd2108c3a103f905ae35c816a829302cc0a441fb8dce20020f5c02720b5079e03b8ef683a717e48e141b5818247720d7c6890df90676018874482ab04b40aa416b8d7e20fa0a7c37f19a105262418782827b07ac1cd413b8dd23a1209bd1d902320b2441a4115833e2e7207fc21b23b503de30f923e81c70f6c4a540d785861a6c18e8217062a19cc08a90d521bd03561b283331cb6032e0748fd8819307cc02982ee816b103425e40ad81d24052036c29b1a79019e1c18eda806712b4224401fa272248a004c02d0066174c0338b1700da02d400480ad027a08b400f40098066174c033802d162e00cc03380ad00da002405a802d0192079c06581d3060e08b45878b1914f62c1c5088d890a4a20cc4188b110f5a204c7f08827163e17ec751853102ca05240798e6b15a5032e05a806d00ce02b4004802d0d3e074c6b640c9805a019c01985d3162e00b4036803300ce02b405a80c9240a161c0fa83ab01de422c6be9057021a0f8c36182ed1dce08548f281cf164e2c7c11c86a3106620e4409870716322c1c5088ae90bf620b414d91c081931a7c0778d6c816b00b403384e4815b019c00480f680cf019c01985d9242a02b40f380670cfa00cc2ec806d156e331405a80711c96032205ac0670066176405681e7016a05ac1878e4e816b019c01985d9242a02b40f380670cfa00cc2ec806d016a01c47258ab7198a03265f282dd23ca332a05ac0ad00ce19f401985d30bb2002403686a3106223ac55b895711d2331415a89e51afe00f406a80c9193a1bfc0ce8be5016a332a064c7a301f620ac18181b5051e053c3b685a10b0a12d42d240ad815a019c01985d9242902b6056806d0192032c033867d00661764004806d02d6102c34c819d01ae3314665903f05ea10645f281ed059e0a6c51f40c9815a01b406480cb88ae04f2064c03300ce17640648cc50cfa1764036800905ea1a8c41887a317ca255c05a8ccb033a3274784826517110326004806701ad02d62fd8ec6815b019c909803280cf01b406580b50cfa1a7c11680c91cb605bc83f8c6f08ba038c09b811b00ce389432984fb01fe0c9c0564137861e1212071c0c900da032c05a845d045a396c83f83070cfa1a8c6bf89e51066034c0e887ad1afa1b0c809814d01c604ce63a8cba81c7038c2948a3506922dd2071ca3d06922e1a056cca109da32ea033c0ad0816085403390d2819301b4065822d0b0e02d434f80e303ea0eac8458d7d07c61b0c17680ef090a032483f8ee7042a09440e740ef875607d46be86c305da1adc18385870ce202b410a8e76819700241f080b580da032c0f380ef045a02d400fc01f01c21f6c35e810b8aee06545df40b580da002407781d3045a19f4019869f016a391c08585251e6e209c188813320420a6c1678e3082671bb44a3410b929613d463540b580da00cc06581e701de00240e9810b060e08b44f28d7f03a2034c6be86c32026064409980b5026e39ac736813b1cc504de33e80330d4620c43d188330f5a00b41a9813b052d02d66bf80d30d0a09c405a413380da00b400481d3045a1a7c0d78827067a39b4099852511a628d44a584d718d504ce4a985491931042e03680cb03ce03bc00481d3060e08b433e80331576136c35188311fc22ac455589210a4a2acc4138ac11d460a942988a8b02ca03cc73540ef81de00cc2e980cb00da2ae415a81e7003e034c07082db0fb61e5c35e8fe10aee14c46668e651d46153466940ef819600cc2e98ab9199a399407782470fda152c27340ef92b20ad4476867d06fe27946bf86a3007a20cc41887a31b4e327c06a80fb10560c0c0da828f029e1db42d08585096a20a2065c0cb00da07d41d5836d05da039484288ad1742151435e810b20ae038c019869f01de085405691e502664084723829b062229dc6ab41338cfa00cc01686a3106620c441e87ad1fc21e8c3568133026e04ee1be83d2826f0db473183531492273484e413386da39b45f48bef1246315414b40ef8cfa00cc2e9800900da03bc1bf8be7033a334c66690fd148103be33e80330ba6002403686a3107a1ab4077819d17ce290450b8cd281df19f4351883d0d5a20c43d1836d0ba6327c5f3895914823994784829b132231541d240cb80da0eac0fa80e30ce203241088587060e35f435b86c305da080c0778e770196031c8f18f370a4e) (ReplayFast.packedGroup 6 0x3ae2019c033012e1afc80140cf84ce336a04bc03306da0352019c6730066025c067813b049503a60df8b7e819f025c019884700660b3404b80cf03ea07b40d1811715960014397839d001233d407441178066025c08b84a50dd215cc2a58b3104ed045e00280331662033c0fa8bcf001233d41ce83e705de3e9a067c005073a0b340198673012e00240d186e905ce19ac332865f1b062d8482081cb19ea033c42380e987ce2f3c62e8306819f0b34019809705ce197c82080090cd6045c8724097859a025c162896d05e600cc28d800903ca02b650c90e4812f001400480330a3633d41ce8189012e0bcc0f982c5059a25b40468e0a812f0b341a682cd015a07344b687d1239a25dc0678005073a00cc0f08673001233d407483f3079e102472f8c5d0b6e025c85381dc81d3001401981e1059a002467a80ad0fa225b456581cd239a25dc067839d0c3e1714122821f02bd032e4be893712ea260c8dd891c815b0b3406580ac81a303a463340ad859a0d3405689f5059a008c06840ad80460b240e68119058e19a401981e1000a0b8407b83c50812422c5e78c5d16e202b450e8253069e100a13bc00921c9094e1ce91470ada0e747d48cf515ba0e642ec854915e9078637282ac83bb0e740048cf516922d3478b8b50839b0b3427b834c822f1fb42a5834d079a137a019c2cd00660b144b6907e80670b341a68033073600141ce8117072241043468fab21b6376c3038132837f2f6c5858a371b1a325209eccd706062e3a084c3871be637e2019c005073a042408b803303da0e2413b4033805200cc1e283d1211600141cd839d04a604f408482ea822f001418c410980660f441e2908b000a0e74204840d094e002428c8bcf09d633d41938fc480670e4401983a112d900ce0e682cd073600cc0ee8391004e00a45d083c907b200141ce90bd0cbe1f440e88319037e111c1148117198e33140848fc70c563e9208bc1e110063f8432890db1bb604cc08b8c6e83c328ac1608cd483bb00cc1e58009073637ec82e4033859a00cc0f087d1000a25b41cd81dd03ea00a4129839d027a0bae1a8820f8b9a376a0eec58d069217020e6c005073a00cc01c82cd00120e6c0e683cb05d60d943e1820f19ea2f040ee436587ce0732175c0050ce637ec91f91cd0dde25b485441cd800a129c1ce8319039a401a0f0c66b05d5077627c8fc8806700cc1b2400783ba001c0f0413d827a331a1b2c3c7094e0d9480341cd839a3eec2178fc08743197c85e438985ce197c1c4439b87221cbc28c86208733289c5cd4391801241721c5c6830d9a3bec425438799ba37a466c43659cfa3f4c7e784231f990d4e1be8b1c869f088c5b942ef85de33221a5cf710b2e3efa198c54b09c10cb65d98d33180634dc8998d28864b484466d43199272493a188c0091782350c6058e0f16850c3e0cc834a860f3efc7ca8cd7060e0bbe1ed8c7885d3127c1c342cd9cb6146c06a40cf819e046213bc009031318640c440db81b632fa0afc15f1f5109164be8937130224744cd8982837f0ac40df41cd884610747de40ad815a0d4a0decb4d01f633e20c4cbc11f5503560048e58815b177c2ee8972800b02b419680d522ce001403882cc828f34dc2fd8d2e81b7036c2e985d91a55035606a80ad815a0d941968330827b42b41c840d78aba035a056c0ad03da13c472d41098bf20622083cc8f1a0d035e0838fb68193324c29689fe815b1d3406b832d06ca0bcc056822f0192428a083cce70a1234542998cfc81931af41db40ad81ae02b4064832d06ca02740c990750315035e19683650dc200141968b7b019219cc1b282ef0cca197c33482c71d2e041c0e680d7090a00241284033878e00ca056c32d000a032403780ac820f10241a740c9865a492c0028e5b065a46cc1cd80c9061d035e1968365000a0bbc5bd8e5b01da0912064c409095a113a056c365062100160648005015a0d941968ed9045230741778b7b1b5a154c8e540c9865a396c0028365019203a4527810881930d340118073000b0cb41c58c1d01920e2c4d080d7064a001206bc74d019246f406480ad2366035c192810681930e2c1968c1d015a0cb41c580c90cca4234584800481930e2c19680c9027a0d940568feb065a02b40a381f5061d051e34c827681930cb41b280c905720e2c19680ad037a03a40a341bd865a02b458484f90379032615780c907160d9419682e901da03940568673069a412c584810681930c64064439196662e9c68b8a5516ee346a18cc2e107160d940f98791031d0326157832d07161f4432f8365015a441417981cd0cbe19ac5e784f9146612bc064831887171d340568e5b0dda12ac2a98578861f2dec11982c7043103260648f1c800b13e400242f58af618dc25542cf863210fc21984391d7906f625383e7071504de6f6904b005502b609b832d015a0b3c1b282ef04520edc04e9189032e05060a28cf0826f02b416780e901da01ca056c30f026e0f9c0fa8137059e40740568c5d0e9a0d948d98119065a307406481bd0012129c17a413786ca050447282cf015a31743a6832d183a04dc253831900120bd617a8948871b0eb43ba858b0b123b9a17acc4116060e1c771414182821bb4275838c82830b3c17a82cf028231741c6c74d094e0e2e6348319863210bc21b8ec4870f3194613849d189d))))) (q (q (q (ReplayFast.packedGroup 6 0x351453785e721f208e41d2819f2022096412d8a0703023bf2061c0db018501b6002800700660cd403680e901920394087811881cb07d41b585f3042243440f483e5011609f2064c005001200cc19a800701d201b467a822d0232032407780e5164a291c8648ae081d30014019833500da001c0fa81cb01d2086c08c40e9800a01b400381f500660cd407481cb0436043e0048cf50192045c6f088510d5a043c1d240e9800e00140198335001201b467a822d023203240728cd7148e0a6c1d287bd0f821eec3d687071fc203a4316907109362c0a072c5fb19ad03260048c1115ee04dc2fd86831ba501b60048033066a001c03680c901ca08440838bc119be0b141af800919a20d4c33f86cd1092214440986ad1e2a29ac51b8f571ce608e422d901102ce294a083c00703ea084409f40e5801200cc19a8cdf001200cc19a80c9020e00140198335000e07d403680c901b60e3430c811703ea1f8408280e5058a002419a900f1ab2086450c916f078a175478f8c63184e116c623411780122d0c1888a6506fa432206dc00703ea0b141af9035045a403c17b40c981920024065c033066a337a064c0db022a001c03681f5020a0b141af803306660cd410180c904320f940654115800e07d408282c506be00cc1998005045a07740f040db80da001c0fa8105058a0d7c0198333066a030c06d805301930024726835520220dcc11c80c91bc2212442888130d5a3d5c5a4897d022a280a06dc03301860d7c00381f50666080c10c80cb80660ccc1af800703ea041416280050ce6422c7fc86670cb617cc57f8e4d008a42ba064c0090191030e00381f5020a00cc1998fcb206901b6002803300120cd45f64007800a00cc19a80cb00122f040938cf5000e351469f8d33182a2d346a58bc50b0639cc33f8ad11bce21243d68d5d19d212c428583411a21001e01983350196036c0658005001200cc19a8bc1024e0e7467a8619066601b40f68f7504ae0b5c08b80070b9a00245e0897916862eec18886830576212442581a70f5a1bec68f8ce91e120534679824721c9001e0048cf517820cb46978d291c562ecc4ba8b3b000e21242c18e7305761d9c3d68d5d033e0d14035850b0186056208bc335000a045a036c00919ea2f040a38119022e01b40968a651a7608fc0e34127819600140048033066a2f04199818f037a08e40938d451a7e34cc60a8b4d1a9619fc13d412780660cd406580db000a00cc19a83330196063c0de823900122f040d181bf038e041c093837d0311049e33f8de702be049c3a141c7968634ec341827a837f34bc6948b3b0b0641c483791fa837b0b1471441a38012045a0c7c2c506be00245e08147031e351469f8981182a2d346a5867f21f20df40cf8de7140e08e48849010831f051c162835f0012063c84d90e4831f1734064412d8b9a2eea08bcc0b0b9a300a036cde110a21ab42e68bb314ba01b4601410f8536291a067c033066a4392065c033066a002466f818f0396032c067865f0cd20b1c1648f4906d610240158087021d03b60048cc8819f072c06581ed06d60bb40768163022e033c1f783c91235033e0678033031e1134112837e822f00cc07bc33504ed033e002818f00660cd408b81cb019607b41b582ed15c6058c0048cf5019e10247738215039e08e4096891b01ed058e0198335072104b6333865d214224ba093c19f1405045e065800900660cd40e5810783f2439207bc107164a335c6f385fb19b5033e065836b03da063c34c840b207e03dc1768127019d03de20580f6819f063c06581ed06d6102c34c903f02c607341768dad0495032e0028009031e00cc19a8333022e068c1ce8cf5025a032c00283350666105c2d482e50456089c10e8acb019d04de0048c1115ee28b414f8b62819f033c0df412d800a00cc19a8009034633d408b822b073a082c08c82df043a07cc0f281d1028e04dc0c740cfa38a4084067829b025a3cca09bc673081605a409b85c5097e15f42fb840b1c12113429883d90da2441c2cc41a38066045c16f82e320320a0a093c4f71dcd04660048a73178e352c60c8b5122d2491a08bc1cb06da00140198335001206f467a839d031e0ccc08b8215044208940e3812705da0b240e68119019609148e29021019e2a1414d812d825a3aba093c0e50496046406581270489045e002803306660cd40e5836d001206f467a839d028e063c12982ed01da03940b4811901960ac411881a3238a4084067829b06263d32065c11701962c944c14253800a36e420482b122c601bc118424b8d32102c519844d00a625120d1c34b1ea63e8c0d08acf034509168b687b71ea506f609f8244828f00240a381bd1a66297459d8d3718064324707413f86be0b1483f81dd0066092c1bf8105058a0d7c09f91310ae9092e00290ae848b00141af82c503ba00cc199810503c2063a121c58120bd07865738e811c9a01bc8574127824e04bc0928e9e824f3a9c0938f4483bb071c14141638816058c12141cd8cbe102c1d941bf9f163cfc7d18ebb1f2a00c48948d84831f00cc19981bf19e2072c1b68fb5031d072e019833501a906fe1f384ab00660cd41678c68837b300c59d837d1a6d051e0a38d32834706f44c04189934a14b4585415f92fa045c6f38974822f25f44c085fb1305025e04b8eb708563eea04bc437083a) (ReplayFast.packedGroup 6 0x12aa01dc03b017f02947b1403b9f0a00ec7a58119017e3d6c003855f024a10d47cb87150bfe084678d8f62823300ec0c88f4a817f03cc755403b807605bc003855f024a084426784cd1efe3e1c05f8f6303561d7c888808308ea046205fcf5b017e00ec0b7847d01061c6c03581590a06405c2868f808423001c60e803b02de085c3eb87210422020c7bf8475043738cc7c0421782de001c2af81250bfe06ac7b142118776106c01d855f024a38548d4840107fa469c7c185a9091e3e047c48f630ef2095c0918f7904b6496c7bb420f9f2e028c3d940699d5604940344139a11242cc1fe8019020103ce0628045027203ca105c2411dfd03ae15a80eb2059080e2b48305003507f6002892a83f7131420741f98996133c7c381991e9507d609c81a083e710a44508f96824b04947b1412f88763e12092c12f024907be23c8d26825f04bc794812b1f0904be0978eab02360314002872883db001407840f3800a03ca0f5c0bf1e9507a67bc8f631ef602741d141e598a23d6a092cf85024a3d2a07ac00501e905862658f84826710fc7c2412f825e3e1208cc6431f01001e002845d0232139400381e5242a371c3cb86f702c20a2400382570266396a0f2c391000e0584144811909ca07a40f2829b06a241e400381610512046427281e903ca0a6c1a885ef052a1b8c31e85f7000a11740e887c50db6436a0f4c1610512001c12b8e5b06ea41fc14741e582c20a2408c84e5000e095c72d83a50f7a1eb4099d07f0266363414741e38d0e0df43008e8c823300b408c41dd847e07262fd8343062e1aac3238851124505866378e5b000e095c27d40ad9702063c0fd86190159001e0b080071cb631bc35883911dc20d441b486e71ac648545c0820e82c30e440b08006822b0454424416198de07741a881611cb607ac0e4900703fa07920e4c1610baa376a0b0c6db045a1a343ec8161039242842c7892e8393396c1b78167039225ac35341c9847214c4099921506a2139412190da82c3396c1b78dc50fb2001472d8161039219ac91b91728393396c3ec816102ca1a3433781e3039207bc49441c983c6396c3ec8161045a1a3400286b10cde04cc90a835109ca117486d85810d060ad42fd81c90cda3f74258808710521c0413a88211092205414a862d20e21b2c3bd856308de2f620e4c6670b1a45ca0b0c1c902c2078e0f189f682c31a3433781e902c234020e4c005039207ac16a41c98cd21a340e4892e83d33f741b78087032a062a0f2c2eb242907862c08de70c920c5a0eec0071cb63b843588c6e83a725044e380d9153d073e6fa8aa8839b06840a281cb809e068422385210fbe03841f3881d2405071e021827115e615c20e0c4a90197360c25540138026032a0dfc3f3037e088c19741bf8b563ad20dec0bb036b144c3fc41b381f629dc5a041a38d060bfc89c9038831f0ce470c41898c5a11bc2f2401f8d06007c17f40cf819e244c386891482c70704002820082bf0e7401c404d809a2bcc85b82730ae1053e240846d083d047e6b88f13029e047c0958e9a829f3c4c53a8e92828f067c769413f9efe12347c34137923a253407889e9011e01fc489412d8d3639e410b831e822f0abc1c9809c8027004c6a4825f1e5903de27c80f707ce045c2538fce82231ffc3118110824f1af436183b682331f6482e411785d2348416e8c6480a3014410041158f321eb411d8ed722f9043e16990a4800f001c51e410787d6474a07fcbd1060103be5fc8c2881d301640da40e5866e0272068c9ad028503261b484dc815b0aa4379406d8dda15dc0cd809c8067012422383e8800f14a451a4005800a490c1c880e5000a4554002800700121a4c626918d21c90016074800501fe42ac002c00901d20014162896d05e6079405680ee800b03a403680330fb203a403680330012001482e87ef21c90016004905d0ce60014004806d01d200cc1d782c301de0db447289a123f2079456580c9108e2fb412891c519b6053c14d8b8f18f2335c66f81d32265032608790e501924172036d0ab01d201b44b6800901a24172036d0ab072219cc077836d03661b7c074800900da041c0fa85f5022a1cdc2a8862f0af10456565810f094a32d4872410f87ce317407b813d1f35041e00480e901de0db406882e6820b1a4476e40ff8fb200ca07bc2ef187103be07480ef00661f6406a40ef81d21cf406a40e9866a0396004905d063a001c41380f681a34394335865f01fd033e6b9842b1ad1032e6a48f2281932fdc2c887ec80db0db40684007800a001c0368033066a002467a40078012032c0198009000e0cd458e4007800e00cc0b183350012032407282bd019e2654298854b168203ec65240e5806601b419a80db80122e3a064c03306660cd4004895e818704941d3406d80661acc00383350ce600240e5806d1b0607e463f406d800e072c83f86e90f0a15da003c03306660cd4002800703ea00240368d45130230545a68d4b0d06030c5e280c91782383c15d884910a2067c3d686ad140e0a7c1b690c114dd03265e28b4d0d06161c1168a6f053e1ebc35586fb10a23c248a48ae10a6a33e2061c0c90186041c08a40c9800e07d408282c506be00cc19a8005001201b460a8d4b169a0ccc4c08d450c322f0469f8e0f0b06212440980c9208a06f2064ce0f10a21ab4424881306fa)) (q (ReplayFast.packedGroup 6 0x3e1c025816f01ba3aac03180ab1ec5012e025851700663bfc0ca8f871f0a45c406e85211ec63aac4d78f7c809706547c38f85024a3fdc80b84631efa3dfc1dc8f6308362982019cf6300663e1c05b8f6300663e1c0138f2902f600647c28199009500ce2288081004e3ca47c28125014a05ec2b48019035600cc3b08f7d21d2343c7bf844500f9020675580a300c501f61e682a3202e0cc4254406380c63e02038c0271e5206440f28f6280c73e140138f291d5600c409280630e1e422485981211e963bac7be8d0f1efe405c28181911eb6249c7b1405580e23aac02a823280e3095c00c807d088e01c418a900f049d01c600c844700e2012412b82291ef2096c7bb81630b3a13bc255407184ae0064038822901063de2038c7a1045d015609980711d5608a47bc80a7004e3ca401b80550e36020412b808384b640647bb4055803201c47558229088e01542548f79014e009c79480370abe06447b18bd11e9501560388eab04523de405380271e5200dc02a82570106020202ad089003201c4755807d00a9020e0138f291eb6049438f86d502ed015600281c5045206842238055004e3dbc08385ef07d22eac1e28f811efe469c0b08f870336061c0f440718032049402f8f970e3a1c3c38a90890bfe44bc7bc825700aa01c47c480831a463dfc04c83b914a1020e7c4859b1dd63e040418f7f08820f147b58ff481070efc04c4071824a18d415884ad073e157c0d68f628033009c794801901723d2c034c0bb006900667c180271e5200dc0928f8500e202bc00c80691d55006600c80710092020c22188bc81073e0c23d8f831efe3e1405480271e5200dc04187250c3605247b140af884238cc7bf40719f0602a40138f29006e04947c084710ee500667c18f7d085e3e0c7be8125004e3ca43b1871f0daa02a450d801903dd01a623d820e80a7009c79491250e7e444423b8d92809b009c6548f2880670f1c019404b804e3ca405d8f4b00963aac055819d02aa1d4c7be811902b1012e01381451e963ca405d812503423df450d8733216647d48f78f7f098a3fb2020c0b1141100ee0cd8f87004e3ca40928f63032602c47ad81710a2606ac6cb8f54805f02bc1bb814e804f01040138f4b005e3df47c2803b1b5a3aac21a804a808300ec00382411dfe1c542ff80271e96157c0928f631e3600d60c88f5a804f00bc7be803b000e157c0928053018e3d6c06280271d5600d403487150bfe09047b18f1b1dfd009e029803b03da01c40268f7f0076009c020820a818b00bc7be80bf88663e12029c02f1efa3e1401d8053086a02fa029c03b018a3d6c02980bf817e3aaa029cf63005e3df47c2803b000e157c092805300d5012e01d8125009503160ca8f871f0a13340178f7d007604947b180bf1d5600d40048202817f011407a406b806a006a029c7150bfe3c6c105404d8076090477f83f31f0a001c2af812500a63d2c267804d027e3d8c03580b7832a3d6a035c9b11e35014e7c2802f1efa106c01d81251b5a3aac7cb870f2112343c0cc8f86809b3e140178f7d0836001c2af8125099e1fc43bf402f9f0a00ec092802f1efe148477f8eeb1f02013475581f903e50136026803b03da01c46ac404d807600144e1404b9f2e082a017c02f007607f2017c03b041603147a580c71eb60f14020844308823aac7c1802f02e63d8a020c0c51e96031c7ad80b7000e157c09281fb020243343b0821080773e14003812500a63df40208f831ec6157c0b780b303561d843b2861b21d210b401d804b1efe07e4104404b8096405c250846d1f0100ee09280531efa01047c1803b1dfe3d8c0c08f5b000e157c0b780b303561d8488a80af1d561d7c849850323da07d2025c481043501060298f7d1ec6001c0b7855f024a010475580ab03561d8488a912c808300ec77f804b000e385470b8041088a032c04640419efe014c7be83bb1f0a017401d8eff1ec606047ad8077030a012c0b780071c2a385c046804d04e209bc56f85711ed23ddc7c38041036e343c3e985a101e607aa026c2570abe049470a8e171ef202c40d5876121d21b5c6878f87009a15c47b4826d00823ddc0db874e80a700ec77f8f63030a012c0b7800700a606c403581cb1d5501ae7bf855f024a02ac0d587610bfe44540358f6923e210a47c2406b8fbe385470b90fb04d601347bc8f77027e0e02029cf6302de001c2af81251f0602cc0d58761222a014c0358eab06364242035cf8300a63dfc2418f63000e157c092816f01663e14210821680a700ec77f804b000e0f140298eab088615ec03986bd0822038418583ec80a73d8c003855f024a05bc7c180b303561d8488a9091025e3e0a01dc00702de157c05f8eab1ec600ec7c1812f01460494110403b80d63d6c0c18f63017e3aac01d8f7d00a6001c7c280a302de157c09281b11efe10a4110c76f1f2d06c622091eb1662348c1c784aa80d73d8c05f8eab000e157c0928f1b0ec244540998f96805f00bc092843d041e3e5c238870f1f0201ac8f681198a063fda05fcf6302323e0c003803b1efa02fc7c2816f0abe04940d88f7f0842120c10bc13903eb03cc7a541398356133c09c875c8363110c0d8411980763df4223811903623dfa08cc03b1efa07d47a5816f024a001c2af80bf088e3d8c0d58761219a3e1470b84cf23de3d6c0c183e7227e) (q (ReplayFast.packedGroup 6 0xc47ad803500f6122400d806b1d56064401b403580663e0403d80151efa002c244801b00d63aac1de8125082e11145308f7e806302ec0b8851318be363c7aa401b802a3df4005853100663e0401884c500363aac01a803b1efe103c20983cf1f0a00dc28c81911eb60bec2898d5f196500ee0b0800a806b1114020401b8016006c01a803a808305847bf4035882e009c7948f85024200d47a5403b802a017c01d403580663e040c891af00e100c604a801500623aac01a803b9d563df401381251f0a052c21a8940806b009c79480151efa00fc0058125082e019438a86031f0a15a427f403180663e0400a8f7d077a002c0928031082e11147bf8a611f0900c60188f4b004e3ca403480311e9600ec7bc80411f120a4c01a404180663e040058489004e3ca42b381910abe3d6c0b881b480770a1401ac1971ef500c604d80331f0200547be83bd004e3ca401f807b024a02e4892801d00363aac0298eff006a00c47bc4035808608a47b481b7010100c600580331f020a147bd803b0ad23e1200dd00d0e2a013200ac0351e96009c794800b006244948668761002a049402080950356157c00d84170951010600580351e9600c40138f29017200cc7c0848900f6049433180a501563bfc0e68eaa806313142698030806b010401a8eab004e3ca40198f810b2a002a020c01500663e040058489004e3ca47c28569008201240de8f5a8093012400d8417019a01547bf83c5201e00aa02acf85084e006a020c4c5099600c68f58f7e80373e1400a800b004e3ca40928e151c2e15a400b8eab088e006c0d580a51dfe00c4290401b9c2e1d7c888801b0a4238540138f29001600542b480171d56111c018c1c10fbd006e0138f29001600542b480171d5606840a28eff0fee006c0c881868037111c02a89ca802f00c400d911702ad00560138f2902de05ec2908efe801700cc7c080271e523e1c7c2800b090e12047bf8f83002e0054755803100361c3c85980411efa11043f383c51e9607ec89240419f0e00cc7c0800b090e3dfc2408f83002e3e140138f29002a3aac018801b0e2217f41de83dd08a6314405b40159f0e00cc7c0800b090e3dfc2408f83004e111400a8f7d033200de0138f2900663e040928f4b028a02e467880a31dfd005e7c28027082e10fc755801508663df200ac0830341002e7c28f87001610fc75580151f0600640458efe802b3e14005843f1d56105c7c38027002a031c7be40159f0a10cc005c0151f1202647bd8f851f0e00cc7c0807b004e3ca40058eab006202ac00d80570e221c54142828b222217fc7bc8037032a3bfc7ad826902e205543ef8f7c801700547c480991ef63e147c380331f02009c79480410016005c1428f79045206540cc8f691eb6051405d817100ba06847be8597077a317c7f186090e7501760138f291f0e00547c48041032a3d6c0b880bb03323d2c7c281251f0600642b789a31dfe04e47be80bf1efd002e7c380331f02009c02c800b00ba3d2c7bf80af1f06006477f80bf1efa11b405440af80ba02bc7bf40419f0e385470b80b3014a02c47c18eff1ef218d40e384ac802f3e1c00a8f8901323dec7c280271e52005c0b880b6802f00cc7c0807b22064444369875d006e3bfc87687cb024a1d4402083ff0abe3de47c18567088e005c7be4037804e3ca4092817b00321fdc02081a904ae3de41cf8122802b02647bd8f851f0e00cc7c0807b004e3ca409285f7052600547be80c51dfe00dc052817b0032037402b8eab034205148d28f7f00ba0efc821848b037e1d740208f7880af015c06540dd804e3ca40628eff02f6029400a8f7d01323dec1498f851f0e00cc7c0807b082e03747558057085243b47bf819d0fce3d2a06ec417018a3bfc00c8027002a3df47c28f87018f01240398145234a109c7bf40c5802a3df47c28f871c2a385c062841701ba3aac0458f830fbe031c29040dd809e10ec2148f831efe1f7c2908f2b06de06c2062c0991ef60a4c7c280331f0201ec0138f29018a3aac02b80310156032e830801a818b00547be80991ef60a4c7c28f87004e385470b80bf1efe01740628f830fbe148422380c786de10542b884a8818b00cc7c0807b024a02cc2b780630ea102fe22187e70281005604c8f7b05263e140198f8100f601ac755801500b2002c02e8f4b1efe02fc054846d1f0602be22288c8815300cc7c083bd004e3ca401f812507ba1f3439c80df014f05c401a40a388ea35d200acf85086600cc7c0807b1f0a02647bd829300d63aac1ec8015016602940588f831dfe3de40218271002e1f1c8448f191efe11141148f69076a494200bc0331f020ef40138f291fc6165c3c98f68802b00cc7c0807b052601ac75583bd004e3ca401f812521da440c24586d50f9644043ae83dd08ea3bfc02180dd20ea05bc12b804114363de400b8adf002a3dda035c057086a02ac830806a8133066c7c3408b9f0a009c20b842d084233c47be8f7f01071f9c0a2408195be3dda00cc0271e5205ec00c407d8c721572025c0dd1b0641d2019c0271e52012c7ad80bb00663bfc0928eeb1efa01f4047808d02de008c50d84630e66140c3b5407d804e3ca47758f7d00963d6c0198eff1f0a01f4011804308c63aac281843518a23d8a03ec04b00663bfc04580270e8d018e0b78520809700cc77f8451032a) (ReplayFast.packedGroup 6 0x19bc02f802511ae04ec46d402591ea000c01288c10a5a21e202fc00300250146001802910da011e29688b2800723d40018006808b0a6c0f1401780ea01e40224011868e2292001c16f00520244008807700f601e42af86e500060dbc0288ee11c3a017c13680691eba06047978f65008e3e742bd84170256005c0d58ead0ec2111c36a8c5f1f3101a6233854f0dca15da02fc0511dc242d403a807900be3d047828e3316f201a403581670a2e14546fe8f0703223ba426988b711ee22a447e88fb11f20de42fd81e080d7119c7824069904e119a02fc6e50aee017c0ca81e680bf0dbc0c5805f02ce119a02fd1210a2e14540c880511c6637f477088270c3e4284719807508ca0f542e588ed00be23840348a1f1dd901a603a84cd09a63c3202fcf011e2216d4787405188d645fc359825514d1000e03d8079000641dc1c2400380520014001404789561d5a001c0030dca042a001c0030dca38744238577032a1b942bb836321ea011c0c290750332050c08f80511241011e476807700ea01e4778824d0c3a3bbc2d68ef880072234500805f0006011c469807700ea14941f3888311d6232c47181d907b6059c7ac81c31de5011e37280770072147c4768069008e238446588f311de209c0b3841307f217e430c8f6080d301d403c88811166236c46c8811105e3d5a023c525119a175447f40038dca011c2af816f0122000c03b832b114e370c15b87af20461bec44c88b511c21a241ba87ab01fe40b202fced114020d8c372804680a301d403c885910a6215c6e187b102063704408804d90c200e44314047916a217c47088a71b861ebc37d8f0917e62262022c81121ae0ea2014c98711e900960b6846a802714ac294886e8017002c7cf82af008a386425186eb0236049c32281a11cf2004c1178705008e00a4252844504021194012903f02d2197403e83f5092a01aa009c0450236004a022c2af013a065c201400b855e002c11a84e9022e01141868213046e386402691e100a20832026c00b09d2045c3114045855e0442005c2af0236013415784a300be011410f800b00d20e543ff850113f227cc5a58445092a16bc7d74069843e0abc8ae84450c460cba02fc11b14e2046c157804d802608ba022c00919a100ce359815e805700ac16892068027088c0098321237d004e11280330026088c15c403380be004c0228223044a087c10a8069006601348a88500809b002460e89871afa03dc83a8a47047a01b42424033843e01c40048223044a0014022801300d241d44c38073009a00cc7988f391e4e097c8e34073802601141128005130e1bb40268d9b1b3a1b12038c223044a049a034c069024e38f2036c06d0d3202d2036c69900de102c01584bf061e46e202fc06d130e017c0098225104501b610c8223044a049c73d40138446087c1b3835d049a0da487b86bf008a08940028987013a0134009819b0aee471c79c406b8012035a022c16b044a011410f80690f0d00c64968031133901a660e800680cb17342e88c3680c7001455e405f864a484c90c405d8bb2334201ac167006900ee15a87352059008648b85f10dca0b5c0c7893505562e543228a010b260f9c4a080e30cde04ec01d8825073a017472e802080bb092404b84130b76039a02bc5fb06fa41c415a8683109221443cc881310521ab481685e5078202f41d3817d0e95015657e87d9005a30e2029cedb1855013e1c181dc809b00244f4404b9402001a024c9bd000d010e372800680831acc1b18e1d20fd00fe01c8006804318d431784a5009601cc53880211cd100ee37489c48073211c01c85ef108238142a783f48073265442385550bde1ba401c84690e5e22e417c82270f5100e623386e90bde154c0cd8039032a00ec73d80050ce207fc127803f0c46010431e82f51b320dc4334835a80831cbc2f786e91cf607fc12780050ce206540cd81990c4600e431e82f506e200241ad8669230e01041e1403f8aa607fc01d8005205e39e417c812d0012066401f8041935a05145388c5d025204da01fc005067a08ac068403b8aa617bc00285310a8e261c1579005114611a46ca81f70bee01b40ca819b0332188c0728073043a39e48f5901d1b5e317408f8b37019e074a01bc1670bf6299c3bd823908a200d67d99010806727a4140403181b229ea00dc18b12d6006a017d0f5000d00a601480230401009e7848b471b1900661be8e8c802b002461c400b9ec6005400c8eff005e3df40278031006a3d2c0058755002a3e0c7bf802708423e12013c0331f020efc87480151f0600ec875400b802a002c7c1856b0166009c79481250ec2029c0d54035802a002c7c1856b0166009c7948125006a43343b08da4806b009c79480b9005e3df4018800b024a44946cf84c5226e3dfa017c01500323bfc0058f830ad600cc7c08489024a11b40178eab085e02cc25087e50bfe1e240d54031801600547c1856b016600cc7c08489004e3ca420b80311efa00fc1de846d09421f8c3e583dc806300c47bf8417002a006477f800b1f0615ac0138f2908863e147558063002d00c620b801500323bfc0058f8300663e0409283bf00623df47c284cb21d61f5c2ff806307fd00c60198f81077e002c00a8f830ad602cc244846d09421f8c01d90e921d5006e20a808c802b3e1400a8f7d00663e040138f290016)))) (q (q (ReplayFast.packedGroup 6 0xc0401e8179017606dc1038007006a140c8f680a10ea6160c5d180690782357201ac93f006a28ba014c00b14620154001801500521acc1b08e1d000d00a65b38029186e180417886c70b522dac01ac36f0006005470e8619015a1c4c0ad40298b5200543378dbd031e2e544a08b530bee43e46428a230a7626a2005c00b00a9006601b8a78801700a400c8c310016173461b400b800a0bc412b80151b7a25040058039152100a600c8c31000a000c00a866f06fa173461b8dbd128200a470790f91092212c0cf87990df6371c003898b231e28040298a888053001400a80191862173461b86e306fa000c2fb86070c7a0a541d287bd0f32371c55d401984ae19fc01f8c370c0200a414d80188053005401f8c3700521c2c42882970006023c83e8b53008226d2014c015004e023c014894120fa26d401a804b185500d615a801505e21b1c001882b00821c4a014c0210029009e00a8005130e2a42001c005012e00540148c37007e30c45fc86c3004e000c04782a5153a2aec55386070cfe14945508935039e39cc6f384510a5a08e401a898a812f005401482f9186d00a60028003005200de00a8329020a2a8a014c0031576000c53c808f15221b0c35e86b7006e30c46b18a0b0536390c0018a9d000e000c5548029002900de0018a79011e000c5488593054a41c44248813004e1b0c54e8b4f0a5a00dc4c54027804e17cc00180050d86005435b88c1186230dc2e68aa721ea2a8a013c099012e2fe40478003002a00145488a8914162aa404d8935157629e45008ed11856009c4a0409b811e000c0028a9106f2005461b829b074a1eec7f0913321ea2a9a04cc00500062a8a04bc6c3002a1adc7488c37011e000c35e800515222a245058abb047e0a6c5468bf314f1000e047802d0d861adc0018c310d7a358c51880970d861adc0018c31002a3a4461b829b00aa078c7218c4b21ea316a04bcc3b012b1b6c00a40298d3e209c01440038b262fe461d8003011e005404a8c37126a36f44a08039802a28c4003803915fa0764500873101f630aa04ac0950d7a00545f9800314620a6c0ec875b15f902560478bca8007000c003401b81f60132001c0030ffa0052001c6c3002a1adc4608c370b26023c00d8afb01de308c4638bc9056a17ec2c0907106fa1f14026884910a2076c0ea87990d5a494c001404da0e244e4421401b986a013436180150d6e230461b8525233e2bf46168bfb0036022c0b38b6880531494014409186fa06ca047c9870029022e3418383002101268f2800680170ce400540398fb200e2016c039005a012203fc2391c5900b6016803880931f645f6403980122fb4048808b00122fb401c92030cb6012201ccae900722fac002800917da28945f485fb012a025c1b98007144a001454990f5137a3b445008be70cbe2f7c2c18bd7218a2f848c889b901e20994047807e812f00e45f58be90bf60014574868315260ad40048bed0d9a212c00386fb1da2280449d882b17bd025601c8beb0d8e2ba454982b516ae0c640ee408b81162fb45f280392239022e045802f17cd024636d8bee811700e45f585cd17c900e6003803917ca022c5f385d1108e2f2a045c2f9010700245f64081a1c21bd202bc007104e4392001c00300ad0076001801c80fb000c3a8407b8006027a03cc003219501de00180e880eb000c84340738006419a038c0031b4501b6001866280d7000c0ae40698006168a02fc0030e4501460019064809b164c40b4047953e0f6c55540299cc61b6c659402586c63872010ced1000d005e326830880271a0c6ea4011822a248a001c009005200440238002802300440098017000a21f200bc0130022000c00b852b1109005e0098003002223d403b8075002e214c0cf80d902fe1d648118b5f0ffa21fa00bced111e9004e00388f500263b4400b87fd10a9005e47a8075004201e4009801710223b4487a88ed0f023f846c586db10c9005e00b80251da20132012c07500f2054200bc017113a36f442a4017926a0cac43140138042000c47a807700ea01e40cf80d9002e34b40bf875920462d7c00989350072226a009c7fd1139000e00188708023004400188710a4e14b446a4011802614ac00888271ba2004a008c011002614b446e40138022000c43d8827002621ca010c0051119004612b88f500520094008805100be22bc45f890d06f214ac481803904f2211c4828abb1ace36f4010405f804a0044028802900be01a4036852b00d501b603b807911620d1c461406b80ee01e40358347117609e4445406b911209e4003406980be009400880511b8614b4452405f804a004402888f500f601e43d88659100e17b4476806b00d2017c17c88b080d74814484852b04f22402034c893007e224202fc8f50d1a017c29589bd1201017e03b80790be635f40e8880e80a3000c03b807b00f221ac43b887900be17c43d88659100e17b443a88ed1afa48140e8880f10cd0046012807b00f2014441688190d560044296805f800600a403b807910d60d1c4364011802200a4459401180f601e441688190d5601dc00840518006017a012c00300a20094009805f11ea000c03d8079105a206432c86a5109a41c4034852d10e61ff4434406991ea000c03b807510de235c44b832b10b600140cf888d01b205fa02fc8770a5a2362012c36111ea) (ReplayFast.packedGroup 6 0x1e9430086070de220a415089a70f1a1e5485f859700e21c5c30d85650a0a14bc0a9803c80a302c404282b500a201ac6c585ff0aca212442581ab0f321bec13140c5856a1a0c24885391c1e2124425879910521bec8168843023a01dc3b081aa810b15fc1be82b50d0642e46e681a316822ca47c681d503b2076c424820701621e6481682a700ee1e3c0424037806642e439887c50eb6016401b4003800627aa018c9d900620df401640bf99ba173401a40bb8a62029e05085768113029c0034047808e1b3c044400b8136028c05080068013002c00440b79172002205ad0b5001102be81d8008815b2e54004401180220c62055c9bd001102a687a8008814f146c00440a3a0520022050c6e50011027e3488008813b1a3c004409b8d1a002204cc01117fd025e0088bde805b0044016409580220e72047c011180102360088a968117004454a408980222a6a043c011181d020e0088a2880bb00242e6805c80ff0cec004405da1ea2c5a02bc0a506b1013e1b180a506ad011e008898d225500a65008008804f0044016837d14f5000e00180090db631ea001c0091da200440048005008600b400190f5108e009c0238a7b1242051c55c4003808600a4001804786460044021802d190a0432001c011000a1a040168a7b12420df407d819f0166005c5ce85410f7e1eec37c86fb035e3f8409a830105fa02bc7078003057e0a4402f4027802200b40138abc80871f6400440298a5a001c293802918d5010601f80628053002437280a70aed009e4ae8c85163500960238ab6804302948c240098012004602780068013035402b8089000a025401280ed00120084043809701b60264013809b06de149400380ad0052017404e8681002100960418021010e002404b80db0132009c04d82b706de17cc021829500fe0722010c0830012008414d808d004a036c1bc82b703ba0252012c2cb012a018404c400980120092010c009004a00840248095010e0224016910b011d0086046800901b6015c0128089011e00841b7808b01290086013802101290026041800501aa002404b8041013e009a020c099000e14940508040813f012404480db04ae00fc07681d9013e381a046c005012d00ae052806880470ad43418ac4801300ac1b18009014a028c33580ab08ca008c04640a3814a3cf2046c08d0315021e015802680c30d8c021837300c20d52032c5fb124641bc3bd402b80560024052402b80120d8c0c58007010e02a40328069014600aa00dc0a50035013e4c38ff1032a013c06a40618a4a029200bc0171681000e0308002816713cc00140af87f2000a056c5db0005006e202801a81570fdc00d40a98a9e006a053c54b003502960b3801a8147130400d40a18d62006a027c04f0191007602c801c80330df43de8019074d00260048dc880af002402b409f801204f204ec0091949026e004916a8133002463c409780122afa04ac00919ad023e0048b1c8113002466f40718ba2000a034c455003501960b2801a806f02c4143803680bb09fc00d405587ea006a029c847000d013e1548fc303363fc2022cd510035010e2fd83a51d1a1ef43e0864710261c1c0c44015802a0fea020c0151b0500e63448db6806f124403e40358092332a00dc277130e006c7364021857a013a00dc0051b7e006c0108276803700d400d803f1955006e00d8053000d006e021801b007232c46568045162100d600d803904ee001c372804100a600dc3ec803480a743d413b40418072006c13b86e5006e24d473740358b260222019c2b506fa1e6a00dc0070072006c0208a1306fa0ad413b86e512a603f40d98a4a8037014c02082770dca00e44a9801b01fa00d4595803319c100d613b84310dca03f402a89bd0cbe43d401a405584ee1b9401c8953165e00cc672403584ee1b9401a836f007215dc89885cd00aa2cb40458d0880ab09dc372803912a62b5c5c98033856a024200dc01b04ee00d41b780390d8e0e7c02a803311810156001803900aa0df403240558006015402e80658bb62cba02ec2770dca00e44a982b50bb606cc6724055940209da00dc2770072254c6818b2b00aa17c4682801b1402338202ac03904ee00d41b786c7073e3874019c4670065014e13b8035000e1b9451d81130cc2480a025c0b100f1010e3ec827680831ff413b4037806e371a01ec46108fd00e60248e62806f1e5c7f08a771b9900d6636852d13b900be05880508053173402e40278012291a012c00919b5005600480070d7619bc4a390e48007000c01780148007000c619401986fa1e943de8849203e20ac1d28dcd1c1e0a44058854100f9004e2688070800702540018c3a80171acc0124003800600a40028018800700a40058003002a19bc009800514162a24021881a802700a40058003006a00fc61b8601052e004c4248851000a1eb43568a0b004e45d40f88e4502ea0dbc4c5403587060af4014800b0cfe00546188065006a30ac0028dbd141625045ca80fb0bee0c0489c8ad0806b012c00a40298016005402a8029006a00fc3718c311b7a250401b80fd185500de2bf8383056a19fc76d91ad0f4a1c2c3cc87ad1aba214437a8b5f0ed212dc56881d5051a181c050403580aa00a41c1833f056a0bc4005867f0d8e16a461b8601052e004c424884b0f321eb440986fb0dea08ec3b48da705fe)) (q (ReplayFast.packedGroup 6 0x255c01680010069003e0218009162a000e001805300e1000600090e2801b001c345803d124200340148023000600fc0078015156d003e001803f001a00941f3803d124200a401180430092011c04a8fbe801b001c4238002801300fc001c03d000601244b08043000600b4006800912b6245c885892c8013002400380032406198405a8322801300340048049000600144908043005a001c014896112ae252c2af816f125a21744a882b506fa1a0c01b801903b61e64409902d12b601342e6801f00ca299c22c80b903710036001895c80130c8c001c0050086003400780130006001c050801b0142012458f82b50f4a1e6416c81d11026329c07d8cdd19a602fc05b80af124a336430c81090be61f7c7ab8eed04ba2922001c003001a01240078b1f0026329c15a811b13b200b40698f0910562e441b980070012394c1b1804f014a372c0c6400f801e004458d800d005a014470780010016333a008c007001e0034001802d014200a40548011056a01446c58091193d0046050802d162e1d0c492811d0256029c0cd8f52801f000c016804901a6046c018801106fa2c1c2928044801b0074024800d05e20082006c0070006034c050868b001a249408f400d801a01bc050800301a615dc0ca91f6801b009c0038029003a01240018017133e003c08d89d901f6008c17880d3008a003200bc01d004e03ec0038029004602ec00b4027800e00a4558402381662ac200ec04314f5000e0018043000a29ec0038029000a010c0018049003a2aec0108ac114fa2af43458ab10bf6248c424884b10261bec033882b1516192c15985e50bce2aac22d823900ad00860138ac0803b000c0318005003a000c0248023000e173401040238116283c563829b000e02ac010809f03c629fa010c0ab0152027c564808d00462a0200ec005005a000c0218a7b0042000c00e80070152008e011829b1419008e0f18ab88043000c0248ac0803b0104001c0030059003e05089248007004c00e8003000e010c0248b1b161e1a040108b191636008c508829b021a0284583800f00c1008e08686b3016a017458a402180222b4c11d87971fc2248c58c401d8092000c0218b1e800700b4010902d0f321ef43cb87a3056a01240118007014200a400180a3003a197c784882b17220dcc873402390860df40614021a05a1e5c3d182b505ae046c02480070052007407d8f091056210c3a48b9106e627ac1b18023096602940878020804740b43cf870901f604c40d282b50f2e1e8c415837b00721a243f486a90376169c3f584d9091a16cc02f401d800e157c81687990f7a1e5c7f08ca71946237c07586831b9a383c1be829d1bc2007429f8505052206ec02f401da05a1e643de87971fc203ac6e68e0f06fa124414883a500960e9a00dc09b0145003e32f80a2800300043038043163100060008607000a2aea006c0951ea50006016800f00b60034000857f056a183c30086110cfe0df40428843005e01fc3de882909a2004c035400f80020ad4308802d06fa407c07580230f4a1bec3cc87bf0dea0e940be800e801b000415a8dc70f2e1e8c2d6901f0059000600680010c0e0262009c029000d003600086010c0e0032000c5a90d8e000401f81088003000415a86070c1e1804308867f0026006c02d85b1040a00cc421803b20461c0437a902d03ae01546ab802b09a20304754801d0e7e12e482980df0a561902015cd570a6212c464289e10a0a00aa02ac0010cfe1844300860f0c0e004c00d803b20461bd40eb805b0b6208140198843056a1c0406084b1205a0a6402c8f8d0a62141403a80550772119202cc2a700ee01ea01dc67f0c22183c000805b0b620814019884306fa1efc42583a7074a373414c82b50aca00ec81687970b4a13442828078807704740be807c80670df415a87a50e161bec3cc882910a21efc37a902d017a37341d383a503ae0a6403980750c0a12d425c85650a85006e1be82b50076008c0d1853102fa159400d80a71a31006e16b826113fa322c292801a8027000415a86070026407c02c8bae80270df415a860f0c2219fc2d880330f5e1eb481186fb0f7a210c1d382a7002500ce33f86110c1e000402d85b1006600f4036893323fa01a412c8d5680db19fc308860f0002016c2d8803306fa181c0288dcd175e01a6298837d056a4504870814d0f7a20a48bd84b100d100ce15a82d900661cc485c875b0f2e0a6437b85a50182134403681a700f214448a08b8880270df415a87af0d561eb4811870110a21ef481680bd1b9a0e9c00983a480b31e9437d87990f5a1efc04040018c0e18042fb8001001a023c0568082801b00fc0434001856a1804308867f06fa022402c8001001a024c6d387310df6077c3df86d7072e0e92044c5f70c02181c04b8089013a0df415a860f0c2219fc042901f108616c407c802f0a6201fc3de88290962138a04bc2b50c0e183c30086110bee025c058402f9f1a00bc6ab4097807e0df401e80ad1232221c04b40b1807a0df44bd890b012f0214415408999ee00fc0568a4c80d7025c33f837d00d618042fb8ca3015a28e2042c6fb0f7e01fe1d3802f074901ae15a8dc70f2e16b471f4051856a212442588510f321bec35682db22ee210a01ec07f0111003e2bf808503aa076c05880c503b20df415a868300a2016c0078da70716) (q (ReplayFast.packedGroup 1 0x240058001000600f44ac4003809200046698cc3005a00340218b1721c617dc08480ad14820764398800701f600a464f40018006003c004803d001a) (ReplayFast.packedGroup 0 0xa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34898 : (runProg 6 (evenMask 217) (s34898,get4 s34898 0) p34898).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4009 := (m.poolC true [11, 41] [2] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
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
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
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
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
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
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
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
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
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
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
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
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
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
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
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
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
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
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  intro h28 h30 h42 h46 h52 h64 h79 h80 h84 h102 h106 h108 h116 h117
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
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
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s34898 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3763,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z915,Z5050,Z915,Z915⟩,⟨Z1789,Z5640,Z1789,Z1789⟩,⟨Z2830,Z6360,Z2830,Z2830⟩⟩,⟨⟨Z268,(R Z4211 u102 102),Z268,Z268⟩,⟨(R u7 Z1132 7),Z5322,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1981 7),(R Z5731 u102 102),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3030 57),Z6680,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z515 u15 15),Z4651,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R Z1364 u28 28),Z5448,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2267,Z5822,Z2267,Z2267⟩,⟨Z3325,Z6968,Z3325,Z3325⟩⟩,⟨⟨Z683,Z4901,Z683,Z683⟩,⟨Z1564,(R Z5541 u102 102),Z1564,Z1564⟩,⟨(R u57 Z2512 57),(R Z6064 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3527,(R Z7591 u28 28),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3827,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1001 84),(R Z5231 u117 117),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1823,(R Z5657 u102 102),Z1823,Z1823⟩,⟨(R (R Z2876 u87 87) u103 103),(R Z6436 u108 108),(R (R Z2876 u87 87) u103 103),(R (R Z2876 u87 87) u103 103)⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),Z4371,(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨(R Z1205 u20 20),Z5355,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2052,(R (R (R Z5757 u42 42) u106 106) u117 117),Z2052,Z2052⟩,⟨(R u52 Z3079 52),(R Z6760 u108 108),(R u52 Z3079 52),(R u52 Z3079 52)⟩⟩,⟨⟨Z550,(R (R Z4789 u42 42) u106 106),Z550,Z550⟩,⟨(R u84 Z1425 84),Z5474,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2347,Z5850,Z2347,Z2347⟩,⟨Z3376,(R (R Z7078 u80 80) u108 108),Z3376,Z3376⟩⟩,⟨⟨Z771,Z4961,Z771,Z771⟩,⟨Z1614,Z5561,Z1614,Z1614⟩,⟨(R Z2608 u116 116),Z6144,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3570,(R Z7696 u28 28),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3868,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1038,(R (R Z5272 u42 42) u106 106),Z1038,Z1038⟩,⟨Z1845,Z5678,Z1845,Z1845⟩,⟨Z2928,Z6508,Z2928,Z2928⟩⟩,⟨⟨(R u1 Z402 1),Z4457,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u57 Z1254 57),(R (R Z5381 u42 42) u106 106),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 Z2126 121),(R (R Z5773 u42 42) u106 106),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3204 126),Z6864,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z593 u80 80),(R (R Z4839 u42 42) u106 106),(R Z593 u80 80),(R Z593 u80 80)⟩,⟨Z1461,Z5500,Z1461,Z1461⟩,⟨Z2418,Z5867,Z2418,Z2418⟩,⟨Z3425,Z7158,Z3425,Z3425⟩⟩,⟨⟨(R u65 Z843 65),Z4985,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1677 1),(R Z5582 u117 117),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2660 u116 116),(R Z6220 u108 108),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3617,Z7777,Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z159,Z4027,Z159,Z159⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5303 u117 117),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1897,(R Z5702 u117 117),Z1897,Z1897⟩,⟨(R u121 Z2958 121),Z6580,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z467,(R (R Z4555 u42 42) u106 106),Z467,Z467⟩,⟨Z1322,Z5429,Z1322,Z1322⟩,⟨(R Z2237 u108 108),Z5790,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u126 Z3294 126),(R Z6897 u108 108),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u79 Z629 79),(R (R Z4867 u42 42) u106 106),(R u79 Z629 79),(R u79 Z629 79)⟩,⟨(R u126 Z1535 126),Z5518,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u46 Z2455 46),Z5996,(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3471,Z7382,Z3471,Z3471⟩⟩,⟨⟨(R Z890 u20 20),(R (R Z5015 u42 42) u106 106),(R Z890 u20 20),(R Z890 u20 20)⟩,⟨(R Z1736 u42 42),(R (R Z5609 u42 42) u106 106),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u52 (R Z2689 u20 20) 52),Z6292,(R u52 (R Z2689 u20 20) 52),(R u52 (R Z2689 u20 20) 52)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3783,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z938 u20 20),Z5055,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1794,Z5644,Z1794,Z1794⟩,⟨Z2837,Z6376,Z2837,Z2837⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z4259,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u7 Z1141 7),Z5328,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1992 7),(R Z5738 u102 102),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3034 57),Z6713,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z522,Z4683,Z522,Z522⟩,⟨Z1372,(R Z5459 u102 102),Z1372,Z1372⟩,⟨(R u46 Z2299 46),(R Z5828 u117 117),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3337,(R (R Z6997 u28 28) u108 108),Z3337,Z3337⟩⟩,⟨⟨(R (R Z701 u80 80) u110 110),Z4931,(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨(R Z1577 u15 15),(R (R Z5545 u42 42) u106 106),(R Z1577 u15 15),(R Z1577 u15 15)⟩,⟨(R u121 Z2541 121),Z6092,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3534,(R Z7596 u28 28),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3835,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z1008 84),Z5241,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1827,(R Z5662 u102 102),Z1827,Z1827⟩,⟨Z2888,(R Z6456 u28 28),Z2888,Z2888⟩⟩,⟨⟨(R u7 Z338 7),Z4387,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u84 Z1219 84),Z5362,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R (R Z2078 u72 72) u102 102) u103 103),(R (R Z5761 u42 42) u106 106),(R (R (R Z2078 u72 72) u102 102) u103 103),(R (R (R Z2078 u72 72) u102 102) u103 103)⟩,⟨(R Z3120 u108 108),(R (R Z6789 u80 80) u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z557,Z4799,Z557,Z557⟩,⟨(R u84 Z1429 84),Z5481,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z5855,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3384,(R Z7097 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R Z779 u15 15),Z4967,(R Z779 u15 15),(R Z779 u15 15)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5569,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2613,Z6172,Z2613,Z2613⟩,⟨Z3579,(R (R Z7737 u28 28) u108 108),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3882,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1049,(R (R Z5276 u42 42) u106 106),Z1049,Z1049⟩,⟨(R (R Z1865 u108 108) u116 116),Z5687,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R u57 Z2941 57),Z6532,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4473 u42 42) u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1271 121),Z5411,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2193,(R (R Z5777 u42 42) u106 106),Z2193,Z2193⟩,⟨Z3231,Z6885,Z3231,Z3231⟩⟩,⟨⟨(R (R Z597 u80 80) u108 108),Z4847,(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5504 u117 117),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2427 u15 15),(R Z5871 u117 117),(R Z2427 u15 15),(R Z2427 u15 15)⟩,⟨Z3433,Z7206,Z3433,Z3433⟩⟩,⟨⟨(R u65 Z851 65),Z4994,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1694 65),(R Z5587 u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2664 u116 116),Z6240,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3633,(R Z7793 u108 108),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4063,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1105,(R Z5307 u117 117),Z1105,Z1105⟩,⟨(R (R (R Z1922 u69 69) u102 102) u117 117),Z5707,(R (R (R Z1922 u69 69) u102 102) u117 117),(R (R (R Z1922 u69 69) u102 102) u117 117)⟩,⟨(R u121 Z2962 121),Z6600,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z478,(R (R Z4565 u42 42) u106 106),Z478,Z478⟩,⟨Z1337,(R (R Z5433 u42 42) u106 106),Z1337,Z1337⟩,⟨Z2241,Z5795,Z2241,Z2241⟩,⟨(R u126 Z3304 126),Z6905,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u79 Z641 79),Z4877,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u126 Z1542 126),(R (R Z5522 u42 42) u106 106),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2461,Z6012,Z2461,Z2461⟩,⟨Z3491,(R Z7491 u28 28),Z3491,Z3491⟩⟩,⟨⟨Z897,(R (R Z5019 u42 42) u106 106),Z897,Z897⟩,⟨(R (R Z1760 u102 102) u106 106),(R (R (R Z5613 u42 42) u106 106) u117 117),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6308 u80 80),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3801,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z943,(R (R Z5212 u42 42) u106 106),Z943,Z943⟩,⟨(R (R Z1814 u67 67) u103 103),(R Z5648 u117 117),(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨Z2843,Z6404,Z2843,Z2843⟩⟩,⟨⟨(R u7 Z302 7),Z4291,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1148 7),Z5340,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1997 7),(R Z5744 u102 102),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3048 121),Z6732,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z529,(R (R Z4741 u42 42) u106 106),Z529,Z529⟩,⟨Z1389,(R (R Z5465 u42 42) u106 106),Z1389,Z1389⟩,⟨Z2308,Z5835,Z2308,Z2308⟩,⟨Z3352,Z7035,Z3352,Z3352⟩⟩,⟨⟨(R u79 (R u71 Z742 71) 79),Z4945,(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨(R u79 Z1585 79),(R (R Z5550 u42 42) u106 106),(R u79 Z1585 79),(R u79 Z1585 79)⟩,⟨(R Z2556 u117 117),(R Z6112 u80 80),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3548,(R (R Z7648 u28 28) u108 108),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3858,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R Z5248 u42 42) u106 106),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1831,(R (R Z5666 u42 42) u106 106),Z1831,Z1831⟩,⟨Z2912,Z6472,Z2912,Z2912⟩⟩,⟨⟨(R u7 Z342 7),Z4411,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1232 u72 72) u87 87),(R (R Z5373 u42 42) u106 106),(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,⟨Z2083,(R (R Z5765 u42 42) u106 106),Z2083,Z2083⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6839 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z569 u28 28),Z4812,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1433,Z5487,Z1433,Z1433⟩,⟨Z2401,(R Z5859 u117 117),Z2401,Z2401⟩,⟨Z3390,(R Z7118 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R Z783 u15 15),Z4972,(R Z783 u15 15),(R Z783 u15 15)⟩,⟨(R Z1655 u80 80),Z5574,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2626,Z6188,Z2626,Z2626⟩,⟨Z3594,(R Z7753 u28 28),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3886,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R Z1073 u69 69) u87 87) u117 117),(R Z5288 u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117)⟩,⟨Z1871,Z5693,Z1871,Z1871⟩,⟨(R u121 Z2950 121),(R Z6548 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z436,Z4491,Z436,Z436⟩,⟨(R u121 Z1279 121),(R Z5420 u102 102),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2202,(R (R Z5781 u42 42) u106 106),Z2202,Z2202⟩,⟨(R (R Z3235 u61 61) u64 64),Z6889,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z606,(R (R Z4859 u42 42) u106 106),Z606,Z606⟩,⟨Z1485,Z5508,Z1485,Z1485⟩,⟨Z2433,Z5964,Z2433,Z2433⟩,⟨Z3443,(R (R Z7253 u28 28) u108 108),Z3443,Z3443⟩⟩,⟨⟨Z864,(R Z5006 u102 102),Z864,Z864⟩,⟨(R u65 Z1701 65),Z5591,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u52 Z2669 52),(R Z6256 u28 28),(R u52 Z2669 52),(R u52 Z2669 52)⟩,⟨Z3642,Z7822,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),(R (R Z4083 u42 42) u106 106),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1118,Z5311,Z1118,Z1118⟩,⟨Z1928,(R (R (R Z5711 u42 42) u102 102) u106 106),Z1928,Z1928⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6632,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z489 u106 106),(R (R Z4577 u42 42) u106 106),(R Z489 u106 106),(R Z489 u106 106)⟩,⟨Z1341,Z5438,Z1341,Z1341⟩,⟨Z2250,Z5801,Z2250,Z2250⟩,⟨Z3317,Z6920,Z3317,Z3317⟩⟩,⟨⟨Z653,(R Z4890 u117 117),Z653,Z653⟩,⟨Z1547,Z5530,Z1547,Z1547⟩,⟨Z2488,Z6032,Z2488,Z2488⟩,⟨Z3503,(R Z7535 u108 108),Z3503,Z3503⟩⟩,⟨⟨(R u84 Z903 84),Z5030,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R Z1764 u102 102) u106 106),Z5624,(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨(R u126 Z2813 126),(R Z6324 u80 80),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3809,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z969 u67 67) u87 87),Z5220,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z1819,Z5652,Z1819,Z1819⟩,⟨(R (R Z2872 u103 103) u117 117),Z6416,(R (R Z2872 u103 103) u117 117),(R (R Z2872 u103 103) u117 117)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4331 u42 42) u106 106),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1196,(R Z5348 u117 117),Z1196,Z1196⟩,⟨Z2041,(R (R Z5753 u42 42) u106 106),Z2041,Z2041⟩,⟨(R u121 Z3058 121),(R Z6744 u108 108),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z543 u67 67),Z4778,(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1393,(R (R (R Z5469 u42 42) u106 106) u117 117),Z1393,Z1393⟩,⟨(R Z2342 u110 110),Z5840,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3359,(R Z7049 u108 108),Z3359,Z3359⟩⟩,⟨⟨(R u79 (R u71 Z749 71) 79),Z4954,(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨(R u79 Z1595 79),Z5556,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6128,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3564,Z7661,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3862,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1023,(R (R Z5268 u42 42) u106 106),Z1023,Z1023⟩,⟨(R u52 Z1835 52),(R (R Z5670 u42 42) u106 106),(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨Z2924,Z6492,Z2924,Z2924⟩⟩,⟨⟨(R u1 Z389 1),Z4437,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1244 57),(R (R Z5377 u42 42) u106 106),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u57 Z2100 57),(R (R Z5769 u42 42) u106 106),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3199 126),Z6849,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z574,Z4825,Z574,Z574⟩,⟨(R u84 Z1438 84),Z5496,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2409,(R Z5863 u117 117),Z2409,Z2409⟩,⟨Z3417,(R (R Z7133 u28 28) u108 108),Z3417,Z3417⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4981 u42 42) u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1659,Z5578,Z1659,Z1659⟩,⟨Z2655,Z6204,Z2655,Z2655⟩,⟨Z3613,(R (R Z7765 u28 28) u108 108),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3999,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1077,(R Z5299 u117 117),Z1077,Z1077⟩,⟨Z1877,Z5697,Z1877,Z1877⟩,⟨(R u121 Z2954 121),(R Z6560 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z452,(R (R Z4539 u102 102) u117 117),Z452,Z452⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5424,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2213,(R (R (R Z5785 u42 42) u106 106) u117 117),Z2213,Z2213⟩,⟨Z3261,Z6893,Z3261,Z3261⟩⟩,⟨⟨(R Z621 u15 15),(R (R Z4863 u42 42) u106 106),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1498,Z5513,Z1498,Z1498⟩,⟨(R u79 Z2440 79),Z5980,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3454,Z7312,Z3454,Z3454⟩⟩,⟨⟨Z882,(R Z5011 u102 102),Z882,Z882⟩,⟨Z1712,(R Z5601 u102 102),Z1712,Z1712⟩,⟨(R u52 Z2677 52),Z6272,(R u52 Z2677 52),(R u52 Z2677 52)⟩,Z3649⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4111,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1125,Z5315,Z1125,Z1125⟩,⟨Z1937,(R (R (R Z5715 u42 42) u102 102) u106 106),Z1937,Z1937⟩,⟨(R u57 Z3020 57),Z6656,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z493,(R Z4607 u117 117),Z493,Z493⟩,⟨Z1360,Z5442,Z1360,Z1360⟩,⟨Z2260,Z5814,Z2260,Z2260⟩,⟨Z3321,Z6931,Z3321,Z3321⟩⟩,⟨⟨(R u46 Z659 46),Z4896,(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1557,(R Z5535 u102 102),Z1557,Z1557⟩,⟨(R (R Z2504 u80 80) u110 110),Z6048,(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,⟨Z3519,(R Z7578 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z907,Z5041,Z907,Z907⟩,⟨Z1773,Z5631,Z1773,Z1773⟩,⟨Z2826,(R Z6340 u80 80),Z2826,Z2826⟩,Z3752⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3775,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z917,(R Z5052 u117 117),Z917,Z917⟩,⟨Z1790,Z5641,Z1790,Z1790⟩,⟨Z2831,(R Z6364 u28 28),Z2831,Z2831⟩⟩,⟨⟨Z269,(R (R Z4215 u42 42) u106 106),Z269,Z269⟩,⟨(R u7 Z1135 7),(R Z5323 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1984 7),(R Z5735 u102 102),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3031 57),Z6688,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z516 u15 15),(R Z4659 u117 117),(R Z516 u15 15),(R Z516 u15 15)⟩,⟨(R Z1365 u28 28),Z5452,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2295,(R Z5824 u117 117),Z2295,Z2295⟩,⟨Z3326,Z6975,Z3326,Z3326⟩⟩,⟨⟨Z684,Z4903,Z684,Z684⟩,⟨Z1566,(R (R Z5542 u42 42) u106 106),Z1566,Z1566⟩,⟨(R u57 Z2518 57),Z6068,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3528,(R Z7592 u28 28),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3829,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1002 84),Z5234,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u52 Z1824 52),(R (R Z5659 u102 102) u117 117),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R (R (R Z2877 u87 87) u103 103) u117 117),Z6440,(R (R (R Z2877 u87 87) u103 103) u117 117),(R (R (R Z2877 u87 87) u103 103) u117 117)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4377 u102 102),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1206,Z5356,Z1206,Z1206⟩,⟨Z2055,(R (R Z5758 u42 42) u106 106),Z2055,Z2055⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6764 u80 80),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z551,(R Z4795 u117 117),Z551,Z551⟩,⟨Z1426,Z5476,Z1426,Z1426⟩,⟨(R u62 (R u46 Z2351 46) 62),Z5852,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3378,Z7083,Z3378,Z3378⟩⟩,⟨⟨Z774,(R Z4962 u117 117),Z774,Z774⟩,⟨(R (R Z1627 u28 28) u30 30),(R Z5562 u117 117),(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨(R Z2610 u116 116),Z6148,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3572,(R Z7701 u108 108),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3875,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1044,(R (R (R Z5273 u42 42) u106 106) u117 117),Z1044,Z1044⟩,⟨Z1848,Z5681,Z1848,Z1848⟩,⟨(R Z2929 u116 116),Z6512,(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩,⟨⟨(R u1 Z405 1),Z4459,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u121 Z1265 121),Z5391,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2128 121),(R (R Z5774 u42 42) u106 106),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3208 126),(R Z6865 u108 108),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R (R Z594 u80 80) u108 108),Z4840,(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5501,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2423 u15 15),Z5868,(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3427,(R (R Z7192 u28 28) u80 80),Z3427,Z3427⟩⟩,⟨⟨(R u65 Z845 65),Z4990,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1678 1),(R Z5583 u117 117),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R Z2661 u116 116),Z6224,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3619,(R Z7778 u108 108),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4039,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5304,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R (R (R Z1919 u69 69) u102 102) u103 103),(R Z5703 u117 117),(R (R (R Z1919 u69 69) u102 102) u103 103),(R (R (R Z1919 u69 69) u102 102) u103 103)⟩,⟨(R u121 Z2959 121),Z6584,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z469,(R (R Z4559 u42 42) u106 106),Z469,Z469⟩,⟨Z1325,Z5430,Z1325,Z1325⟩,⟨(R Z2238 u108 108),(R Z5792 u117 117),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u126 Z3301 126),Z6898,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z631,Z4869,Z631,Z631⟩,⟨(R u126 Z1536 126),Z5519,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u46 Z2456 46),Z6000,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3472,(R (R Z7413 u28 28) u80 80),Z3472,Z3472⟩⟩,⟨⟨(R u84 Z891 84),(R (R Z5016 u42 42) u106 106),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1741,(R (R Z5610 u42 42) u106 106),Z1741,Z1741⟩,⟨Z2735,(R Z6296 u80 80),Z2735,Z2735⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3793,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z940 u20 20),Z5196,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1799,Z5645,Z1799,Z1799⟩,⟨Z2839,Z6380,Z2839,Z2839⟩⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z4263,(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R u7 Z1143 7),(R (R Z5330 u42 42) u106 106),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1993 7),(R (R Z5739 u102 102) u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3045 121),Z6715,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z523,(R Z4709 u117 117),Z523,Z523⟩,⟨Z1373,(R Z5462 u102 102),Z1373,Z1373⟩,⟨(R u46 Z2300 46),Z5829,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3339,(R Z7000 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R (R Z702 u80 80) u110 110),Z4940,(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨(R Z1578 u15 15),(R (R Z5546 u42 42) u106 106),(R Z1578 u15 15),(R Z1578 u15 15)⟩,⟨(R u121 Z2542 121),Z6100,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3545,(R Z7601 u108 108),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3837,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u84 Z1010 84),(R Z5243 u117 117),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u52 Z1828 52),(R (R Z5663 u42 42) u106 106),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u52 Z2897 52),Z6460,(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨(R u7 Z339 7),Z4389,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1221 84),(R (R (R Z5363 u42 42) u102 102) u106 106),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R (R Z2079 u72 72) u102 102) u103 103),(R (R Z5762 u42 42) u106 106),(R (R (R Z2079 u72 72) u102 102) u103 103),(R (R (R Z2079 u72 72) u102 102) u103 103)⟩,⟨(R (R Z3121 u108 108) u116 116),(R Z6808 u28 28),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨Z559,Z4800,Z559,Z559⟩,⟨Z1430,Z5482,Z1430,Z1430⟩,⟨(R u62 (R u46 Z2364 46) 62),Z5856,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3385,(R Z7103 u108 108),Z3385,Z3385⟩⟩,⟨⟨(R Z780 u15 15),(R Z4968 u102 102),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1637,Z5571,Z1637,Z1637⟩,⟨(R u52 Z2619 52),(R Z6176 u80 80),(R u52 Z2619 52),(R u52 Z2619 52)⟩,⟨Z3589,(R Z7740 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3883,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1054,Z5277,Z1054,Z1054⟩,⟨(R Z1867 u116 116),(R Z5689 u117 117),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u57 Z2946 57),(R Z6534 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4475 u42 42) u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1274 121),(R Z5414 u117 117),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2194,(R (R Z5778 u42 42) u106 106),Z2194,Z2194⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6886 u80 80),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z598 u80 80) u108 108),(R (R (R Z4849 u42 42) u102 102) u106 106),(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨Z1476,(R Z5505 u117 117),Z1476,Z1476⟩,⟨Z2428,Z5872,Z2428,Z2428⟩,⟨Z3434,(R Z7217 u28 28),Z3434,Z3434⟩⟩,⟨⟨(R u65 Z854 65),Z4995,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1695 65),(R (R Z5588 u42 42) u106 106),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2665,Z6244,Z2665,Z2665⟩,⟨Z3635,Z7798,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4067,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1108,(R Z5308 u117 117),Z1108,Z1108⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z5708 u42 42) u102 102) u106 106),(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨(R u121 Z2963 121),Z6608,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z480,(R (R Z4567 u42 42) u106 106),Z480,Z480⟩,⟨Z1338,Z5435,Z1338,Z1338⟩,⟨Z2247,Z5796,Z2247,Z2247⟩,⟨(R u126 Z3305 126),Z6910,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z644,(R Z4879 u117 117),Z644,Z644⟩,⟨(R u126 Z1544 126),Z5525,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2463,(R Z6016 u108 108),Z2463,Z2463⟩,⟨Z3498,(R (R Z7527 u28 28) u108 108),Z3498,Z3498⟩⟩,⟨⟨Z899,(R (R Z5020 u42 42) u106 106),Z899,Z899⟩,⟨(R Z1761 u102 102),(R (R Z5614 u42 42) u106 106),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z6312 u28 28) u80 80),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3803,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z945 84),Z5214,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R Z1816 u67 67) u103 103),(R Z5649 u117 117),(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,⟨Z2848,Z6408,Z2848,Z2848⟩⟩,⟨⟨(R u7 Z303 7),Z4303,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u7 Z1149 7),(R (R Z5342 u42 42) u106 106),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2030,(R Z5745 u102 102),Z2030,Z2030⟩,⟨(R u121 Z3055 121),(R Z6733 u80 80),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u79 Z531 79),Z4749,(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1390,(R (R Z5466 u42 42) u106 106),Z1390,Z1390⟩,⟨Z2310,Z5836,Z2310,Z2310⟩,⟨Z3353,(R Z7038 u80 80),Z3353,Z3353⟩⟩,⟨⟨(R u79 (R u71 Z745 71) 79),Z4947,(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨Z1586,Z5551,Z1586,Z1586⟩,⟨Z2560,Z6116,Z2560,Z2560⟩,⟨Z3550,(R Z7651 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3859,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5250,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u52 Z1832 52),(R (R Z5667 u42 42) u106 106),(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨Z2913,Z6476,Z2913,Z2913⟩⟩,⟨⟨(R u7 Z343 7),(R Z4427 u102 102),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1235,(R (R Z5374 u42 42) u106 106),Z1235,Z1235⟩,⟨(R u57 Z2095 57),(R (R Z5766 u42 42) u106 106),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R (R Z6844 u28 28) u108 108),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R Z570 u28 28),(R (R Z4816 u42 42) u106 106),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u84 Z1434 84),Z5488,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2402,Z5860,Z2402,Z2402⟩,⟨Z3412,Z7119,Z3412,Z3412⟩⟩,⟨⟨Z811,(R Z4975 u117 117),Z811,Z811⟩,⟨(R Z1656 u80 80),Z5575,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2629,Z6192,Z2629,Z2629⟩,⟨Z3596,(R (R Z7755 u28 28) u108 108),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3983,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1074 u69 69) u117 117),Z5290,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨Z1873,(R Z5694 u117 117),Z1873,Z1873⟩,⟨(R u121 Z2951 121),(R Z6552 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z440,(R (R (R Z4515 u42 42) u102 102) u106 106),Z440,Z440⟩,⟨(R u121 Z1280 121),(R (R Z5421 u42 42) u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2207,(R (R Z5782 u42 42) u106 106),Z2207,Z2207⟩,⟨Z3258,Z6890,Z3258,Z3258⟩⟩,⟨⟨Z609,(R (R Z4860 u42 42) u106 106),Z609,Z609⟩,⟨Z1495,Z5509,Z1495,Z1495⟩,⟨(R u79 Z2434 79),Z5968,(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3445,(R Z7261 u108 108),Z3445,Z3445⟩⟩,⟨⟨Z869,(R Z5007 u102 102),Z869,Z869⟩,⟨(R u65 Z1703 65),Z5592,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u52 Z2671 52),Z6260,(R u52 Z2671 52),(R u52 Z2671 52)⟩,⟨Z3644,(R Z7823 u108 108),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u72 72),Z4095,(R (R Z189 u67 67) u72 72),(R (R Z189 u67 67) u72 72)⟩,⟨Z1121,Z5312,Z1121,Z1121⟩,⟨(R u46 Z1929 46),(R (R (R Z5712 u42 42) u102 102) u106 106),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6636,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4579 u42 42) u106 106),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1353,(R Z5439 u117 117),Z1353,Z1353⟩,⟨Z2251,Z5809,Z2251,Z2251⟩,⟨Z3318,Z6924,Z3318,Z3318⟩⟩,⟨⟨Z654,Z4891,Z654,Z654⟩,⟨Z1553,Z5531,Z1553,Z1553⟩,⟨(R (R Z2501 u108 108) u110 110),Z6036,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3505,Z7536,Z3505,Z3505⟩⟩,⟨⟨(R u84 Z904 84),Z5035,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1765,Z5625,Z1765,Z1765⟩,⟨(R u126 Z2816 126),(R Z6328 u80 80),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3818,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z997 84),Z5221,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1820,(R (R (R Z5653 u42 42) u102 102) u106 106),Z1820,Z1820⟩,⟨(R (R Z2873 u87 87) u117 117),Z6424,(R (R Z2873 u87 87) u117 117),(R (R Z2873 u87 87) u117 117)⟩⟩,⟨⟨(R u7 Z312 7),Z4347,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1197,Z5351,Z1197,Z1197⟩,⟨Z2042,(R (R Z5754 u42 42) u106 106),Z2042,Z2042⟩,⟨(R u121 Z3059 121),(R Z6749 u80 80),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z546,(R Z4780 u117 117),Z546,Z546⟩,⟨Z1421,(R (R Z5470 u42 42) u106 106),Z1421,Z1421⟩,⟨(R Z2344 u110 110),Z5842,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3372,Z7061,Z3372,Z3372⟩⟩,⟨⟨(R u79 (R u71 Z751 71) 79),(R Z4955 u102 102),(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨(R u79 Z1598 79),Z5558,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨Z2596,(R Z6130 u28 28),Z2596,Z2596⟩,⟨Z3566,(R Z7663 u108 108),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3863,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1025,(R (R Z5269 u42 42) u106 106),Z1025,Z1025⟩,⟨Z1836,(R (R Z5671 u42 42) u106 106),Z1836,Z1836⟩,⟨(R Z2925 u116 116),(R Z6496 u28 28),(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨(R u1 Z392 1),Z4443,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1245 57),(R (R (R Z5378 u42 42) u106 106) u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2121 121),(R (R (R Z5770 u42 42) u106 106) u117 117),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z3200 126),(R Z6852 u108 108),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z575,(R (R Z4828 u42 42) u106 106),Z575,Z575⟩,⟨(R u84 Z1440 84),Z5497,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2412,(R Z5864 u117 117),Z2412,Z2412⟩,⟨Z3420,(R Z7134 u28 28),Z3420,Z3420⟩⟩,⟨⟨(R u1 Z825 1),Z4982,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u1 Z1663 1),Z5579,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2656,Z6208,Z2656,Z2656⟩,⟨Z3614,Z7769,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4007 u102 102),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1079,Z5300,Z1079,Z1079⟩,⟨Z1879,(R Z5698 u117 117),Z1879,Z1879⟩,⟨(R u121 Z2955 121),(R Z6568 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z454,(R Z4543 u102 102),Z454,Z454⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5425,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2214,(R (R Z5786 u42 42) u106 106),Z2214,Z2214⟩,⟨(R u126 Z3291 126),Z6894,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R Z623 u15 15),(R (R (R Z4864 u42 42) u106 106) u117 117),(R Z623 u15 15),(R Z623 u15 15)⟩,⟨Z1499,Z5515,Z1499,Z1499⟩,⟨(R u79 Z2446 79),Z5984,(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3458,(R Z7322 u28 28),Z3458,Z3458⟩⟩,⟨⟨Z884,(R (R Z5012 u42 42) u106 106),Z884,Z884⟩,⟨Z1724,(R Z5606 u102 102),Z1724,Z1724⟩,⟨(R u52 Z2678 52),Z6276,(R u52 Z2678 52),(R u52 Z2678 52)⟩,Z3651⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4119,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1126,(R (R Z5317 u42 42) u106 106),Z1126,Z1126⟩,⟨(R u46 Z1939 46),(R (R (R Z5716 u42 42) u102 102) u106 106),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u57 Z3021 57),(R Z6660 u108 108),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z503,Z4611,Z503,Z503⟩,⟨Z1361,(R Z5443 u102 102),Z1361,Z1361⟩,⟨Z2261,Z5815,Z2261,Z2261⟩,⟨Z3322,(R Z6939 u80 80),Z3322,Z3322⟩⟩,⟨⟨Z663,(R Z4898 u117 117),Z663,Z663⟩,⟨Z1558,(R Z5537 u102 102),Z1558,Z1558⟩,⟨(R (R (R Z2506 u80 80) u108 108) u110 110),Z6052,(R (R (R Z2506 u80 80) u108 108) u110 110),(R (R (R Z2506 u80 80) u108 108) u110 110)⟩,⟨Z3521,(R Z7588 u28 28),Z3521,Z3521⟩⟩,⟨⟨Z908,Z5042,Z908,Z908⟩,⟨Z1779,Z5637,Z1779,Z1779⟩,⟨Z2827,(R Z6348 u80 80),Z2827,Z2827⟩,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3776,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z932,(R Z5053 u117 117),Z932,Z932⟩,⟨Z1791,Z5642,Z1791,Z1791⟩,⟨Z2833,Z6368,Z2833,Z2833⟩⟩,⟨⟨Z270,Z4227,Z270,Z270⟩,⟨(R u7 Z1137 7),Z5326,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1986 7),(R Z5736 u102 102),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3032 57),(R Z6700 u108 108),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z518 u15 15),(R Z4679 u117 117),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R Z1366 u28 28),Z5453,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u46 Z2296 46),Z5825,(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3333,Z6976,Z3333,Z3333⟩⟩,⟨⟨Z695,(R (R Z4927 u42 42) u106 106),Z695,Z695⟩,⟨Z1568,(R (R Z5543 u42 42) u106 106),Z1568,Z1568⟩,⟨(R u57 Z2524 57),Z6076,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3530,(R (R Z7593 u28 28) u108 108),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3830,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1004 84),(R (R Z5237 u42 42) u106 106),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1825,(R Z5660 u102 102),Z1825,Z1825⟩,⟨Z2878,Z6448,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z336 7),(R Z4379 u102 102),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1207 u20 20),Z5357,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2073,(R (R Z5759 u42 42) u106 106),Z2073,Z2073⟩,⟨(R (R Z3118 u108 108) u116 116),(R (R Z6783 u28 28) u80 80),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨Z553,Z4797,Z553,Z553⟩,⟨Z1427,Z5479,Z1427,Z1427⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z5853 u117 117),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3380,Z7084,Z3380,Z3380⟩⟩,⟨⟨Z775,Z4964,Z775,Z775⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5565,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2611,Z6160,Z2611,Z2611⟩,⟨Z3574,Z7704,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3880,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1046,(R (R Z5274 u42 42) u106 106),Z1046,Z1046⟩,⟨Z1851,Z5684,Z1851,Z1851⟩,⟨(R Z2930 u116 116),Z6516,(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨(R u65 Z415 65),Z4467,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1268 121),Z5398,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2189,(R (R (R Z5775 u42 42) u106 106) u117 117),Z2189,Z2189⟩,⟨(R u126 (R Z3210 u110 110) 126),(R Z6874 u108 108),(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R (R Z595 u80 80) u108 108),Z4842,(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5502,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2425 u15 15),(R Z5869 u117 117),(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨Z3428,(R Z7193 u80 80),Z3428,Z3428⟩⟩,⟨⟨(R u65 Z847 65),(R Z4991 u102 102),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1689 65),Z5584,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2662 u116 116),Z6232,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3620,(R Z7787 u108 108),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z163,Z4047,Z163,Z163⟩,⟨(R (R Z1101 u30 30) u54 54),Z5305,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R (R (R Z1920 u69 69) u102 102) u103 103) u117 117),Z5705,(R (R (R (R Z1920 u69 69) u102 102) u103 103) u117 117),(R (R (R (R Z1920 u69 69) u102 102) u103 103) u117 117)⟩,⟨(R u121 Z2960 121),(R Z6588 u108 108),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z472,(R (R Z4561 u42 42) u106 106),Z472,Z472⟩,⟨Z1328,Z5431,Z1328,Z1328⟩,⟨(R Z2239 u108 108),Z5793,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u126 Z3302 126),Z6900,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z632,Z4870,Z632,Z632⟩,⟨(R u126 Z1539 126),Z5520,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u46 Z2458 46),Z6004,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3475,(R Z7428 u80 80),Z3475,Z3475⟩⟩,⟨⟨(R u84 Z892 84),(R (R (R Z5017 u42 42) u106 106) u117 117),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1754,(R (R Z5611 u42 42) u106 106),Z1754,Z1754⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6300 u80 80),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3794,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z941 u20 20),(R (R Z5198 u42 42) u106 106),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1805,Z5646,Z1805,Z1805⟩,⟨Z2840,Z6392,Z2840,Z2840⟩⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R (R Z4275 u42 42) u106 106),(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R u7 Z1145 7),(R Z5336 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1995 7),(R Z5740 u102 102),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3046 121),(R Z6716 u80 80),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u79 Z525 79),(R Z4711 u117 117),(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1384,(R Z5463 u102 102),Z1384,Z1384⟩,⟨(R u46 Z2304 46),Z5831,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3341,(R Z7018 u108 108),Z3341,Z3341⟩⟩,⟨⟨(R Z703 u110 110),(R Z4941 u102 102),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1580,(R (R Z5548 u42 42) u106 106),Z1580,Z1580⟩,⟨(R u121 Z2547 121),Z6104,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3546,Z7612,Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z35,Z3841,Z35,Z35⟩,⟨(R u84 Z1013 84),Z5245,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1829,(R (R Z5664 u42 42) u106 106),Z1829,Z1829⟩,⟨(R (R Z2902 u54 54) u64 64),Z6464,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4405 u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1223,(R Z5366 u102 102),Z1223,Z1223⟩,⟨(R (R (R Z2080 u72 72) u102 102) u103 103),(R (R Z5763 u42 42) u106 106),(R (R (R Z2080 u72 72) u102 102) u103 103),(R (R (R Z2080 u72 72) u102 102) u103 103)⟩,⟨(R (R Z3123 u108 108) u116 116),Z6823,(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨Z561,(R (R Z4803 u42 42) u106 106),Z561,Z561⟩,⟨(R u84 Z1431 84),Z5483,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z5857 u117 117),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3386,Z7107,Z3386,Z3386⟩⟩,⟨⟨(R Z781 u15 15),(R (R Z4969 u42 42) u106 106),(R Z781 u15 15),(R Z781 u15 15)⟩,⟨(R Z1653 u80 80),Z5572,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u52 Z2620 52),Z6180,(R u52 Z2620 52),(R u52 Z2620 52)⟩,⟨Z3591,(R Z7747 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3884,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1070 u69 69) u87 87),Z5279,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R (R Z1868 u108 108) u116 116),Z5690,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u57 Z2947 57),(R Z6536 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4483,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1276 121),Z5418,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2196,(R (R (R Z5779 u42 42) u106 106) u117 117),Z2196,Z2196⟩,⟨(R (R Z3233 u61 61) u64 64),Z6887,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z599,(R Z4857 u102 102),Z599,Z599⟩,⟨Z1479,Z5506,Z1479,Z1479⟩,⟨Z2430,Z5956,Z2430,Z2430⟩,⟨Z3437,Z7239,Z3437,Z3437⟩⟩,⟨⟨(R u65 Z856 65),Z4996,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1698 65),Z5589,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u52 Z2667 52),Z6248,(R u52 Z2667 52),(R u52 Z2667 52)⟩,⟨Z3637,(R Z7799 u108 108),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4071,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1112,(R Z5309 u117 117),Z1112,Z1112⟩,⟨Z1925,(R (R (R Z5709 u42 42) u102 102) u106 106),Z1925,Z1925⟩,⟨(R u121 Z2964 121),Z6620,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z483,(R (R Z4571 u42 42) u106 106),Z483,Z483⟩,⟨Z1339,Z5436,Z1339,Z1339⟩,⟨Z2248,Z5799,Z2248,Z2248⟩,⟨(R u126 Z3306 126),Z6916,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z650 u69 69),Z4882,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u126 Z1545 126),Z5526,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u46 Z2467 46),Z6020,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3500,(R Z7530 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u84 Z901 84),Z5022,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1762 u106 106),(R (R Z5615 u42 42) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2745 u61 61),(R Z6316 u80 80),(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3805,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z947 84),Z5216,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R Z1817 u67 67) u103 103),Z5650,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨Z2850,(R Z6410 u28 28),Z2850,Z2850⟩⟩,⟨⟨(R u7 Z305 7),Z4319,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1182,Z5346,Z1182,Z1182⟩,⟨Z2035,(R (R Z5748 u102 102) u117 117),Z2035,Z2035⟩,⟨(R u121 Z3056 121),(R Z6738 u28 28),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z535,Z4750,Z535,Z535⟩,⟨Z1391,(R (R Z5467 u42 42) u106 106),Z1391,Z1391⟩,⟨Z2336,Z5837,Z2336,Z2336⟩,⟨Z3355,(R Z7043 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u79 (R u71 Z746 71) 79),Z4952,(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨(R u79 Z1589 79),Z5552,(R u79 Z1589 79),(R u79 Z1589 79)⟩,⟨(R u52 Z2564 52),Z6120,(R u52 Z2564 52),(R u52 Z2564 52)⟩,⟨Z3551,(R Z7656 u108 108),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3860,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R (R Z5258 u42 42) u102 102) u106 106),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1833,(R (R (R Z5668 u42 42) u106 106) u117 117),Z1833,Z1833⟩,⟨Z2914,(R Z6480 u108 108),Z2914,Z2914⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4431 u42 42) u106 106),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 Z1239 57),(R (R Z5375 u42 42) u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2097 57),(R (R Z5767 u42 42) u106 106),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3195 126),(R Z6847 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z571 u28 28),(R Z4822 u117 117),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R u84 Z1435 84),Z5494,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2404,Z5861,Z2404,Z2404⟩,⟨Z3413,(R Z7124 u108 108),Z3413,Z3413⟩⟩,⟨⟨(R u1 Z814 1),Z4979,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1657 u80 80),Z5576,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2632,(R Z6196 u28 28),Z2632,Z2632⟩,⟨Z3609,(R (R Z7759 u28 28) u108 108),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3991,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R Z1075 u69 69) u87 87) u117 117),Z5292,(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117)⟩,⟨Z1874,Z5695,Z1874,Z1874⟩,⟨(R u121 Z2952 121),(R (R Z6554 u28 28) u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z443,(R Z4523 u102 102),Z443,Z443⟩,⟨Z1282,Z5422,Z1282,Z1282⟩,⟨Z2210,(R (R (R Z5783 u42 42) u106 106) u117 117),Z2210,Z2210⟩,⟨Z3259,(R Z6891 u28 28),Z3259,Z3259⟩⟩,⟨⟨Z618,(R (R Z4861 u42 42) u106 106),Z618,Z618⟩,⟨Z1496,(R Z5510 u102 102),Z1496,Z1496⟩,⟨(R u79 Z2437 79),(R Z5972 u80 80),(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨Z3446,(R Z7283 u108 108),Z3446,Z3446⟩⟩,⟨⟨Z873,(R Z5009 u102 102),Z873,Z873⟩,⟨(R u65 Z1704 65),Z5597,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u52 Z2672 52),Z6264,(R u52 Z2672 52),(R u52 Z2672 52)⟩,Z3645⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4099,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1123,Z5313,Z1123,Z1123⟩,⟨Z1931,(R (R (R (R Z5713 u42 42) u102 102) u106 106) u117 117),Z1931,Z1931⟩,⟨Z3018,Z6644,Z3018,Z3018⟩⟩,⟨⟨(R Z491 u106 106),(R (R Z4583 u42 42) u106 106),(R Z491 u106 106),(R Z491 u106 106)⟩,⟨Z1355,Z5440,Z1355,Z1355⟩,⟨Z2252,Z5810,Z2252,Z2252⟩,⟨Z3319,Z6925,Z3319,Z3319⟩⟩,⟨⟨(R u46 Z656 46),Z4892,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1554,(R (R (R Z5532 u42 42) u102 102) u106 106),Z1554,Z1554⟩,⟨(R (R (R Z2502 u80 80) u108 108) u110 110),Z6040,(R (R (R Z2502 u80 80) u108 108) u110 110),(R (R (R Z2502 u80 80) u108 108) u110 110)⟩,⟨Z3506,Z7538,Z3506,Z3506⟩⟩,⟨⟨(R u84 Z905 84),Z5039,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1770,(R Z5628 u117 117),Z1770,Z1770⟩,⟨(R (R Z2821 u102 102) u117 117),(R Z6332 u80 80),(R (R Z2821 u102 102) u117 117),(R (R Z2821 u102 102) u117 117)⟩,Z3732⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3823,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z998 84),Z5222,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u52 Z1821 52),(R Z5655 u102 102),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R (R (R Z2874 u87 87) u103 103) u117 117),Z6428,(R (R (R Z2874 u87 87) u103 103) u117 117),(R (R (R Z2874 u87 87) u103 103) u117 117)⟩⟩,⟨⟨(R u7 Z313 7),Z4359,(R u7 Z313 7),(R u7 Z313 7)⟩,⟨Z1202,(R Z5352 u102 102),Z1202,Z1202⟩,⟨Z2044,(R (R Z5755 u42 42) u106 106),Z2044,Z2044⟩,⟨(R u121 Z3060 121),(R Z6754 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z547,Z4782,Z547,Z547⟩,⟨(R u84 Z1422 84),(R (R Z5471 u42 42) u106 106),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2345 u110 110),Z5844,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3373,(R (R Z7072 u28 28) u80 80),Z3373,Z3373⟩⟩,⟨⟨(R (R u79 Z754 79) u80 80),(R (R Z4956 u42 42) u106 106),(R (R u79 Z754 79) u80 80),(R (R u79 Z754 79) u80 80)⟩,⟨(R Z1601 u87 87),Z5559,(R Z1601 u87 87),(R Z1601 u87 87)⟩,⟨Z2605,(R Z6132 u28 28),Z2605,Z2605⟩,⟨Z3568,(R Z7674 u108 108),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3864,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1027,(R (R Z5270 u42 42) u106 106),Z1027,Z1027⟩,⟨(R u52 Z1837 52),Z5673,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R Z2926 u116 116),Z6500,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4453 u117 117),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u57 Z1248 57),(R (R Z5379 u42 42) u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2123 121),(R (R Z5771 u42 42) u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3201 126),Z6858,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z580,Z4837,Z580,Z580⟩,⟨Z1443,Z5498,Z1443,Z1443⟩,⟨Z2413,(R Z5865 u117 117),Z2413,Z2413⟩,⟨Z3422,(R Z7136 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u1 Z827 1),Z4983,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u1 Z1666 1),Z5580,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2658,Z6212,Z2658,Z2658⟩,⟨Z3615,Z7771,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4009 u42 42) u106 106),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1082,Z5301,Z1082,Z1082⟩,⟨Z1885,Z5699,Z1885,Z1885⟩,⟨(R u121 Z2956 121),Z6572,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z461,(R Z4551 u102 102),Z461,Z461⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5426,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2233,(R (R Z5787 u42 42) u106 106),Z2233,Z2233⟩,⟨(R u126 Z3292 126),Z6895,(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩,⟨⟨(R Z625 u15 15),(R (R Z4865 u42 42) u106 106),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R u126 Z1530 126),Z5516,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2448 u103 103),Z5988,(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3469,Z7337,Z3469,Z3469⟩⟩,⟨⟨(R Z886 u20 20),(R (R Z5013 u42 42) u106 106),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R Z1734 u42 42),(R Z5607 u102 102),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u52 Z2680 52),(R Z6280 u108 108),(R u52 Z2680 52),(R u52 Z2680 52)⟩,Z3663⟩⟩,⟨⟨⟨Z247,Z4191,Z247,Z247⟩,⟨Z1127,Z5318,Z1127,Z1127⟩,⟨(R u46 Z1942 46),(R Z5719 u102 102),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u57 Z3022 57),Z6664,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z509,Z4619,Z509,Z509⟩,⟨(R Z1362 u28 28),(R (R Z5444 u42 42) u106 106),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2262,Z5816,Z2262,Z2262⟩,⟨Z3323,Z6958,Z3323,Z3323⟩⟩,⟨⟨(R u46 Z665 46),(R Z4899 u117 117),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1560,(R (R Z5538 u102 102) u117 117),Z1560,Z1560⟩,⟨Z2507,Z6056,Z2507,Z2507⟩,⟨Z3522,(R Z7589 u28 28),Z3522,Z3522⟩⟩,⟨⟨Z909,(R Z5043 u117 117),Z909,Z909⟩,⟨Z1787,Z5638,Z1787,Z1787⟩,⟨Z2828,Z6352,Z2828,Z2828⟩,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3778,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z935,Z5054,Z935,Z935⟩,⟨Z1793,(R Z5643 u117 117),Z1793,Z1793⟩,⟨Z2836,Z6372,Z2836,Z2836⟩⟩,⟨⟨Z290,Z4229,Z290,Z290⟩,⟨(R u7 Z1139 7),Z5327,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1990 7),(R Z5737 u102 102),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3033 57),Z6708,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z519 u15 15),Z4681,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1370,(R (R (R Z5454 u42 42) u102 102) u106 106),Z1370,Z1370⟩,⟨(R u46 Z2297 46),Z5826,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3335,Z6979,Z3335,Z3335⟩⟩,⟨⟨(R (R Z700 u80 80) u110 110),Z4929,(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨(R Z1574 u15 15),(R (R Z5544 u42 42) u106 106),(R Z1574 u15 15),(R Z1574 u15 15)⟩,⟨(R u121 Z2535 121),Z6080,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3531,(R Z7594 u28 28),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3833,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1007 84),Z5239,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u52 Z1826 52),(R Z5661 u102 102),(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R u52 Z2885 52),Z6452,(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4383 u42 42) u106 106),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1208 u20 20),Z5358,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R (R Z2077 u102 102) u103 103),(R (R Z5760 u42 42) u106 106),(R (R Z2077 u102 102) u103 103),(R (R Z2077 u102 102) u103 103)⟩,⟨(R Z3119 u116 116),(R Z6784 u80 80),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z555,Z4798,Z555,Z555⟩,⟨(R u84 Z1428 84),Z5480,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z5854,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3382,(R Z7085 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z777,Z4965,Z777,Z777⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5566,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2612 u116 116),Z6168,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3575,(R Z7733 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3881,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1047,(R (R Z5275 u42 42) u106 106),Z1047,Z1047⟩,⟨Z1857,Z5685,Z1857,Z1857⟩,⟨(R u57 Z2939 57),Z6524,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4469 u102 102),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1270 121),Z5407,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2190,(R (R Z5776 u42 42) u106 106),Z2190,Z2190⟩,⟨Z3211,Z6884,Z3211,Z3211⟩⟩,⟨⟨(R Z596 u108 108),Z4843,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5503 u117 117),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2426 u15 15),(R Z5870 u117 117),(R Z2426 u15 15),(R Z2426 u15 15)⟩,⟨Z3430,(R (R Z7198 u80 80) u108 108),Z3430,Z3430⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4992 u42 42) u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1692 65),Z5586,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2663 u116 116),(R Z6236 u80 80),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3632,Z7790,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4059,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1103,Z5306,Z1103,Z1103⟩,⟨(R (R (R (R Z1921 u69 69) u102 102) u103 103) u117 117),Z5706,(R (R (R (R Z1921 u69 69) u102 102) u103 103) u117 117),(R (R (R (R Z1921 u69 69) u102 102) u103 103) u117 117)⟩,⟨(R u121 Z2961 121),Z6592,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z477,(R (R Z4563 u42 42) u106 106),Z477,Z477⟩,⟨Z1336,(R Z5432 u102 102),Z1336,Z1336⟩,⟨(R Z2240 u108 108),Z5794,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u126 Z3303 126),Z6904,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z635,Z4873,Z635,Z635⟩,⟨(R u126 Z1541 126),(R Z5521 u102 102),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2459,Z6008,Z2459,Z2459⟩,⟨Z3488,(R (R (R Z7449 u28 28) u80 80) u108 108),Z3488,Z3488⟩⟩,⟨⟨(R u84 Z894 84),(R (R Z5018 u42 42) u106 106),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R Z1759 u102 102) u106 106),(R (R Z5612 u42 42) u106 106),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6304 u80 80),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3800,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z942 u20 20),Z5202,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R Z1813 u67 67) u103 103),(R Z5647 u117 117),(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,⟨Z2842,Z6400,Z2842,Z2842⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z4289,(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R u7 Z1146 7),Z5339,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1996 7),(R Z5741 u102 102),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3047 121),Z6731,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u79 Z526 79),Z4739,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1388,(R (R Z5464 u42 42) u106 106),Z1388,Z1388⟩,⟨Z2306,(R Z5832 u117 117),Z2306,Z2306⟩,⟨Z3351,Z7019,Z3351,Z3351⟩⟩,⟨⟨(R (R Z704 u80 80) u110 110),(R (R Z4942 u42 42) u106 106),(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨(R u79 Z1582 79),(R (R Z5549 u42 42) u106 106),(R u79 Z1582 79),(R u79 Z1582 79)⟩,⟨(R u121 Z2548 121),Z6108,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3547,Z7622,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3854,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5247 u102 102),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u52 Z1830 52),(R (R Z5665 u42 42) u106 106),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨Z2907,Z6468,Z2907,Z2907⟩⟩,⟨⟨(R u7 Z341 7),(R Z4407 u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u84 Z1226 84),(R Z5372 u102 102),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R (R Z2081 u72 72) u103 103),(R (R (R Z5764 u42 42) u106 106) u117 117),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6830,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z564,(R Z4809 u117 117),Z564,Z564⟩,⟨Z1432,Z5485,Z1432,Z1432⟩,⟨(R u46 (R Z2370 u42 42) 46),(R Z5858 u117 117),(R u46 (R Z2370 u42 42) 46),(R u46 (R Z2370 u42 42) 46)⟩,⟨Z3388,Z7112,Z3388,Z3388⟩⟩,⟨⟨(R Z782 u15 15),Z4971,(R Z782 u15 15),(R Z782 u15 15)⟩,⟨Z1654,(R Z5573 u117 117),Z1654,Z1654⟩,⟨(R u52 Z2623 52),Z6184,(R u52 Z2623 52),(R u52 Z2623 52)⟩,⟨Z3593,(R (R Z7750 u28 28) u108 108),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3885,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R Z1072 u69 69) u87 87) u117 117),Z5283,(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨(R (R Z1869 u108 108) u116 116),Z5691,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6544 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u65 Z427 65),Z4485,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1277 121),Z5419,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2198,(R (R Z5780 u42 42) u106 106),Z2198,Z2198⟩,⟨(R (R Z3234 u61 61) u64 64),Z6888,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z605,(R Z4858 u102 102),Z605,Z605⟩,⟨Z1481,Z5507,Z1481,Z1481⟩,⟨(R u79 Z2431 79),Z5960,(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨Z3441,(R Z7248 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z859,(R (R (R Z5002 u42 42) u102 102) u106 106),Z859,Z859⟩,⟨(R u65 Z1700 65),Z5590,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u52 Z2668 52),Z6252,(R u52 Z2668 52),(R u52 Z2668 52)⟩,⟨Z3641,(R Z7808 u108 108),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4079 u102 102),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1114,Z5310,Z1114,Z1114⟩,⟨(R u46 Z1926 46),(R (R (R Z5710 u42 42) u102 102) u106 106),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6628,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z488 u106 106),(R (R (R Z4575 u42 42) u106 106) u117 117),(R Z488 u106 106),(R Z488 u106 106)⟩,⟨Z1340,Z5437,Z1340,Z1340⟩,⟨Z2249,Z5800,Z2249,Z2249⟩,⟨Z3315,Z6919,Z3315,Z3315⟩⟩,⟨⟨Z652,Z4886,Z652,Z652⟩,⟨(R u126 Z1546 126),Z5529,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2472,Z6028,Z2472,Z2472⟩,⟨Z3501,Z7532,Z3501,Z3501⟩⟩,⟨⟨(R u84 Z902 84),Z5023,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R Z5616 u42 42) u106 106),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u126 Z2809 126),(R Z6320 u80 80),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3806,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z952 84),(R Z5218 u117 117),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1818,Z5651,Z1818,Z1818⟩,⟨Z2856,(R Z6412 u28 28),Z2856,Z2856⟩⟩,⟨⟨(R u7 Z306 7),(R Z4327 u102 102),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1184,Z5347,Z1184,Z1184⟩,⟨Z2036,(R Z5750 u102 102),Z2036,Z2036⟩,⟨(R u121 Z3057 121),Z6739,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u79 Z538 79),(R (R Z4774 u42 42) u106 106),(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1392,(R (R Z5468 u42 42) u106 106),Z1392,Z1392⟩,⟨Z2339,(R Z5839 u117 117),Z2339,Z2339⟩,⟨Z3357,Z7044,Z3357,Z3357⟩⟩,⟨⟨(R u79 (R u71 Z748 71) 79),Z4953,(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨Z1592,Z5553,Z1592,Z1592⟩,⟨(R u52 Z2576 52),Z6124,(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3563,Z7659,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3861,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5266 u102 102),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u52 Z1834 52),(R (R Z5669 u42 42) u106 106),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z2920,Z6484,Z2920,Z2920⟩⟩,⟨⟨Z387,Z4435,Z387,Z387⟩,⟨(R u57 Z1242 57),(R (R Z5376 u42 42) u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2099 57),(R (R Z5768 u42 42) u106 106),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 Z3197 126),Z6848,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z572 u28 28),Z4824,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u84 Z1437 84),(R Z5495 u117 117),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2407,Z5862,Z2407,Z2407⟩,⟨Z3415,(R Z7128 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u1 Z817 1),(R Z4980 u102 102),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1658 u80 80),(R Z5577 u117 117),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2651,Z6200,Z2651,Z2651⟩,⟨Z3610,(R (R Z7763 u28 28) u108 108),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3995,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1076,Z5298,Z1076,Z1076⟩,⟨Z1876,Z5696,Z1876,Z1876⟩,⟨(R u121 Z2953 121),(R (R Z6556 u28 28) u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z446,(R Z4527 u102 102),Z446,Z446⟩,⟨Z1288,Z5423,Z1288,Z1288⟩,⟨Z2212,(R (R (R Z5784 u42 42) u106 106) u117 117),Z2212,Z2212⟩,⟨Z3260,Z6892,Z3260,Z3260⟩⟩,⟨⟨(R Z620 u15 15),(R (R Z4862 u42 42) u106 106),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1497,(R (R Z5511 u42 42) u106 106),Z1497,Z1497⟩,⟨Z2439,Z5976,Z2439,Z2439⟩,⟨Z3447,(R Z7300 u80 80),Z3447,Z3447⟩⟩,⟨⟨Z881,(R Z5010 u102 102),Z881,Z881⟩,⟨Z1706,(R (R (R Z5598 u42 42) u102 102) u106 106),Z1706,Z1706⟩,⟨(R u52 Z2674 52),Z6268,(R u52 Z2674 52),(R u52 Z2674 52)⟩,Z3647⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4107 u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1124,Z5314,Z1124,Z1124⟩,⟨(R u46 Z1933 46),(R (R (R Z5714 u42 42) u102 102) u106 106),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u57 Z3019 57),Z6652,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z492 u106 106),Z4599,(R Z492 u106 106),(R Z492 u106 106)⟩,⟨Z1358,Z5441,Z1358,Z1358⟩,⟨Z2259,(R Z5811 u117 117),Z2259,Z2259⟩,⟨Z3320,Z6926,Z3320,Z3320⟩⟩,⟨⟨Z657,Z4895,Z657,Z657⟩,⟨Z1555,(R Z5534 u102 102),Z1555,Z1555⟩,⟨(R (R (R Z2503 u80 80) u108 108) u110 110),(R Z6044 u80 80),(R (R (R Z2503 u80 80) u108 108) u110 110),(R (R (R Z2503 u80 80) u108 108) u110 110)⟩,⟨Z3517,(R Z7568 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u84 Z906 84),Z5040,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1771,Z5629,Z1771,Z1771⟩,⟨Z2825,(R (R Z6336 u80 80) u108 108),Z2825,Z2825⟩,Z3747⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3824,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z999 84),Z5227,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1822,(R Z5656 u102 102),Z1822,Z1822⟩,⟨(R (R (R Z2875 u87 87) u103 103) u117 117),Z6432,(R (R (R Z2875 u87 87) u103 103) u117 117),(R (R (R Z2875 u87 87) u103 103) u117 117)⟩⟩,⟨⟨(R u7 Z316 7),Z4367,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1203 u20 20),(R (R Z5353 u42 42) u106 106),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2047,(R (R Z5756 u42 42) u106 106),Z2047,Z2047⟩,⟨Z3071,Z6755,Z3071,Z3071⟩⟩,⟨⟨Z548,Z4783,Z548,Z548⟩,⟨Z1423,(R (R Z5472 u42 42) u106 106),Z1423,Z1423⟩,⟨(R Z2346 u110 110),Z5845,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3375,(R Z7075 u80 80),Z3375,Z3375⟩⟩,⟨⟨Z770,Z4958,Z770,Z770⟩,⟨Z1606,Z5560,Z1606,Z1606⟩,⟨(R Z2607 u116 116),Z6136,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3569,(R (R Z7693 u28 28) u108 108),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3866,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1032,(R (R Z5271 u42 42) u106 106),Z1032,Z1032⟩,⟨(R u52 Z1838 52),Z5674,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R Z2927 u116 116),Z6504,(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4455 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1250 57),(R (R Z5380 u42 42) u106 106),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u121 Z2125 121),(R (R Z5772 u42 42) u106 106),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3203 126),(R Z6859 u108 108),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z586,(R Z4838 u102 102),Z586,Z586⟩,⟨Z1447,(R Z5499 u117 117),Z1447,Z1447⟩,⟨Z2415,Z5866,Z2415,Z2415⟩,⟨Z3424,(R Z7141 u108 108),Z3424,Z3424⟩⟩,⟨⟨(R u65 Z840 65),Z4984,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1672 1),(R Z5581 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2659,Z6216,Z2659,Z2659⟩,⟨Z3616,(R Z7772 u108 108),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4011 u42 42) u106 106),Z141,Z141⟩,⟨Z1088,Z5302,Z1088,Z1088⟩,⟨Z1888,Z5700,Z1888,Z1888⟩,⟨(R u121 Z2957 121),Z6576,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z462 u42 42),(R (R Z4553 u42 42) u106 106),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1316,(R Z5427 u117 117),Z1316,Z1316⟩,⟨(R Z2236 u108 108),(R (R Z5788 u42 42) u106 106),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u126 Z3293 126),Z6896,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u79 Z628 79),(R (R Z4866 u42 42) u106 106),(R u79 Z628 79),(R u79 Z628 79)⟩,⟨(R u126 Z1533 126),(R Z5517 u117 117),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2454,(R Z5992 u28 28),Z2454,Z2454⟩,⟨Z3470,(R (R Z7358 u28 28) u108 108),Z3470,Z3470⟩⟩,⟨⟨(R Z887 u20 20),(R (R Z5014 u42 42) u106 106),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1735,(R (R Z5608 u42 42) u106 106),Z1735,Z1735⟩,⟨(R u52 Z2683 52),Z6284,(R u52 Z2683 52),(R u52 Z2683 52)⟩,Z3672⟩⟩,⟨⟨⟨Z267,Z4195,Z267,Z267⟩,⟨Z1128,Z5321,Z1128,Z1128⟩,⟨(R Z1947 u54 54),(R Z5730 u102 102),(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R u57 Z3029 57),Z6672,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z514 u15 15),Z4639,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R Z1363 u28 28),Z5447,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2264 u42 42),Z5821,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3324,(R Z6961 u28 28),Z3324,Z3324⟩⟩,⟨⟨(R Z673 u30 30),(R Z4900 u117 117),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1562,(R Z5540 u102 102),Z1562,Z1562⟩,⟨(R u57 Z2509 57),Z6060,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3524,(R Z7590 u28 28),Z3524,Z3524⟩⟩,⟨⟨Z910,Z5049,Z910,Z910⟩,⟨Z1788,(R Z5639 u117 117),Z1788,Z1788⟩,⟨Z2829,Z6356,Z2829,Z2829⟩,Z3757⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34898 ok34898)
