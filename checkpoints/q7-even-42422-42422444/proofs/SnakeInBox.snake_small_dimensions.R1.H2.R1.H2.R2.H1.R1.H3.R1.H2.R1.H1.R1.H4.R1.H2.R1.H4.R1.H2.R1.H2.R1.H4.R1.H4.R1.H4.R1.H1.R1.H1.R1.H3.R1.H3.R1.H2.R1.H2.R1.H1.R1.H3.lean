import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s33848 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1116978477548142603) (lf 57349) (lf 57349)) (node (lf 11208532105) (lf 8264952078723155656732) (lf 11208532105) (lf 11208532105)) (node (lf 48933166964745) (lf 8486484164185122619456) (lf 48933166964745) (lf 48933166964745)) (node (lf 132507192107185) (lf 765702103586127908) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1302673) (lf 1008911876090232839) (lf 1302673) (lf 1302673)) (node (lf 11879702699) (lf 8855491083462813499420) (lf 11879702699) (lf 11879702699)) (node (lf 132506252353681) (lf 1117015860944044108) (lf 132506252353681) (lf 132506252353681)) (node (lf 3383707) (lf 104460584681534) (lf 3383707) (lf 3383707))) (node (node (lf 48929945346057) (lf 1117018060974129252) (lf 48929945346057) (lf 48929945346057)) (node (lf 30239992635415) (lf 1116987274044571692) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510288929) (lf 1080990362862747750) (lf 6510288929) (lf 6510288929)) (lf 3350935)) (node (node (lf 106113677910173) (lf 8855301930079440338968) (lf 106113677910173) (lf 106113677910173)) (node (lf 69823216672799) (lf 9150449851752004452406) (lf 69823216672799) (lf 69823216672799)) (node (lf 66528037642313) (lf 8781397853597086302220) (lf 66528037642313) (lf 66528037642313)) (lf 3482023))) (node (node (node (lf 1597603) (lf 1053936877918584843) (lf 1597603) (lf 1597603)) (node (lf 90068884478223274941366282) (lf 7379562406379015110684) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129206509461699) (lf 1116998269160849472) (lf 129206509461699) (lf 129206509461699)) (node (lf 1666396739890462770) (lf 936849888703545382) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 3288473609) (lf 1080973870792310856) (lf 3288473609) (lf 3288473609)) (node (lf 62125695672337) (lf 8043600165833586163756) (lf 62125695672337) (lf 62125695672337)) (node (lf 66526963769417) (lf 8412724223781565628506) (lf 66526963769417) (lf 66526963769417)) (node (lf 3162391) (lf 130849266532440) (lf 3162391) (lf 3162391))) (node (node (lf 14698127515) (lf 136347898544139) (lf 14698127515) (lf 14698127515)) (node (lf 9076653869361651925142) (lf 900818886621462580) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6778806339) (lf 693629115311538184) (lf 6778806339) (lf 6778806339)) (lf 3195211)) (node (node (lf 8265006124671624773776) (lf 1080947480969445400) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 106115691421857) (lf 1116992771199696950) (lf 106115691421857) (lf 106115691421857)) (node (lf 1071986469458690218) (lf 828750302432985110) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 3359103))) (node (node (node (lf 79791760533807327459983364) (lf 1008905279020367883) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1351106279510458404) (lf 8855337961075482624028) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 5302214727) (lf 8412724213885960978504) (lf 5302214727) (lf 5302214727)) (node (lf 16577781943) (lf 101166881636400) (lf 16577781943) (lf 16577781943))) (node (node (lf 7674638256168252833928) (lf 131948912148491) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 132503030833297) (lf 8855337969871575646252) (lf 132503030833297) (lf 132503030833297)) (node (lf 122060489179290) (lf 9150639022727563657306) (lf 122060489179290) (lf 122060489179290)) (lf 3244321)) (node (node (lf 1302559) (lf 774702703892070424) (lf 1302559) (lf 1302559)) (node (lf 16711622837) (lf 98964502839348) (lf 16711622837) (lf 16711622837)) (node (lf 1603338648727339044) (lf 792708308187611144) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3277151)) (node (node (lf 12013887651) (lf 8486529178191163850776) (lf 12013887651) (lf 12013887651)) (node (lf 1597507) (lf 8634103147273783115830) (lf 1597507) (lf 1597507)) (node (lf 69826572574799) (lf 891795195497594902) (lf 69826572574799) (lf 69826572574799)) (lf 900803493189845003))) (node (node (node (lf 81000834017446539126980612) (lf 100060658843659) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 6936768500368374268044) (lf 9150566931048665137180) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1712209) (lf 9150639012831959007304) (lf 1712209) (lf 1712209)) (node (lf 69826438225983) (lf 1071965575314260038) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1482905) (lf 1035951068658057312) (lf 1482905) (lf 1482905)) (node (lf 12282388643) (lf 9150566939844758159404) (lf 12282388643) (lf 12282388643)) (node (lf 12913288357932668928030) (lf 9150666047623862812768) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3457325)) (node (node (lf 12819095707) (lf 8855247886883911794712) (lf 12819095707) (lf 12819095707)) (node (lf 103366039781530) (lf 8855464075059188760628) (lf 103366039781530) (lf 103366039781530)) (node (lf 131407143297191) (lf 74773770731528) (lf 131407143297191) (lf 131407143297191)) (lf 3228009)) (node (node (lf 15369412773) (lf 6715389547731715719196) (lf 15369412773) (lf 15369412773)) (node (lf 12027736546106405347334) (lf 8412616123096857378880) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 131407411994799) (lf 855785095008075808) (lf 131407411994799) (lf 131407411994799)) (lf 819740903148535836)))) (node (node (node (node (lf 548869) (lf 819749693805658123) (lf 548869) (lf 548869)) (node (lf 12416589989) (lf 8855247889082935050268) (lf 12416589989) (lf 12416589989)) (node (lf 57729796874249) (lf 8412724209487914467392) (lf 57729796874249) (lf 57729796874249)) (node (lf 132507057660081) (lf 1071957877390688292) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1433735) (lf 1035933476472012864) (lf 1433735) (lf 1433735)) (node (lf 11745452199) (lf 1080949680932519964) (lf 11745452199) (lf 11745452199)) (node (lf 1080987069898670224) (lf 1080989262411497548) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 3260681) (lf 999907975236354118) (lf 3260681) (lf 3260681))) (node (node (lf 12416393367) (lf 1080990363466727526) (lf 12416393367) (lf 12416393367)) (node (lf 11437512784544503578646) (lf 8264961099116549947444) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 141302345490641) (lf 1117021358905032810) (lf 141302345490641) (lf 141302345490641)) (lf 3473729)) (node (node (lf 106113677893785) (lf 8265042148516679974936) (lf 106113677893785) (lf 106113677893785)) (node (lf 12953575599) (lf 8412616117599299239990) (lf 12953575599) (lf 12953575599)) (node (lf 1630363545429098570) (lf 855785093665898508) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3539315))) (node (node (node (lf 2483134469) (lf 94566456066059) (lf 2483134469) (lf 2483134469)) (node (lf 11611234467) (lf 8412580074508629049372) (lf 11611234467) (lf 11611234467)) (node (lf 128656686538946) (lf 1035937872303718472) (lf 128656686538946) (lf 128656686538946)) (node (lf 16510632114) (lf 1071957877524906022) (lf 16510632114) (lf 16510632114))) (node (node (lf 5436219409) (lf 119855827861580) (lf 5436219409) (lf 5436219409)) (node (lf 11216124835161333678096) (lf 8633895976193365557292) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1549304248956297288) (lf 9150593986731289870426) (lf 1549304248956297288) (lf 1549304248956297288)) (lf 3293463)) (node (node (lf 981871590655615122) (lf 7379400274593406222360) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 106115288719541) (lf 8486403092794760036404) (lf 106115288719541) (lf 106115288719541)) (node (lf 15504023779) (lf 720650713075810312) (lf 15504023779) (lf 15504023779)) (lf 3211601)) (node (node (lf 2617548835) (lf 8412697165899917639704) (lf 2617548835) (lf 2617548835)) (node (lf 141300197744817) (lf 8486484158687564480566) (lf 141300197744817) (lf 141300197744817)) (node (lf 16175177963) (lf 7305658333195195957270) (lf 16175177963) (lf 16175177963)) (lf 3473791))) (node (node (node (lf 110511187435657) (lf 1053941277911760948) (lf 110511187435657) (lf 110511187435657)) (node (lf 1351106279510409228) (lf 1008892084881031196) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 7449731143) (lf 9150593976835685220424) (lf 7449731143) (lf 7449731143)) (node (lf 206716307161192) (lf 936845485422542896) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1237139) (lf 1008926172358901850) (lf 1237139) (lf 1237139)) (node (lf 132504104607889) (lf 1008900880974053420) (lf 132504104607889) (lf 132504104607889)) (node (lf 745501) (lf 1117012562812010586) (lf 745501) (lf 745501)) (lf 3162407)) (node (node (lf 6375612447) (lf 8486276976612030644248) (lf 6375612447) (lf 6375612447)) (node (lf 16711622809) (lf 8634058110177997701172) (lf 16711622809) (lf 16711622809)) (node (lf 15369789605) (lf 101164197412872) (lf 15369789605) (lf 15369789605)) (lf 3514795)) (node (node (lf 29140078338083) (lf 1026904286380720152) (lf 29140078338083) (lf 29140078338083)) (node (lf 1859779) (lf 8634112154473037873206) (lf 1859779) (lf 1859779)) (node (lf 69826438324303) (lf 936831192845123606) (lf 69826438324303) (lf 69826438324303)) (lf 1008889888475185176))) (node (node (node (lf 94568470151309) (lf 1026920779659116598) (lf 94568470151309) (lf 94568470151309)) (node (lf 8707709974640019669132) (lf 8855446047466539712540) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62128917192781) (lf 1117002667207360584) (lf 62128917192781) (lf 62128917192781)) (node (lf 17249018097) (lf 114361558171728) (lf 17249018097) (lf 17249018097))) (node (node (lf 30238247673875) (lf 1053965465221333003) (lf 30238247673875) (lf 30238247673875)) (node (lf 1482805) (lf 8855446056262632734764) (lf 1482805) (lf 1482805)) (node (lf 15101321423) (lf 8855473108646722584676) (lf 15101321423) (lf 15101321423)) (lf 3260721)) (node (node (lf 14966841503) (lf 819738700165857304) (lf 14966841503) (lf 14966841503)) (node (lf 1548461) (lf 9150620987438333214772) (lf 1548461) (lf 1548461)) (node (lf 1108012517094375590) (lf 6272586616372495335436) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3441003)) (node (node (lf 10847144907794593103878) (lf 8043555121041219354652) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13893181639) (lf 9150485886046581620800) (lf 13893181639) (lf 13893181639)) (node (lf 1080995317645164718) (lf 101165808025632) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 900805692213133323)))) (node (node (node (node (lf 286739) (lf 94567060308012) (lf 286739) (lf 286739)) (node (lf 828759099600830600) (lf 8043600157037493141532) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 14027399367) (lf 8855464081656258527296) (lf 14027399367) (lf 14027399367)) (node (lf 1085498367919390896) (lf 1071946878650351652) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1695919) (lf 105562176995392) (lf 1695919) (lf 1695919)) (node (lf 16040452263) (lf 8043591158634331406380) (lf 16040452263) (lf 16040452263)) (node (lf 16577716423) (lf 1117019159478976588) (lf 16577716423) (lf 16577716423)) (node (lf 3244301) (lf 1071965570348154950) (lf 3244301) (lf 3244301))) (node (node (lf 828750302635278472) (lf 1117021359509012586) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 105015777091751) (lf 819754096684089396) (lf 105015777091751) (lf 105015777091751)) (node (lf 140752589668560) (lf 630578721601978376) (lf 140752589668560) (lf 140752589668560)) (lf 3162439)) (node (node (lf 123708011454621) (lf 8855337958876459368472) (lf 123708011454621) (lf 123708011454621)) (node (lf 12819292319) (lf 9150485880549023481910) (lf 12819292319) (lf 12819292319)) (node (lf 131407546245291) (lf 101164465848332) (lf 131407546245291) (lf 131407546245291)) (lf 3424633))) (node (node (node (lf 319495) (lf 900818886352863243) (lf 319495) (lf 319495)) (node (lf 15771984035) (lf 9150449837458353291292) (lf 15771984035) (lf 15771984035)) (node (lf 44535388921869) (lf 109959619117128) (lf 44535388921869) (lf 44535388921869)) (node (lf 8121147447) (lf 936839988938145830) (lf 8121147447) (lf 8121147447))) (node (node (lf 11879456909) (lf 123151745384459) (lf 11879456909) (lf 11879456909)) (node (lf 12953460911) (lf 8043645201829859950636) (lf 12953460911) (lf 12953460911)) (node (lf 6376087635) (lf 8855464095949909688410) (lf 6376087635) (lf 6376087635)) (lf 3244315)) (node (node (lf 1279039888305635340) (lf 8412417942723020161048) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 106115288719513) (lf 900818889976905780) (lf 106115288719513) (lf 106115288719513)) (node (lf 15772475619) (lf 7305658325498614562824) (lf 15772475619) (lf 15772475619)) (lf 3195219)) (node (node (lf 6644097059) (lf 9150566928849641881624) (lf 6644097059) (lf 6644097059)) (node (lf 141300197695665) (lf 981884782781349942) (lf 141300197695665) (lf 141300197695665)) (node (lf 16175177901) (lf 855785094336987158) (lf 16175177901) (lf 16175177901)) (lf 774702707851493400))) (node (node (node (lf 106507) (lf 1116991672695062580) (lf 106507) (lf 106507)) (node (lf 130304007577771) (lf 1080949679992700956) (lf 130304007577771) (lf 130304007577771)) (node (lf 14966989007) (lf 8855464086054305038408) (lf 14966989007) (lf 14966989007)) (node (lf 140754200477880) (lf 891817192172601406) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 12013723795) (lf 1053962166686400523) (lf 12013723795) (lf 12013723795)) (node (lf 3557187619) (lf 1080958476085723180) (lf 3557187619) (lf 3557187619)) (node (lf 1826911) (lf 9150612004428334268512) (lf 1826911) (lf 1826911)) (lf 3309863)) (node (node (lf 4228112407) (lf 6715425574329711493144) (lf 4228112407) (lf 4228112407)) (node (lf 12684976283) (lf 8412724202890844700724) (lf 12684976283) (lf 12684976283)) (node (lf 61029942616135) (lf 891787498916200456) (lf 61029942616135) (lf 61029942616135)) (lf 3391845)) (node (node (lf 10773348927598900822020) (lf 1035911485635477528) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1646787) (lf 8855491097756464660534) (lf 1646787) (lf 1646787)) (node (lf 110620845065368920025317422) (lf 828753601236353050) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 1035911486239457304))) (node (node (node (lf 11544002701) (lf 1116992772206690358) (lf 11544002701) (lf 11544002701)) (node (lf 3288719399) (lf 8634103132980131954716) (lf 3288719399) (lf 3288719399)) (node (lf 101553901283135817486237712) (lf 1053962166686400588) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 17248952513) (lf 130854232637528) (lf 17248952513) (lf 17248952513))) (node (node (lf 12282175639) (lf 1117015860944044043) (lf 12282175639) (lf 12282175639)) (node (lf 20669964324) (lf 9150611975841031946284) (lf 20669964324) (lf 20669964324)) (node (lf 1008928926708908190) (lf 9150639028225121796196) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3424565)) (node (node (lf 53328528777241) (lf 8486322012608304431128) (lf 53328528777241) (lf 53328528777241)) (node (lf 12953559197) (lf 1053941277307781172) (lf 12953559197) (lf 12953559197)) (node (lf 66527500755045) (lf 828750301761896460) (lf 66527500755045) (lf 66527500755045)) (lf 3244399)) (node (node (lf 12282290339) (lf 8855211860285916020764) (lf 12282290339) (lf 12282290339)) (node (lf 15503777987) (lf 1026926274868248640) (lf 15503777987) (lf 15503777987)) (node (lf 62129856913457) (lf 891800693055733792) (lf 62129856913457) (lf 62129856913457)) (lf 1008892084880637963)))) (node (node (node (node (lf 1335431) (lf 1008900883591462956) (lf 1335431) (lf 1335431)) (node (lf 101166882275464) (lf 8633895967397272535068) (lf 101166882275464) (lf 101166882275464)) (node (lf 1663051) (lf 8855473088855513284672) (lf 1663051) (lf 1663051)) (node (lf 974947) (lf 828759099599880230) (lf 974947) (lf 974947))) (node (node (lf 2214731789) (lf 1026930675263766600) (lf 2214731789) (lf 2214731789)) (node (lf 62125695688749) (lf 8633886968994110799916) (lf 62125695688749) (lf 62125695688749)) (node (lf 14899789974) (lf 128651317035084) (lf 14899789974) (lf 14899789974)) (node (lf 3260687) (lf 1071971067906162768) (lf 3260687) (lf 3260687))) (node (node (lf 10671595675) (lf 1117024657037197323) (lf 10671595675) (lf 10671595675)) (node (lf 135802505322663) (lf 8265006135112823734324) (lf 135802505322663) (lf 135802505322663)) (node (lf 140752589553824) (lf 7305586267904576503816) (lf 140752589553824) (lf 140752589553824)) (lf 3293511)) (node (node (lf 123708011454609) (lf 1008889885857775640) (lf 123708011454609) (lf 123708011454609)) (node (lf 175926223028272) (lf 1026920777310109750) (lf 175926223028272) (lf 175926223028272)) (node (lf 131407411962027) (lf 8781541968785162420236) (lf 131407411962027) (lf 131407411962027)) (lf 3539321))) (node (node (node (lf 1368199) (lf 981883683873701940) (lf 1368199) (lf 1368199)) (node (lf 26941055131661) (lf 8265042150715703230492) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465227) (lf 8634058121173113978952) (lf 5436465227) (lf 5436465227)) (node (lf 16712130791) (lf 792726999885283370) (lf 16712130791) (lf 16712130791))) (node (node (lf 14026940553) (lf 126452897726540) (lf 14026940553) (lf 14026940553)) (node (lf 11879686289) (lf 8265042159511796252716) (lf 11879686289) (lf 11879686289)) (node (lf 12765570287405265141786) (lf 8855473103149164445786) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3440925)) (node (node (lf 12684861595) (lf 702645113209454616) (lf 12684861595) (lf 12684861595)) (node (lf 136901614297241) (lf 1035926877187440692) (lf 136901614297241) (lf 136901614297241)) (node (lf 15772442787) (lf 765686709349597192) (lf 15772442787) (lf 15772442787)) (lf 3277145)) (node (node (lf 15235063971) (lf 8634085116382599184408) (lf 15235063971) (lf 15235063971)) (node (lf 9445602264933595545760) (lf 8855446061760190873654) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 62129856929895) (lf 101165136936982) (lf 62129856929895) (lf 62129856929895)) (lf 819738704125280280))) (node (node (node (lf 1155085) (lf 864791188308672523) (lf 1155085) (lf 1155085)) (node (lf 103915728511141) (lf 8412697168098940895260) (lf 103915728511141) (lf 103915728511141)) (node (lf 16040714443) (lf 8855473093253559795784) (lf 16040714443) (lf 16040714443)) (node (lf 2105581) (lf 1071961177267748926) (lf 2105581) (lf 2105581))) (node (node (lf 12147990675) (lf 119855223881739) (lf 12147990675) (lf 12147990675)) (node (lf 1482931) (lf 8412697176895033917484) (lf 1482931) (lf 1482931)) (node (lf 69825364451407) (lf 1035951068054077536) (lf 69825364451407) (lf 69825364451407)) (lf 3309867)) (node (node (lf 10805829783) (lf 8043591147639215128600) (lf 10805829783) (lf 10805829783)) (node (lf 12013887643) (lf 9150593965840568942644) (lf 12013887643) (lf 12013887643)) (node (lf 108203214782563847118798918) (lf 909801898499457032) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3359079)) (node (node (lf 125905692565667) (lf 9150666008041444212760) (lf 125905692565667) (lf 125905692565667)) (node (lf 15302459586) (lf 1080963974583681078) (lf 15302459586) (lf 15302459586)) (node (lf 132507192090799) (lf 828753601639006240) (lf 132507192090799) (lf 132507192090799)) (lf 83571944439832))) (node (node (node (lf 647179) (lf 900825487650652224) (lf 647179) (lf 647179)) (node (lf 4228243499) (lf 8634112140179386712092) (lf 4228243499) (lf 4228243499)) (node (lf 132506252353743) (lf 1026943867054456908) (lf 132506252353743) (lf 132506252353743)) (node (lf 3318163) (lf 891817186803892286) (lf 3318163) (lf 3318163))) (node (node (lf 6715326495144419672198) (lf 1053967664244621323) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12685090997) (lf 9150638997438796218412) (lf 12685090997) (lf 12685090997)) (node (lf 6510338081) (lf 1117018060370149476) (lf 6510338081) (lf 6510338081)) (lf 3408183)) (node (node (lf 87045020344130017658339344) (lf 7379562404179991855128) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 69823350956087) (lf 7379562420672666271798) (lf 69823350956087) (lf 69823350956087)) (node (lf 66527500755017) (lf 828753600296828940) (lf 66527500755017) (lf 66527500755017)) (lf 3375473)) (node (node (lf 15503646887) (lf 7084360458003596869660) (lf 15503646887) (lf 15503646887)) (node (lf 48933703852103) (lf 1116998268757835840) (lf 48933703852103) (lf 48933703852103)) (node (lf 1657386792662138928) (lf 87967910264864) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 1053928081825431563))))) (node (node (node (node (node (lf 90117) (lf 85770362912779) (lf 90117) (lf 90117)) (node (lf 12416589991) (lf 8412526031313100505116) (lf 12416589991) (lf 12416589991)) (node (lf 57729259986953) (lf 8634058116775067467840) (lf 57729259986953) (lf 57729259986953)) (node (lf 141303419363537) (lf 792723701350400036) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1433745) (lf 1008911878707740736) (lf 1433745) (lf 1433745)) (node (lf 11879702695) (lf 9150638988642703196188) (lf 11879702695) (lf 11879702695)) (node (lf 1080987069898670280) (lf 123153758814284) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 3178761) (lf 1071961172301643838) (lf 3178761) (lf 3178761))) (node (node (lf 48930482233353) (lf 1117018059967332363) (lf 48930482233353) (lf 48930482233353)) (node (lf 34638307581975) (lf 7379517383576880857140) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510223393) (lf 1117019159881777254) (lf 6510223393) (lf 6510223393)) (lf 3375425)) (node (node (lf 123705863954589) (lf 864774699795087384) (lf 123705863954589) (lf 123705863954589)) (node (lf 11732417495893667069982) (lf 900819986133090358) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 13282160193960349040712) (lf 7305676342096147333132) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3539313))) (node (node (node (lf 106663500726406) (lf 1080958476085461003) (lf 106663500726406) (lf 106663500726406)) (node (lf 10994736874783047434250) (lf 864776895462899740) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 129207314800843) (lf 981894675969966152) (lf 129207314800843) (lf 129207314800843)) (node (lf 2023651) (lf 101166210547750) (lf 2023651) (lf 2023651))) (node (node (lf 5435957257) (lf 1080973869248479243) (lf 5435957257) (lf 5435957257)) (node (lf 62126769446929) (lf 8264961094718503436332) (lf 62126769446929) (lf 62126769446929)) (node (lf 53332287234073) (lf 8486511200076538052698) (lf 53332287234073) (lf 53332287234073)) (lf 3211543)) (node (node (lf 120407194820755) (lf 6641530511643681980440) (lf 120407194820755) (lf 120407194820755)) (node (lf 9076626847213796245654) (lf 8043681235024925491252) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6778806307) (lf 693629116385280008) (lf 6778806307) (lf 6778806307)) (lf 3375437)) (node (node (lf 8265006124671624741008) (lf 1116976278525280280) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 106115691389089) (lf 100064014467126) (lf 106115691389089) (lf 106115691389089)) (node (lf 1071986469458493610) (lf 720658410730946582) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3383707))) (node (node (node (lf 9740205138888510980100) (lf 1026919680147488820) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11068262641749675245580) (lf 9150485866255372320796) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 6375989323) (lf 8486511190180933402696) (lf 6375989323) (lf 6375989323)) (node (lf 2023607) (lf 1071957878195994672) (lf 2023607) (lf 2023607))) (node (node (lf 1204243) (lf 136348502523980) (lf 1204243) (lf 1204243)) (node (lf 12953460881) (lf 9150485875051465343020) (lf 12953460881) (lf 12953460881)) (node (lf 14698496154) (lf 1053962168028708954) (lf 14698496154) (lf 14698496154)) (lf 3277089)) (node (node (lf 2214846491) (lf 8043555118842196099096) (lf 2214846491) (lf 2214846491)) (node (lf 12953526425) (lf 8265123228703135580212) (lf 12953526425) (lf 12953526425)) (node (lf 195719848542244) (lf 891813890416492552) (lf 195719848542244) (lf 195719848542244)) (lf 3318163)) (node (node (lf 15235113123) (lf 8634103130781108699160) (lf 15235113123) (lf 15235113123)) (node (lf 5033746499) (lf 8855464076158700388406) (lf 5033746499) (lf 5033746499)) (node (lf 69826572574767) (lf 891795196571336726) (lf 69826572574767) (lf 69826572574767)) (lf 83567984181259))) (node (node (node (lf 81000834017453136398098442) (lf 981884780365135883) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 8707709976289488486564) (lf 8412724189696705167388) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 62128917192783) (lf 1053952272424058952) (lf 62128917192783) (lf 62128917192783)) (node (lf 1720444884563640414) (lf 111063023157322) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1482909) (lf 1035951066443415563) (lf 1482909) (lf 1482909)) (node (lf 12282388627) (lf 981879285223211052) (lf 12282388627) (lf 12282388627)) (node (lf 15101321435) (lf 1080987064327864416) (lf 15101321435) (lf 15101321435)) (lf 3522861)) (node (node (lf 14966579355) (lf 9150395792063801491480) (lf 14966579355) (lf 14966579355)) (node (lf 104465551409306) (lf 9150611980239078457396) (lf 104465551409306) (lf 104465551409306)) (node (lf 1108016365720846534) (lf 1071931485487562760) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3342697)) (node (node (lf 1026919682631049378) (lf 7084324429206577840156) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 12027736546106338197510) (lf 8486403099391829803072) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1080995317913796814) (lf 891813892027105312) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 819740897712504843)))) (node (node (node (node (lf 155659) (lf 864785690750451723) (lf 155659) (lf 155659)) (node (lf 11879620745) (lf 810733703289798684) (lf 11879620745) (lf 11879620745)) (node (lf 57730333745161) (lf 1008911878103760960) (lf 57730333745161) (lf 57730333745161)) (node (lf 141303419117745) (lf 891802892078989348) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1695879) (lf 1080969472745799744) (lf 1695879) (lf 1695879)) (node (lf 12819226795) (lf 1116978477951549468) (lf 12819226795) (lf 12819226795)) (node (lf 8855446076609906933904) (lf 1117018059967332428) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3293449) (lf 108858631192646) (lf 3293449) (lf 3293449))) (node (node (lf 10805780617) (lf 1117019160485757030) (lf 10805780617) (lf 10805780617)) (node (lf 11437512780695877238806) (lf 8412535051706494795828) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 123710025113761) (lf 1117024657439916144) (lf 123710025113761) (lf 123710025113761)) (lf 3506497)) (node (node (lf 123705863938201) (lf 8412616101106624823320) (lf 123705863938201) (lf 123705863938201)) (node (lf 12953575583) (lf 8486403093894271664182) (lf 12953575583) (lf 12953575583)) (node (lf 1630363545429098538) (lf 909828289194442764) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3252619))) (node (node (node (lf 1105927) (lf 819754091852234763) (lf 1105927) (lf 1105927)) (node (lf 129204227498147) (lf 8486367050803601473564) (lf 129204227498147) (lf 129204227498147)) (node (lf 128657491869899) (lf 1053952271081635912) (lf 128657491869899) (lf 128657491869899)) (node (lf 2023543) (lf 8781505954281794551846) (lf 2023543) (lf 2023543))) (node (node (lf 82209907429036952849055752) (lf 119852807847947) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 11879702701) (lf 9150404810258172526636) (lf 11879702701) (lf 11879702701)) (node (lf 1549291054346862616) (lf 1008926171754922074) (lf 1549291054346862616) (lf 1549291054346862616)) (lf 3326231)) (node (node (lf 1286173) (lf 702645109854011416) (lf 1286173) (lf 1286173)) (node (lf 12416639157) (lf 8633977045384704884788) (lf 12416639157) (lf 12416639157)) (node (lf 15772459235) (lf 720650714149552136) (lf 15772459235) (lf 15772459235)) (lf 3244369)) (node (node (lf 2885984291) (lf 8486484142194890063896) (lf 2885984291) (lf 2885984291)) (node (lf 141300197744801) (lf 8634058111277509328950) (lf 141300197744801) (lf 141300197744801)) (node (lf 15906726117) (lf 747680007421476886) (lf 15906726117) (lf 15906726117)) (lf 3539327))) (node (node (node (lf 13490069641) (lf 1053941275965161483) (lf 13490069641) (lf 13490069641)) (node (lf 97318390292645) (lf 1026906483658948636) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449862223) (lf 1008916276150272072) (lf 7449862223) (lf 7449862223)) (node (lf 206716307161176) (lf 96764003287088) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1269907) (lf 1008926169741606923) (lf 1269907) (lf 1269907)) (node (lf 8855301943827497320592) (lf 1026915279751970860) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 794701) (lf 8486529217773582450784) (lf 794701) (lf 794701)) (lf 3211559)) (node (node (lf 2080595991) (lf 8633850929201975492632) (lf 2080595991) (lf 2080595991)) (node (lf 9150449853405433594008) (lf 8855419039062914973748) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 15906676901) (lf 1071957875511640072) (lf 15906676901) (lf 15906676901)) (lf 3195235)) (node (node (lf 55528894275619) (lf 8634112137980363456536) (lf 55528894275619) (lf 55528894275619)) (node (lf 13624729795) (lf 8855473083357955145782) (lf 13624729795) (lf 13624729795)) (node (lf 69826438324271) (lf 8781587010278994346006) (lf 69826438324271) (lf 69826438324271)) (lf 1008889885857349643))) (node (node (node (lf 10470162573) (lf 1026920777309929483) (lf 10470162573) (lf 10470162573)) (node (lf 8707709976289488437388) (lf 9150593952646429409308) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 62127843418129) (lf 1008926169741606988) (lf 62127843418129) (lf 62127843418129)) (node (lf 17249018081) (lf 1071971072872398928) (lf 17249018081) (lf 17249018081))) (node (node (lf 84022336846697872777953286) (lf 1080987064931844192) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 169328347856932) (lf 9150593961442522431532) (lf 169328347856932) (lf 169328347856932)) (node (lf 15101321375) (lf 9150621013826612281444) (lf 15101321375) (lf 15101321375)) (lf 3309873)) (node (node (lf 1318945) (lf 8043600154838469885976) (lf 1318945) (lf 1318945)) (node (lf 1548445) (lf 1035926878798266420) (lf 1548445) (lf 1548445)) (node (lf 1108016365720617126) (lf 7453178237092054122508) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3457387)) (node (node (lf 10847144912192639614982) (lf 8264916049926136627228) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 127007486189767) (lf 900825487046672448) (lf 127007486189767) (lf 127007486189767)) (node (lf 1076488969238724782) (lf 1071957877122252832) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 85770967285788)))) (node (node (node (node (lf 548883) (lf 94563100622859) (lf 548883) (lf 548883)) (node (lf 101166882275492) (lf 8264961085922410414108) (lf 101166882275492) (lf 101166882275492)) (node (lf 13490512009) (lf 9150611986836148224064) (lf 13490512009) (lf 13490512009)) (node (lf 9445818464107209818288) (lf 1071946878650482724) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 927837191354318982) (lf 109960223096904) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 16040583343) (lf 8264952087519248678956) (lf 16040583343) (lf 16040583343)) (node (lf 14966907031) (lf 126452293746764) (lf 14966907031) (lf 14966907031)) (node (lf 3162383) (lf 936859780147445834) (lf 3162383) (lf 3162383))) (node (node (lf 1269787) (lf 1117021358502264843) (lf 1269787) (lf 1269787)) (node (lf 105015777091735) (lf 7379562419573154644020) (lf 105015777091735) (lf 105015777091735)) (node (lf 123709957996704) (lf 6124994647185017716744) (lf 123709957996704) (lf 123709957996704)) (lf 3211591)) (node (node (lf 106113677861009) (lf 9150485864056349065240) (lf 106113677861009) (lf 106113677861009)) (node (lf 864796144030826654) (lf 900819989488533558) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 130307900334251) (lf 1071957875780075532) (lf 130307900334251) (lf 130307900334251)) (lf 3449251))) (node (node (node (lf 581639) (lf 98961147199495) (lf 581639) (lf 581639)) (node (lf 1053937981860438178) (lf 864776898818342940) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 5167996941) (lf 8265123239698251857992) (lf 5167996941) (lf 5167996941)) (node (lf 8523800679) (lf 8781587019075087368230) (lf 8523800679) (lf 8523800679))) (node (node (lf 14026940557) (lf 125351037075463) (lf 14026940557) (lf 14026940557)) (node (lf 16174686383) (lf 8486367059599694495788) (lf 16174686383) (lf 16174686383)) (node (lf 6376087627) (lf 9150612001129799385178) (lf 6376087627) (lf 6376087627)) (lf 3277083)) (node (node (lf 10805813403) (lf 8486204919017992585240) (lf 10805813403) (lf 10805813403)) (node (lf 136902151184567) (lf 981883680853688372) (lf 136902151184567) (lf 136902151184567)) (node (lf 15504007363) (lf 747672310840082440) (lf 15504007363) (lf 15504007363)) (lf 3227987)) (node (node (lf 11208532131) (lf 981868290106933272) (lf 11208532131) (lf 11208532131)) (node (lf 141300197630113) (lf 8412724203990356328502) (lf 141300197630113) (lf 141300197630113)) (node (lf 15906676909) (lf 891813891356016662) (lf 15906676909) (lf 15906676909)) (lf 774702701744422923))) (node (node (node (lf 221195) (lf 1116991671687872523) (lf 221195) (lf 221195)) (node (lf 95119232770189) (lf 1116978477548535836) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040730831) (lf 9150611991234194735176) (lf 16040730831) (lf 16040730831)) (node (lf 140754200477880) (lf 909831590682116158) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 12013756563) (lf 1080983764853276679) (lf 12013756563) (lf 12013756563)) (node (lf 3691405347) (lf 1116987273641558060) (lf 3691405347) (lf 3691405347)) (node (lf 69825498701915) (lf 1026943868799320160) (lf 69825498701915) (lf 69825498701915)) (lf 3326247)) (node (node (lf 6375596055) (lf 7084360455804573614104) (lf 6375596055) (lf 6375596055)) (node (lf 12819259563) (lf 8486511179185817124916) (lf 12819259563) (lf 12819259563)) (node (lf 61029942616103) (lf 8191246156226359771144) (lf 61029942616103) (lf 61029942616103)) (lf 3424613)) (node (node (lf 11611185315) (lf 8855491081263790243864) (lf 11611185315) (lf 11611185315)) (node (lf 15369576643) (lf 9150639002936354357302) (lf 15369576643) (lf 15369576643)) (node (lf 110621361578709332299202606) (lf 909828290133966874) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 1053925884748972056))) (node (node (node (lf 139271) (lf 1116992771199516683) (lf 139271) (lf 139271)) (node (lf 4228259887) (lf 8855464061865049227292) (lf 4228259887) (lf 4228259887)) (node (lf 101553901350691461298454544) (lf 1080983764853276748) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 17248821441) (lf 122058139566174) (lf 17248821441) (lf 17248821441))) (node (node (lf 100615985488019) (lf 123154363039840) (lf 100615985488019) (lf 100615985488019)) (node (lf 12416622771) (lf 1026915281496997932) (lf 12416622771) (lf 12416622771)) (node (lf 1843297) (lf 1053967665586847844) (lf 1843297) (lf 1843297)) (lf 3473717)) (node (node (lf 35736342732817) (lf 8633895965198249279512) (lf 35736342732817) (lf 35736342732817)) (node (lf 12685058221) (lf 9150666023434607001652) (lf 12685058221) (lf 12685058221)) (node (lf 57731273498697) (lf 738667311682322444) (lf 57731273498697) (lf 57731273498697)) (lf 3285391)) (node (node (lf 15503515811) (lf 9150359765465805717532) (lf 15503515811) (lf 15503515811)) (node (lf 15503843527) (lf 1035933474257207360) (lf 15503843527) (lf 15503843527)) (node (lf 62129856716849) (lf 891800694129475616) (lf 62129856716849) (lf 62129856716849)) (lf 1026906483658555403)))) (node (node (node (node (lf 1597575) (lf 1008900880973791243) (lf 1597575) (lf 1597575)) (node (lf 101166882259080) (lf 8855256896282189807644) (lf 101166882259080) (lf 101166882259080)) (node (lf 58829979623499) (lf 9150620994035402981440) (lf 58829979623499) (lf 58829979623499)) (node (lf 974899) (lf 855785095410728998) (lf 974899) (lf 974899))) (node (node (lf 3288473613) (lf 1035937874518523976) (lf 3288473613) (lf 3288473613)) (node (lf 62126769446959) (lf 810742499382820908) (lf 62126769446959) (lf 62126769446959)) (node (lf 16510599318) (lf 1117024657037197388) (lf 16510599318) (lf 16510599318)) (node (lf 3293455) (lf 8781650092559614853200) (lf 3293455) (lf 3293455))) (node (node (lf 120407194837147) (lf 131950456062064) (lf 120407194837147) (lf 120407194837147)) (node (lf 135802505322647) (lf 8412580087702768582708) (lf 135802505322647) (lf 135802505322647)) (node (lf 1859683) (lf 675614716802023432) (lf 1859683) (lf 1859683)) (lf 3342663)) (node (node (lf 7084274890716363292816) (lf 1026904284635693080) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 175926223028256) (lf 1035927976699068470) (lf 175926223028256) (lf 175926223028256)) (node (lf 131407411765419) (lf 909804097522712588) (lf 131407411765419) (lf 131407411765419)) (lf 3187075))) (node (node (node (lf 1630343) (lf 981883680853491723) (lf 1630343) (lf 1630343)) (node (lf 24741897609229) (lf 8412616103305648078876) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465223) (lf 8855419050058031251528) (lf 5436465223) (lf 5436465223)) (node (lf 2040055) (lf 891806190613872682) (lf 2040055) (lf 2040055))) (node (node (lf 11879587985) (lf 126450682920971) (lf 11879587985) (lf 11879587985)) (node (lf 16174686381) (lf 8412616112101741101100) (lf 16174686381) (lf 16174686381)) (node (lf 122610245001371) (lf 9150621008329054142554) (lf 122610245001371) (lf 122610245001371)) (lf 3522845)) (node (node (lf 10805813389) (lf 6641602569237720039448) (lf 10805813389) (lf 10805813389)) (node (lf 12953526453) (lf 1053941275965358132) (lf 12953526453) (lf 12953526453)) (node (lf 8634112179769926238370) (lf 765686710423339016) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3391835)) (node (node (lf 11476983971) (lf 8855446045267516456984) (lf 11476983971) (lf 11476983971)) (node (lf 9445602264933595480224) (lf 9150593966940080570422) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 69826572574827) (lf 1071957876451164182) (lf 69826572574827) (lf 69826572574827)) (lf 864774695634010119))) (node (node (node (lf 42334217805837) (lf 900819990092513334) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318390243469) (lf 8486484144393913319452) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966972615) (lf 9150620998433449492552) (lf 14966972615) (lf 14966972615)) (node (lf 2105533) (lf 936857586492899398) (lf 2105533) (lf 2105533))) (node (node (lf 1286291) (lf 1026943867054456839) (lf 1286291) (lf 1286291)) (node (lf 12148170915) (lf 8486484153190006341676) (lf 12148170915) (lf 12148170915)) (node (lf 69825364451359) (lf 8855491120846208843872) (lf 69825364451359) (lf 69825364451359)) (lf 3375405)) (node (node (lf 12819112095) (lf 8264952076524132401176) (lf 12819112095) (lf 12819112095)) (node (lf 104466222563498) (lf 1008905281033994292) (lf 104466222563498) (lf 104466222563498)) (node (lf 108203214782563847118798886) (lf 936823495189987336) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3408231)) (node (node (lf 125906229436579) (lf 1080947481909264408) (lf 125906229436579) (lf 125906229436579)) (node (lf 1630279) (lf 900825483691229248) (lf 1630279) (lf 1630279)) (node (lf 132507192058063) (lf 747685504979615776) (lf 132507192058063) (lf 132507192058063)) (lf 774704900767711243))) (node (node (node (lf 385055) (lf 105562176585792) (lf 385055) (lf 385055)) (node (lf 4228243495) (lf 8855473069064303984668) (lf 4228243495) (lf 4228243495)) (node (lf 132506252353737) (lf 1035951066443415628) (lf 132506252353737) (lf 132506252353737)) (node (lf 3449251) (lf 8781541996272953114686) (lf 3449251) (lf 3449251))) (node (node (lf 1253401) (lf 1080989262411497479) (lf 1253401) (lf 1253401)) (node (lf 12416622757) (lf 1053936879261270060) (lf 12416622757) (lf 12416622757)) (node (lf 53332690018385) (lf 9150639029324633423974) (lf 53332690018385) (lf 53332690018385)) (lf 3424567)) (node (node (lf 87046200935750735069642768) (lf 864774696439644184) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 69823350956079) (lf 8043645207327418089526) (lf 69823350956079) (lf 69823350956079)) (node (lf 66528037642341) (lf 7305658327697637818380) (lf 66528037642341) (lf 66528037642341)) (lf 3408241)) (node (node (lf 8486322024707295297670) (lf 7379508363183486566428) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729796874311) (lf 105561572606016) (lf 57729796874311) (lf 57729796874311)) (node (lf 1657386792661942320) (lf 1071944679627227168) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 1080949681536499740))))) (node (node (node (node (node (lf 155653) (lf 810742494416699403) (lf 155653) (lf 155653)) (node (lf 11879637129) (lf 8486313007608072929308) (lf 11879637129) (lf 11879637129)) (node (lf 57730333810761) (lf 8855419045659984740416) (lf 57730333810761) (lf 57730333810761)) (node (lf 141303419363505) (lf 891813892295540772) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1695889) (lf 1008911876090232843) (lf 1695889) (lf 1695889)) (node (lf 12819243183) (lf 1053928083168247836) (lf 12819243183) (lf 12819243183)) (node (lf 1008921229322158224) (lf 1035953265466703948) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3211529) (lf 936857580050448454) (lf 3211529) (lf 3211529))) (node (node (lf 10805780631) (lf 125353386295396) (lf 10805780631) (lf 10805780631)) (node (lf 11437260579116744491030) (lf 819754093328646196) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 53332287299617) (lf 9150666053121420951658) (lf 53332287299617) (lf 53332287299617)) (lf 3408193)) (node (node (lf 123705863954585) (lf 900803493458673688) (lf 123705863954585) (lf 123705863954585)) (node (lf 11732696719070564040734) (lf 8043681236124437119030) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1925227) (lf 765688909446594572) (lf 1925227) (lf 1925227)) (lf 3359091))) (node (node (node (lf 872488965) (lf 1116987274648551468) (lf 872488965) (lf 872488965)) (node (lf 11745468587) (lf 8043645193033766928412) (lf 11745468587) (lf 11745468587)) (node (lf 129207314768067) (lf 1008916274136842312) (lf 129207314768067) (lf 129207314768067)) (node (lf 2023603) (lf 999900283486847014) (lf 2023603) (lf 2023603))) (node (node (lf 3288604689) (lf 1117002667811340360) (lf 3288604689) (lf 3288604689)) (node (lf 11215908654132681342992) (lf 8412535047308448284716) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 66526963769369) (lf 8634085152666482901082) (lf 66526963769369) (lf 66526963769369)) (lf 3227927)) (node (node (lf 14698143899) (lf 6715317487938654404632) (lf 14698143899) (lf 14698143899)) (node (lf 9076653869361651826838) (lf 8265042163909842763828) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7181492323) (lf 828750301493461000) (lf 7181492323) (lf 7181492323)) (lf 3490125)) (node (node (lf 8265006124671490523280) (lf 83571340050456) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 141300197744825) (lf 8265123229802647207990) (lf 141300197744825) (lf 141300197744825)) (node (lf 1062978719843958954) (lf 828753600967917590) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 3408255))) (node (node (node (lf 9740205143287027277830) (lf 1026919677798285323) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1351106279510458380) (lf 900805695837372444) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 7449731147) (lf 8634085142770878251080) (lf 7449731147) (lf 7449731147)) (node (lf 2039929) (lf 891809489148756016) (lf 2039929) (lf 2039929))) (node (node (lf 1812127763) (lf 136347495530507) (lf 1812127763) (lf 1812127763)) (node (lf 16174817457) (lf 900814491930394668) (lf 16174817457) (lf 16174817457)) (node (lf 794715) (lf 9150666044325327929434) (lf 794715) (lf 794715)) (lf 3326241)) (node (node (lf 2214846487) (lf 8264916047727113371672) (lf 2214846487) (lf 2214846487)) (node (lf 16711688377) (lf 8412697181293080428596) (lf 16711688377) (lf 16711688377)) (node (lf 195720049893412) (lf 936849886690279432) (lf 195720049893412) (lf 195720049893412)) (lf 3342687)) (node (node (lf 8338730055520019054755) (lf 8855464059666025971736) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1630403) (lf 9150611981338590085174) (lf 1630403) (lf 1630403)) (node (lf 69826438324327) (lf 8781541974282720559126) (lf 69826438324327) (lf 69826438324327)) (lf 981868287690473479))) (node (node (node (lf 81000834017453136196747268) (lf 1008906381149601846) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 8707655931444491223180) (lf 8486511165991677591580) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 53331750395977) (lf 9150666034429723279432) (lf 53331750395977) (lf 53331750395977)) (node (lf 1720444884563640382) (lf 1071967774337515594) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 98966516727954) (lf 1053965465221332999) (lf 98966516727954) (lf 98966516727954)) (node (lf 1466531) (lf 8486511174787770613804) (lf 1466531) (lf 1466531)) (node (lf 123710025195727) (lf 1117015861346893920) (lf 123710025195727) (lf 123710025195727)) (lf 3178801)) (node (node (lf 12819095703) (lf 810731504266543128) (lf 12819095703) (lf 12819095703)) (node (lf 1581245) (lf 1026919679543509044) (lf 1581245) (lf 1581245)) (node (lf 1108016365720846502) (lf 999873891047030792) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3359083)) (node (node (lf 1368103) (lf 7379472334386467536924) (lf 1368103) (lf 1368103)) (node (lf 13490512067) (lf 8633977051981774651456) (lf 13490512067) (lf 13490512067)) (node (lf 1080995317913796782) (lf 936849888300892192) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 864776894657298439)))) (node (node (node (node (lf 286731) (lf 900814492534374444) (lf 286731) (lf 286731)) (node (lf 12416491657) (lf 7379517370382741323804) (lf 12416491657) (lf 12416491657)) (node (lf 12101532535098593321030) (lf 8486529200181396406336) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 1153054011731837136) (lf 909817290588504100) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1433759) (lf 1116998269764829248) (lf 1433759) (lf 1433759)) (node (lf 16040452267) (lf 7379508371979579588652) (lf 16040452267) (lf 16040452267)) (node (lf 1080987069898621072) (lf 125352782102604) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 3326217) (lf 1071965570348023878) (lf 3326217) (lf 3326217))) (node (node (lf 12416458905) (lf 126452897923174) (lf 12416458905) (lf 12416458905)) (node (lf 11437512784544503480342) (lf 8633895980591412068404) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 141302345490593) (lf 7305541231908302716936) (lf 141302345490593) (lf 141302345490593)) (lf 3522881)) (node (node (lf 106113677893777) (lf 8486403077401597247512) (lf 106113677893777) (lf 106113677893777)) (node (lf 106115691372719) (lf 8633977046484216512566) (lf 106115691372719) (lf 106115691372719)) (node (lf 1630363545428901930) (lf 936849886958714892) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3375481))) (node (node (node (lf 73735) (lf 864790088797028363) (lf 73735) (lf 73735)) (node (lf 15772000427) (lf 8633941003393546321948) (lf 15772000427) (lf 15772000427)) (node (lf 128657491845314) (lf 1080973869248512072) (lf 128657491845314) (lf 128657491845314)) (node (lf 8523817079) (lf 891803991590617126) (lf 8523817079) (lf 8523817079))) (node (node (lf 9731940489) (lf 123151745384455) (lf 9731940489) (lf 9731940489)) (node (lf 106114751783085) (lf 7379562415175108132908) (lf 106114751783085) (lf 106114751783085)) (node (lf 1549304248486395928) (lf 8486529214475047567450) (lf 1549304248486395928) (lf 1549304248486395928)) (lf 3162395)) (node (node (lf 18143888236557) (lf 8043483061248158040088) (lf 18143888236557) (lf 18143888236557)) (node (lf 101717107974297) (lf 8855337974269622157364) (lf 101717107974297) (lf 101717107974297)) (node (lf 15369789635) (lf 738665111585325064) (lf 15369789635) (lf 15369789635)) (lf 3260753)) (node (node (lf 2886000675) (lf 8634058094784834912280) (lf 2886000675) (lf 2886000675)) (node (lf 106115557171377) (lf 8855419040162426601526) (lf 106115557171377) (lf 106115557171377)) (node (lf 15906726061) (lf 747680008495218710) (lf 15906726061) (lf 15906726061)) (lf 98965106622475))) (node (node (node (lf 13490135177) (lf 1080962875676033076) (lf 13490135177) (lf 13490135177)) (node (lf 103915728511147) (lf 1035913683047907356) (lf 103915728511147) (lf 103915728511147)) (node (lf 14027448523) (lf 8486529204579442917448) (lf 14027448523) (lf 14027448523)) (node (lf 206716307046488) (lf 1071953475720118320) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 1466515) (lf 1026940568519524363) (lf 1466515) (lf 1466515)) (node (lf 1466419) (lf 1035922479140929580) (lf 1466419) (lf 1466419)) (node (lf 794653) (lf 8634103170363527299168) (lf 794653) (lf 794653)) (lf 3227943)) (node (node (lf 4228112411) (lf 9150359763266782461976) (lf 4228112411) (lf 4228112411)) (node (lf 12819341467) (lf 9150566944242804670516) (lf 12819341467) (lf 12819341467)) (node (lf 129757741858980) (lf 7305766411889671651336) (lf 129757741858980) (lf 129757741858980)) (lf 3342691)) (node (node (lf 55528894341157) (lf 8855473066865280729112) (lf 55528894341157) (lf 55528894341157)) (node (lf 15235342531) (lf 9150620988537844842550) (lf 15235342531) (lf 15235342531)) (node (lf 69826438291535) (lf 82470352125974) (lf 69826438291535) (lf 69826438291535)) (lf 1026904286984699928))) (node (node (node (lf 11543904397) (lf 1080963975187660854) (lf 11543904397) (lf 11543904397)) (node (lf 1433647) (lf 1008892086894460956) (lf 1433647) (lf 1433647)) (node (lf 62128917192777) (lf 1026940568519524428) (lf 62128917192777) (lf 62128917192777)) (node (lf 17249018049) (lf 122058139484248) (lf 17249018049) (lf 17249018049))) (node (node (lf 10256524826167014998022) (lf 1080987063388209163) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 20669964338) (lf 1008900882987483180) (lf 20669964338) (lf 20669964338)) (node (lf 14967070927) (lf 1035953267077333092) (lf 14967070927) (lf 14967070927)) (lf 3375413)) (node (node (lf 35736342749213) (lf 8264961083723387158552) (lf 35736342749213) (lf 35736342749213)) (node (lf 12953559221) (lf 8855491096656953032756) (lf 12953559221) (lf 12953559221)) (node (lf 9076870067985174806694) (lf 693631315408535564) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3506539)) (node (node (lf 10847144912193109417990) (lf 8486276978811053899804) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 15503794375) (lf 981890277923455040) (lf 15503794375) (lf 15503794375)) (node (lf 1974385) (lf 855771897110446112) (lf 1974385) (lf 1974385)) (lf 85767007469579)))) (node (node (node (node (lf 548899) (lf 981879282806915079) (lf 548899) (lf 548899)) (node (lf 96768164659336) (lf 8412535038512355262492) (lf 96768164659336) (lf 96768164659336)) (node (lf 14027399305) (lf 1026926276613275712) (lf 14027399305) (lf 14027399305)) (node (lf 1153054011731607728) (lf 828755801064947750) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 1187857) (lf 1008916274136809479) (lf 1187857) (lf 1187857)) (node (lf 1450033) (lf 8412526040109193527340) (lf 1450033) (lf 1450033)) (node (lf 16577716375) (lf 1080992560946430028) (lf 16577716375) (lf 16577716375)) (node (lf 3211535) (lf 1071967769371279434) (lf 3211535) (lf 3211535))) (node (node (lf 10404098780955983101962) (lf 128651317035019) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 135802505339063) (lf 864790089602433076) (lf 135802505339063) (lf 135802505339063)) (node (lf 140752589668512) (lf 6493929528659879837704) (lf 140752589668512) (lf 140752589668512)) (lf 3227975)) (node (node (lf 123705863905425) (lf 900803496814116888) (lf 123705863905425) (lf 123705863905425)) (node (lf 1581121) (lf 981884780365316150) (lf 1581121) (lf 1581121)) (node (lf 130307900137643) (lf 7453376395475658784780) (lf 130307900137643) (lf 130307900137643)) (lf 3473785))) (node (node (node (lf 1122439) (lf 98965106819124) (lf 1122439) (lf 1122439)) (node (lf 1417261) (lf 900805692481929244) (lf 1417261) (lf 1417261)) (node (lf 5436448781) (lf 8412697192288196706376) (lf 5436448781) (lf 5436448781)) (node (lf 8523800631) (lf 91266445148198) (lf 8523800631) (lf 8523800631))) (node (node (lf 10805715081) (lf 125353386082380) (lf 10805715081) (lf 10805715081)) (node (lf 132504104607919) (lf 900814488574951468) (lf 132504104607919) (lf 132504104607919)) (node (lf 6107521051) (lf 1026940570264436826) (lf 6107521051) (lf 6107521051)) (lf 3326235)) (node (node (lf 88521223397517) (lf 8633778871607937433624) (lf 88521223397517) (lf 88521223397517)) (node (lf 12416639129) (lf 1008905279020564532) (lf 12416639129) (lf 12416639129)) (node (lf 15504007331) (lf 747672311913824264) (lf 15504007331) (lf 15504007331)) (lf 3178841)) (node (node (lf 11476967587) (lf 8412724187497681911832) (lf 11476967587) (lf 11476967587)) (node (lf 7121298999747529801888) (lf 8486511180285328752694) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1080994218402152620) (lf 936849887629803542) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 810731499300257799))) (node (node (node (lf 352267) (lf 98965107228724) (lf 352267) (lf 352267)) (node (lf 130303739125925) (lf 85770363306012) (lf 130303739125925) (lf 130303739125925)) (node (lf 13893198023) (lf 1026930674659786824) (lf 13893198023) (lf 13893198023)) (node (lf 16712122552) (lf 104465953390654) (lf 16712122552) (lf 16712122552))) (node (node (lf 10537345171) (lf 1117012562409111563) (lf 10537345171) (lf 10537345171)) (node (lf 3691405331) (lf 94566456328236) (lf 3691405331) (lf 3691405331)) (node (lf 69825498701903) (lf 8855473106447699329120) (lf 69825498701903) (lf 69825498701903)) (lf 3195179)) (node (node (lf 6375858207) (lf 7379508360984463310872) (lf 6375858207) (lf 6375858207)) (node (lf 12819259547) (lf 8634085131775761973300) (lf 12819259547) (lf 12819259547)) (node (lf 57731273252903) (lf 891787499989942280) (lf 57731273252903) (lf 57731273252903)) (lf 3457381)) (node (node (lf 12148056227) (lf 9150638986443679940632) (lf 12148056227) (lf 12148056227)) (node (lf 1876163) (lf 1053942376819408950) (lf 1876163) (lf 1876163)) (node (lf 132507192090855) (lf 101165405241370) (lf 132507192090855) (lf 132507192090855)) (lf 1080947482513244184))) (node (node (node (lf 253963) (lf 100064014286859) (lf 253963) (lf 253963)) (node (lf 7449485359) (lf 9150611967044938924060) (lf 7449485359) (lf 7449485359)) (node (lf 123709085573321) (lf 1117012562409111628) (lf 123709085573321) (lf 123709085573321)) (node (lf 1157561459784024256) (lf 130854232637544) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 12282159251) (lf 123153758814219) (lf 12282159251) (lf 12282159251)) (node (lf 12148170917) (lf 9150620983040286703660) (lf 12148170917) (lf 12148170917)) (node (lf 6510338137) (lf 9150666049822886068324) (lf 6510338137) (lf 6510338137)) (lf 3522869)) (node (node (lf 53330676293661) (lf 9150404799263056248856) (lf 53330676293661) (lf 53330676293661)) (node (lf 12684992669) (lf 1080962875072053300) (lf 12684992669) (lf 12684992669)) (node (lf 66528037642343) (lf 8781388846397831544844) (lf 66528037642343) (lf 66528037642343)) (lf 3309935)) (node (node (lf 12282355879) (lf 774704906270769180) (lf 12282355879) (lf 12282355879)) (node (lf 8486430125394151096454) (lf 1053947873035124800) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129454063665) (lf 909815092638990368) (lf 62129454063665) (lf 62129454063665)) (lf 1035913685262712860)))) (node (node (node (node (lf 1335443) (lf 1026915279751708683) (lf 1335443) (lf 1335443)) (node (lf 1400875) (lf 9150404801462079504412) (lf 1400875) (lf 1400875)) (node (lf 99739700883462732043010058) (lf 9150639008433912496192) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 811091) (lf 891813892429758502) (lf 811091) (lf 811091))) (node (node (lf 5435957261) (lf 1053952273028038728) (lf 5435957261) (lf 5435957261)) (node (lf 35737416605713) (lf 7379517379178834346028) (lf 35737416605713) (lf 35737416605713)) (node (lf 16510402710) (lf 131949851967564) (lf 16510402710) (lf 16510402710)) (node (lf 3326223) (lf 1071971067906293840) (lf 3326223) (lf 3326223))) (node (node (lf 10537361555) (lf 131949851967499) (lf 10537361555) (lf 10537361555)) (node (lf 7010591510958326464662) (lf 8633941016587685855284) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6913040483) (lf 675614717875765256) (lf 6913040483) (lf 6913040483)) (lf 3457353)) (node (node (lf 8264866511433774596240) (lf 1035911484024651800) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 175926222913568) (lf 1053942375476985910) (lf 175926222913568) (lf 175926222913568)) (node (lf 129207851638955) (lf 76972793987084) (lf 129207851638955) (lf 129207851638955)) (lf 3219847))) (node (node (node (lf 1122313) (lf 1008905279020367879) (lf 1122313) (lf 1122313)) (node (lf 26941055082509) (lf 8486403079600620503068) (lf 26941055082509) (lf 26941055082509)) (node (lf 6376005711) (lf 9150566955237920948296) (lf 6376005711) (lf 6376005711)) (node (lf 16712130743) (lf 855785096081817648) (lf 16712130743) (lf 16712130743))) (node (node (lf 14027071633) (lf 128649974611979) (lf 14027071633) (lf 14027071633)) (node (lf 106114751766673) (lf 8486403088396713525292) (lf 106114751766673) (lf 106114751766673)) (node (lf 14899962058) (lf 1035947769519194202) (lf 14899962058) (lf 14899962058)) (lf 3178785)) (node (node (lf 12684894365) (lf 7084324427007554584600) (lf 12684894365) (lf 12684894365)) (node (lf 106115288703129) (lf 1080962874132234292) (lf 106115288703129) (lf 106115288703129)) (node (lf 1876069) (lf 7305703361494888349704) (lf 1876069) (lf 1876069)) (lf 3162463)) (node (node (lf 12013854883) (lf 9150593950447406153752) (lf 12013854883) (lf 12013854883)) (node (lf 9445602264933327044768) (lf 1008906380545622070) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 69826572574823) (lf 7305766419586253045782) (lf 69826572574823) (lf 69826572574823)) (lf 900803493189844999))) (node (node (node (lf 80999653353768227677749252) (lf 900819985864507403) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 103915460010125) (lf 8634058096983858167836) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040714439) (lf 1035937873914544200) (lf 16040714439) (lf 16040714439)) (node (lf 1941693) (lf 108863999901766) (lf 1941693) (lf 1941693))) (node (node (lf 1482899) (lf 1026943869403299936) (lf 1482899) (lf 1482899)) (node (lf 12148170899) (lf 8634058105779951190060) (lf 12148170899) (lf 12148170899)) (node (lf 12913153249393756454942) (lf 9150639026026098540640) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3391789)) (node (node (lf 14966595743) (lf 8412526029114077249560) (lf 14966595743) (lf 14966595743)) (node (lf 104466222563482) (lf 8486529193584326639668) (lf 104466222563482) (lf 104466222563482)) (node (lf 131407143526599) (lf 936823496263729160) (lf 131407143526599) (lf 131407143526599)) (lf 3457383)) (node (node (lf 12148121765) (lf 1116976278928293912) (lf 12148121765) (lf 12148121765)) (node (lf 12027628456416746422278) (lf 8043681241621995257920) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 132507192058031) (lf 747685506053357600) (lf 132507192058031) (lf 132507192058031)) (lf 810733703893778460))) (node (node (node (lf 81605370723245044590002182) (lf 105558217064459) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449468967) (lf 9150620974244193681436) (lf 7449468967) (lf 7449468967)) (node (lf 123709085524113) (lf 1053965465221333068) (lf 123709085524113) (lf 123709085524113)) (node (lf 3482023) (lf 936853183077679166) (lf 3482023) (lf 3482023))) (node (node (lf 18143619768329) (lf 1080989263955099748) (lf 18143619768329) (lf 18143619768329)) (node (lf 846777897163571364) (lf 9150666019036560490540) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 53332690018337) (lf 1053968765098475622) (lf 53332690018337) (lf 53332690018337)) (lf 3522871)) (node (node (lf 87046201075363972919820304) (lf 8265006119719660945432) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 69823350956063) (lf 8412580088802280210486) (lf 69823350956063) (lf 69823350956063)) (node (lf 62129454227529) (lf 7453232280287582666764) (lf 62129454227529) (lf 62129454227529)) (lf 3441009)) (node (node (lf 11879637157) (lf 810733699934355484) (lf 11879637157) (lf 11879637157)) (node (lf 44535120453641) (lf 8265123235300205346880) (lf 44535120453641) (lf 44535120453641)) (node (lf 1657386792259289136) (lf 828753601907441700) (lf 1657386792259289136) (lf 1657386792259289136)) (lf 1080949679992307723))))) (node (node (node (node (node (lf 286725) (lf 819749699241558060) (lf 286725) (lf 286725)) (node (lf 12416508041) (lf 8633886960198017777692) (lf 12416508041) (lf 12416508041)) (node (lf 48933703852041) (lf 9150566950839874437184) (lf 48933703852041) (lf 48933703852041)) (node (lf 132507191877809) (lf 101166076330020) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1302663) (lf 1026926274868150283) (lf 1302663) (lf 1302663)) (node (lf 16040468655) (lf 9150666010240467468316) (lf 16040468655) (lf 16040468655)) (node (lf 1080978823360086160) (lf 1053967664244621388) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 3227913) (lf 936857581124190278) (lf 3227913) (lf 3227913))) (node (node (lf 10268893321) (lf 125352782102539) (lf 10268893321) (lf 10268893321)) (node (lf 11437512784544503578662) (lf 8043600170231632674868) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12986944728738332016672) (lf 1080992561886003306) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3440961)) (node (node (lf 123708011454623) (lf 8043681219631762702360) (lf 123708011454623) (lf 123708011454623)) (node (lf 12953575607) (lf 8265042165009354391606) (lf 12953575607) (lf 12953575607)) (node (lf 61030076604459) (lf 792710507210866700) (lf 61030076604459) (lf 61030076604459)) (lf 3424627))) (node (node (node (lf 2483101701) (lf 1116987273641295883) (lf 2483101701) (lf 2483101701)) (node (lf 129204361732267) (lf 8265006121918684200988) (lf 129204361732267) (lf 129204361732267)) (node (lf 119860593516738) (lf 1026930672914759752) (lf 119860593516738) (lf 119860593516738)) (node (lf 1859763) (lf 101166210678822) (lf 1859763) (lf 1859763))) (node (node (lf 5436088337) (lf 109960223506504) (lf 5436088337) (lf 5436088337)) (node (lf 11216124826914795126800) (lf 8486322023603420708908) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 66526426767385) (lf 8855446081551400173658) (lf 66526426767385) (lf 66526426767385)) (lf 3277079)) (node (node (lf 14698111123) (lf 7084252369413516525592) (lf 14698111123) (lf 14698111123)) (node (lf 9076653868811560468630) (lf 8412616116499787612212) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 106993846205060452603936802) (lf 7305631303900850290696) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 3178833)) (node (node (lf 1335331) (lf 8265123213309972791320) (lf 1335331) (lf 1335331)) (node (lf 106115691323553) (lf 8412697182392592056374) (lf 106115691323553) (lf 106115691323553)) (node (lf 1071985919098699946) (lf 7010510428015306260502) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3441023))) (node (node (node (lf 10268844169) (lf 1035926879402246196) (lf 10268844169) (lf 10268844169)) (node (lf 1351104630041640972) (lf 981870486714155036) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 6375989319) (lf 8855446071655795523656) (lf 6375989319) (lf 6375989319)) (node (lf 1693419988264484952) (lf 891809490222497840) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 5570224147) (lf 8456339467) (lf 5570224147) (lf 5570224147)) (node (lf 16174686353) (lf 981879282807177260) (lf 16174686353) (lf 16174686353)) (node (lf 745549) (lf 1080983765792981082) (lf 745549) (lf 745549)) (lf 3195173)) (node (node (lf 4228128799) (lf 8412490000317058220056) (lf 4228128799) (lf 4228128799)) (node (lf 136902151184537) (lf 8486484157588052852788) (lf 136902151184537) (lf 136902151184537)) (node (lf 130307497681061) (lf 101164197281800) (lf 130307497681061) (lf 130307497681061)) (lf 3490145)) (node (node (lf 1351717) (lf 9150611964845915668504) (lf 1351717) (lf 1351717)) (node (lf 1663171) (lf 1026920779055136822) (lf 1663171) (lf 1663171)) (node (lf 61030076833839) (lf 909809595080851478) (lf 61030076833839) (lf 61030076833839)) (lf 981868290710913048))) (node (node (node (lf 95118293082253) (lf 1008906378532012043) (lf 95118293082253) (lf 95118293082253)) (node (lf 8707709976289488486540) (lf 8634085118581622439964) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 62127843418185) (lf 1080973870188331080) (lf 62127843418185) (lf 62127843418185)) (node (lf 1720444884563509310) (lf 114361558040656) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1237015) (lf 1053965467167572064) (lf 1237015) (lf 1237015)) (node (lf 1466515) (lf 8634085127377715462188) (lf 1466515) (lf 1466515)) (node (lf 123710025195679) (lf 8634112179761805312100) (lf 123710025195679) (lf 123710025195679)) (lf 3211569)) (node (node (lf 14966579351) (lf 7379517368183718068248) (lf 14966579351) (lf 14966579351)) (node (lf 1548469) (lf 8855473082258443518004) (lf 1548469) (lf 1548469)) (node (lf 1071983720075411622) (lf 1071931485487693832) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3391851)) (node (node (lf 10846928735012479320070) (lf 774704902915325980) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 127007083520195) (lf 8855337980866691924032) (lf 127007083520195) (lf 127007083520195)) (node (lf 1080995317913600174) (lf 101165807894560) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 864776894657298443)))) (node (node (node (node (lf 548875) (lf 900814488306286603) (lf 548875) (lf 548875)) (node (lf 12416589961) (lf 819740899189112860) (lf 12416589961) (lf 12416589961)) (node (lf 12101532535098593320968) (lf 8634103152771341254720) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 1153054011731837104) (lf 90166933520420) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1695903) (lf 1116998268757737483) (lf 1695903) (lf 1695903)) (node (lf 12819226791) (lf 810742496027377708) (lf 12819226791) (lf 12819226791)) (node (lf 1522266157645053970) (lf 1080990361923141708) (lf 1522266157645053970) (lf 1522266157645053970)) (node (lf 3195149) (lf 999907975907491910) (lf 3195149) (lf 3195149))) (node (node (lf 12416393353) (lf 1080992560946429963) (lf 12416393353) (lf 12416393353)) (node (lf 101717107957911) (lf 8855256909476329340980) (lf 101717107957911) (lf 101717107957911)) (node (lf 141302345375905) (lf 630578720528236552) (lf 141302345375905) (lf 141302345375905)) (lf 3547567)) (node (node (lf 123705863938193) (lf 8633977029991542095896) (lf 123705863938193) (lf 123705863938193)) (node (lf 12819292335) (lf 8855337975369133785142) (lf 12819292335) (lf 12819292335)) (node (lf 1630361895557480490) (lf 101164465717260) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3408249))) (node (node (node (lf 188423) (lf 900818890580885556) (lf 188423) (lf 188423)) (node (lf 15772016811) (lf 8855301932278463594524) (lf 15772016811) (lf 15772016811)) (node (lf 5436448843) (lf 1117002666804346952) (lf 5436448843) (lf 5436448843)) (node (lf 8121147495) (lf 891803992664358950) (lf 8121147495) (lf 8121147495))) (node (node (lf 10805715085) (lf 123154362794060) (lf 10805715085) (lf 10805715085)) (node (lf 132503030849709) (lf 864785691555921964) (lf 132503030849709) (lf 132503030849709)) (node (lf 1794139) (lf 8634103167064992415834) (lf 1794139) (lf 1794139)) (lf 3195163)) (node (node (lf 2214830093) (lf 8264843990133075312664) (lf 2214830093) (lf 2214830093)) (node (lf 12953526455) (lf 9150485879449511854132) (lf 12953526455) (lf 12953526455)) (node (lf 15369789603) (lf 828753600028393480) (lf 15369789603) (lf 15369789603)) (lf 3342673)) (node (node (lf 3422871587) (lf 8855419023669752184856) (lf 3422871587) (lf 3422871587)) (node (lf 106115557171361) (lf 9150566945342316298294) (lf 106115557171361) (lf 106115557171361)) (node (lf 16175177957) (lf 792716003695263766) (lf 16175177957) (lf 16175177957)) (lf 702645113813434392))) (node (node (node (lf 900803498022609030) (lf 1080962874132037643) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 97318390292621) (lf 1053928081825824796) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027448519) (lf 8634103157169387765832) (lf 14027448519) (lf 14027448519)) (node (lf 17181909238) (lf 1071953475720249392) (lf 17181909238) (lf 17181909238))) (node (node (lf 10403111059) (lf 1035947767908483083) (lf 10403111059) (lf 10403111059)) (node (lf 3691421747) (lf 1053936877918847020) (lf 3691421747) (lf 3691421747)) (node (lf 630813) (lf 8855464099248444571744) (lf 630813) (lf 630813)) (lf 3260711)) (node (node (lf 6375596059) (lf 774702707247513624) (lf 6375596059) (lf 6375596059)) (node (lf 12685041835) (lf 981883683269722164) (lf 12685041835) (lf 12685041835)) (node (lf 1892455) (lf 7674737322161552801800) (lf 1892455) (lf 1892455)) (lf 3375461)) (node (node (lf 10773348923200854310916) (lf 9150620972045170425880) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15235375299) (lf 1035927978309894198) (lf 15235375299) (lf 15235375299)) (node (lf 69826438291503) (lf 1071939182069088278) (lf 69826438291503) (lf 69826438291503)) (lf 1026904284635267083))) (node (node (node (lf 94568470151309) (lf 1080963973643681803) (lf 94568470151309) (lf 94568470151309)) (node (lf 3288719403) (lf 8486529180390187106332) (lf 3288719403) (lf 3288719403)) (node (lf 101553310987325458780586000) (lf 1035947767908483148) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17248952545) (lf 12348883032) (lf 17248952545) (lf 17248952545))) (node (node (lf 10256632915856606773254) (lf 1117015861950873696) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 169328347856932) (lf 8855464070661142249516) (lf 169328347856932) (lf 169328347856932)) (node (lf 14967070879) (lf 8855491123045232099428) (lf 14967070879) (lf 14967070879)) (lf 3391797)) (node (node (lf 35736342732825) (lf 8412535036313332006936) (lf 35736342732825) (lf 35736342732825)) (node (lf 12953559213) (lf 9150639001836842729524) (lf 12953559213) (lf 12953559213)) (node (lf 62129454243941) (lf 8781343810401557757964) (lf 62129454243941) (lf 62129454243941)) (lf 3539307)) (node (node (lf 11745419427) (lf 8633850931400998748188) (lf 11745419427) (lf 11745419427)) (node (lf 13893165251) (lf 1008911876090331200) (lf 13893165251) (lf 13893165251)) (node (lf 62129856913489) (lf 7674737335355692335136) (lf 62129856913489) (lf 62129856913489)) (lf 1008892084880637959)))) (node (node (node (node (lf 1204359) (lf 981879282806915083) (lf 1204359) (lf 1204359)) (node (lf 101166211170440) (lf 8486322014807327686684) (lf 101166211170440) (lf 101166211170440)) (node (lf 114362699792520) (lf 8634112159970596012096) (lf 114362699792520) (lf 114362699792520)) (node (lf 1153054011597390000) (lf 8781415882289246978086) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 1140957193) (lf 1008916276754251848) (lf 1140957193) (lf 1140957193)) (node (lf 35737416622125) (lf 8486313016404165951532) (lf 35737416622125) (lf 35737416622125)) (node (lf 16510599366) (lf 1117021358502264908) (lf 16510599366) (lf 16510599366)) (node (lf 3244303) (lf 114356189331536) (lf 3244303) (lf 3244303))) (node (node (lf 85232590831888008332066826) (lf 1117024658043895920) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015642841239) (lf 8043645206227906461748) (lf 105015642841239) (lf 105015642841239)) (node (lf 1153045214564843680) (lf 828744803935240200) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3260743)) (node (node (lf 123708011454617) (lf 981868287690899480) (lf 123708011454617) (lf 123708011454617)) (node (lf 35738356162593) (lf 1008906378532192310) (lf 35738356162593) (lf 35738356162593)) (node (lf 131407411962059) (lf 891789699013197836) (lf 131407411962059) (lf 131407411962059)) (lf 3506553))) (node (node (node (lf 1237127) (lf 98961147199499) (lf 1237127) (lf 1237127)) (node (lf 26941055131685) (lf 8043681221830785957916) (lf 26941055131685) (lf 26941055131685)) (node (lf 1495239061920104460) (lf 8486484168583169130568) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 7986798647) (lf 1071947978162110502) (lf 7986798647) (lf 7986798647))) (node (node (lf 11879456905) (lf 125351037075467) (lf 11879456905) (lf 11879456905)) (node (lf 12953460909) (lf 8043681230626878980140) (lf 12953460909) (lf 12953460909)) (node (lf 52232909840411) (lf 8634112174264247173210) (lf 52232909840411) (lf 52232909840411)) (lf 3391773)) (node (node (lf 10537361549) (lf 9150287705672744402968) (lf 10537361549) (lf 10537361549)) (node (lf 16711622839) (lf 1026919677798481972) (lf 16711622839) (lf 16711622839)) (node (lf 15772442819) (lf 7305676339897124077576) (lf 15772442819) (lf 15772442819)) (lf 3227993)) (node (node (lf 12013838499) (lf 8486511163792654336024) (lf 12013838499) (lf 12013838499)) (node (lf 9445602264933595545776) (lf 8634085132875273601078) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1957999) (lf 101165136805910) (lf 1957999) (lf 1957999)) (lf 810731499300257803))) (node (node (node (lf 614411) (lf 98964502642699) (lf 614411) (lf 614411)) (node (lf 130303739125901) (lf 8265123215508996046876) (lf 130303739125901) (lf 130303739125901)) (node (lf 14966972619) (lf 8634112164368642523208) (lf 14966972619) (lf 14966972619)) (node (lf 17181909176) (lf 104465953521726) (lf 17181909176) (lf 17181909176))) (node (node (lf 1253523) (lf 119855828156506) (lf 1253523) (lf 1253523)) (node (lf 12282405043) (lf 8265123224305089069100) (lf 12282405043) (lf 12282405043)) (node (lf 69825498701855) (lf 9150621011627589025888) (lf 69825498701855) (lf 69825498701855)) (lf 3244331)) (node (node (lf 10805829787) (lf 810731500911099928) (lf 10805829787) (lf 10805829787)) (node (lf 12819194011) (lf 8855446060660679245876) (lf 12819194011) (lf 12819194011)) (node (lf 61029808136231) (lf 8781541966586139164680) (lf 61029808136231) (lf 61029808136231)) (lf 3539301)) (node (node (lf 15369281699) (lf 1053925884144992280) (lf 15369281699) (lf 15369281699)) (node (lf 1876169) (lf 9150666024534118629430) (lf 1876169) (lf 1876169)) (node (lf 132507192090831) (lf 101165405372442) (lf 132507192090831) (lf 132507192090831)) (lf 1116976279532273688))) (node (node (node (lf 385035) (lf 900825483422728199) (lf 385035) (lf 385035)) (node (lf 3154468903) (lf 1026906485403975708) (lf 3154468903) (lf 3154468903)) (node (lf 132505178595529) (lf 119855223881804) (lf 132505178595529) (lf 132505178595529)) (node (lf 3187075) (lf 891817185730150462) (lf 3187075) (lf 3187075))) (node (node (lf 12282224791) (lf 1035953267681312868) (lf 12282224791) (lf 12282224791)) (node (lf 103916265447589) (lf 1035922480751755308) (lf 103916265447589) (lf 103916265447589)) (node (lf 6510338129) (lf 1080989263351119972) (lf 6510338129) (lf 6510338129)) (lf 3359031)) (node (node (lf 53330676293657) (lf 819738703521300504) (lf 53330676293657) (lf 53330676293657)) (node (lf 1564735) (lf 1116991672091082804) (lf 1564735) (lf 1564735)) (node (lf 62129454243913) (lf 6272640659568023879692) (lf 62129454243913) (lf 62129454243913)) (lf 3342703)) (node (node (lf 15503581351) (lf 6715425576528734748700) (lf 15503581351) (lf 15503581351)) (node (lf 1646665) (lf 1080969471202000960) (lf 1646665) (lf 1646665)) (node (lf 1657386792662138960) (lf 936836689329520672) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 1035913683047514123)))) (node (node (node (node (lf 1597587) (lf 1035922481355735084) (lf 1597587) (lf 1597587)) (node (lf 10994466657705893576714) (lf 819740902544556060) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 99740291179273090748661770) (lf 9150666030031676768320) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 811059) (lf 909828290939273254) (lf 811059) (lf 811059))) (node (node (lf 2214731785) (lf 1080973869248479239) (lf 2214731785) (lf 2214731785)) (node (lf 62126769446957) (lf 819749695282135084) (lf 62126769446957) (lf 62126769446957)) (node (lf 135254830006422) (lf 136347898544204) (lf 135254830006422) (lf 135254830006422)) (node (lf 3490065) (lf 122052770775128) (lf 3490065) (lf 3490065))) (node (node (lf 120407060603027) (lf 136348502573176) (lf 120407060603027) (lf 120407060603027)) (node (lf 9076653869361651925158) (lf 8855301945472603127860) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7181475939) (lf 7305604282303086018568) (lf 7181475939) (lf 7181475939)) (lf 3490121)) (node (node (lf 8265006124671624773784) (lf 1053925882802569240) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 106115691421881) (lf 1080963973643862070) (lf 106115691421881) (lf 106115691421881)) (node (lf 1071986469458690250) (lf 1071933684510949388) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 3416479))) (node (node (node (lf 9739988966106397196292) (lf 1008905281637974068) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11068262641749675245580) (lf 8633977032190565351452) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 7449747535) (lf 981894678385999944) (lf 7449747535) (lf 7449747535)) (node (lf 2023655) (lf 936849889374634032) (lf 2023655) (lf 2023655))) (node (node (lf 14027202705) (lf 131950455947340) (lf 14027202705) (lf 14027202705)) (node (lf 132504104607917) (lf 8633977040986658373676) (lf 132504104607917) (lf 132504104607917)) (node (lf 14899962010) (lf 8855491117547673960538) (lf 14899962010) (lf 14899962010)) (lf 3211553)) (node (node (lf 846764701413228684) (lf 7379472332187444281368) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12416622745) (lf 1116991671688069172) (lf 12416622745) (lf 12416622745)) (node (lf 195720049893474) (lf 792708307113869320) (lf 195720049893474) (lf 195720049893474)) (lf 3244383)) (node (node (lf 15235080355) (lf 1008889887871205400) (lf 15235080355) (lf 15235080355)) (node (lf 9445602263833815416992) (lf 8486529194683838267446) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 62129856897071) (lf 8781505945485701529622) (lf 62129856897071) (lf 62129856897071)) (lf 900803497418096664))) (node (node (node (lf 81000833945388945089052676) (lf 100064618446902) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 130303739076749) (lf 8855419025868775440412) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040845519) (lf 8855491107652069310536) (lf 16040845519) (lf 16040845519)) (node (lf 17181802684) (lf 108864000032838) (lf 17181802684) (lf 17181802684))) (node (node (lf 1286297) (lf 1026943867054456843) (lf 1286297) (lf 1286297)) (node (lf 1499315) (lf 8855419034664868462636) (lf 1499315) (lf 1499315)) (node (lf 105785658228184424664121374) (lf 1053965466563592288) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3440941)) (node (node (lf 10671579287) (lf 8486313005409049673752) (lf 10671579287) (lf 10671579287)) (node (lf 104466222497946) (lf 8634103146174271488052) (lf 104466222497946) (lf 104466222497946)) (node (lf 135805726941383) (lf 999873890375893000) (lf 135805726941383) (lf 135805726941383)) (lf 3178857)) (node (node (lf 15369347237) (lf 6641602571436743295004) (lf 15369347237) (lf 15369347237)) (node (lf 98531217785703672605851654) (lf 8265042170506912530496) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407411994831) (lf 828759099197227040) (lf 131407411994831) (lf 131407411994831)) (lf 810733698323546123))) (node (node (node (lf 1187975) (lf 981890277923356683) (lf 1187975) (lf 1187975)) (node (lf 7449600047) (lf 1035913684658733084) (lf 7449600047) (lf 7449600047)) (node (lf 132505178546321) (lf 1080987063388209228) (lf 132505178546321) (lf 132505178546321)) (node (lf 3547567) (lf 8781587032269226901566) (lf 3547567) (lf 3547567))) (node (node (lf 48930482233367) (lf 1080989262411497483) (lf 48930482233367) (lf 48930482233367)) (node (lf 1499191) (lf 1080958477025542188) (lf 1499191) (lf 1499191)) (node (lf 53332689952801) (lf 9150666050922397696102) (lf 53332689952801) (lf 53332689952801)) (lf 3309887)) (node (node (lf 87046201075363972919787536) (lf 8412580072309605793816) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 69823216672815) (lf 8633941017687197483062) (lf 69823216672815) (lf 69823216672815)) (node (lf 66527500738633) (lf 747674510937079820) (lf 66527500738633) (lf 66527500738633)) (lf 3457393)) (node (node (lf 12416508069) (lf 8043591149838238384156) (lf 12416508069) (lf 12416508069)) (node (lf 57730333745223) (lf 8412697187890150195264) (lf 57730333745223) (lf 57730333745223)) (node (lf 132507192107217) (lf 765702102512386084) (lf 132507192107217) (lf 132507192107217)) (lf 1116978478555529244))))))
set_option maxRecDepth 524288 in
private def p33848 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e1a37dc7930df51d4e3c987528dbb1e7c36e46b78f3e1ada247c78b091d1d263c587608e6f1e2c39b470f8f363eaa386c70f0e191bd638786f48dc71c3c37146bb8e1e1aea055c74901551d1e3a487468e4b1d24392471f8e921c7a3b1c7810ed51d763c0875c8e3b1e0438e47558f021d52399c7a30e651d663d187648e031e8c3ac45278e02149a3a6c7010eed1d2e38087628e8b1c043a2472f8e021cba3a1c7430ee91d063b987408e731dcc39c46c38ee61b0a398c79d0e611a7e3ce869e8d8f1e7436346218f121882399c7850c41149e3a685268e631d2c293448f8e66123a34fc731091d02ae34f80aa9fcb18e43274fe38c76194a0fdc03903f50fd601d83f481f300dc07c404f806a013a7c6c1091f193f8631c8f3c9d4f00e47534fdf82763f3a7eec10302f53da60ac8037020a3da2022c505080e01127edc53700453f6633a865e9faf091c7eac6f30dc31e043704fd38cd61b9e31d864e8dab1b9c36a4fd1815a01aa7e7c0af00d53f3626184f08dff02f424343bd8e861bfa1dac3bd0cb60ed2356c79b0d593f2e028809b047a00a402e4fc98196008a7e3c15901253f161f6849c9f870a342f5469997522eb42b78ba683d300c40f4407d8d3201f27e0c0ad00d93efe05f8fbd88a2024a7ddc2b101253ee615980929f6f1c443414f778e261c863ce87208e2b0a0404942c18582024a34bc07d1eee03b2349c07d0d261a5c3cd878b0d061c54020800907b90a0e01c8283012501160228f8b02fd3ed618180ea9f670094030469d8d3a01f27d8c07d0d261e6c34180429f5f00b407e80ec9db313fc76c4fad8d0e1caa7d5c69300f93d767ae81e89f5302847ad4fa7813e3d9e01680448da303f404f827101d51aa627f847281d700b407587430da2079c00880071ecd03ae016868b0d5203aa7d2c12b02f53dae03e8f6b02fd1ac635286b08db31d0c36c4fa3850e17aa7d0c1b504cd3e360648f8c8e371c0438d46958d2a01f276cc07d08e63b643494f9f850e1832348c6870d21087e02a821e9f3b1a943604f9b832e14627ccc7910e0d3e5e31686488e771e7c39d47918f261e4234dc69b00f93d1e7a382ea9f2b06441dd4f938ae23af2034c0af00d11e863d187a11e993e4622980929f1f117c2784f8d806e059418980f88d9b1e2c3664f8b8d821a1e3c586869f130bac7c3cf470c911b967a486488d1f1e7434742a78dca0a9a340c6810f42199a7c2ceb10e9d3e0e3658f7b8f3a1b527bac191077d1b26059806c8cf300c47bd442b889a10aa33bc6c90da219dc33c86830e323dd27c0c69700f93dd67ba80429eff1e2c38a4f7d8da21d0c38c4f7b835a07a2075c03f000a03aa373c79d0dcd3de622680928d4b1e2c3524f778d4a1e2c34b46eb8cf21baa7bac00907bd01a609d80688d431e6c3504f59805e009c04f80fd007e01f47ac86828d671dcc3594f7388220f627b8c28f06453dbe3cd86c88d5f1e7435747118f361c427b6c6bd02f53dae7ac86bc9ed3032407c46a78d4e1dcc3674f6781d600fc7b2c6a10f361a0a7b1c6790da13d860c885169ebf1e943b3c79f0ecd3d76368807d0cf21a6a7adc2a50dcb01f43728f598f361a4a3bfc3370ca119f633e877e9eaf18b43328f559d66191a75bc1e11e151bf63168eb68cff19fc37e4f53837a06fc3144f459e8a1e827a8c04d04313d3e07883229e9b18b43334f4b8c963d261768f478f1e1bbe3cf86ee8cf71e4433d870707313d16340878d0c953d0e14a83989e8318f433683330ca53cfe33486509e7b19a43274f3b8c5a192a79cceeb00453cde31a86669e6b05dc1cd4f338e061bde3d186f69e6305d41cd46f18de20e6c33d87069e5f1e843d186ec9e5b0b3c1764f2b809a105a794c66d068a194a3c3c7870c413c9e0c885189e4b19ec37d83089e470d741af82e504653c8678d86289e3f1ae478ec7930de10ad616482b501253c6e00e801f0a753c660e1828d04650a2614482329e2f19ac3274f158cc617dc246c7a10f461de2241c483010a1232789c63506f20c1a788c35d06c206d4787c28b04653c3617a80cd01c93b561e58ed49e170cec784c36d05f93c1e0828f05819203926fbcdf71e073c0c2b7857b19213c0e64d8571191d37de6458c890aea32126f7cdef1be20fec6fb4def880a0ffc6f74eff9dfe356c1fd8d509e0319ac32b4eff9dee35741ff8d4e9dfb0da41b04efb86de197a77cc085011e067277bc40507f2355277ac03b0c7e0fd2085c035016a042c0274ef380120014000843b07f20f7407687171de31dcc3534eef86ce0b6417e4eed8116008a775c1b7037218a2774c63f093200ec22a83f49dcf117c0494ee58c46126a771c66d0cad1cf631c8654834b1e6c39e419f834a02040cf4ee188a2122a76fc08d03413b7605d82ca9db711bc3888ed98f361c9a76bc2870bd13b5622a84269da7143c32f4ed18a12197a767c15d03360674766c6730cbd3b2e24d84990c7e3b22762c3c71d893b26227803b08220f141fa4ec7806a02e420a804e9d8b113421341db83b6008a761c631094a192a760c3750cbd3afe1b8865e9d7b19242a08ebb8f1e1d463cf87509d7311d423e80929d6f192475ac6651d671e34758c7a30f413abe33583390ca53ab6318864a9d57186c1754ea9853e17f2753c1bb051207ea752c29f04813a8e233846d1901) (ReplayFast.packedGroup 6 0x9c43c046778cee07a28b3c36906b945960d4916384fa07a27f3c46f1fce1caa8b0c0ad009d457e77683f4a2bb11741fa515b8bbe14c42b15159810a020c2f55157878e109a8aac36b0cbd03be0a580c501dd454e01781530d35184630886590c294186830864c8b2f11642cb83cf0851454619783b8a1730d9485c514f91c60f624b8c9710ae225ba8a6c78f0ea214fa8a5c3650cbd45263178646a28f190c31451458af63e5a77dc6731df51dfe31e877e85df187c17751438a3e14fa8a0c643093544fe2bf853ea27b15ec89dd13b0eaa150430c861f1f1144ee379879505de186c3244f958cba19647ca51398c5a191a89bc65d226b01b409f51338c86125a898d08905d944be28f90970b1144b62dc85250b110f4e1e98022a2570de41cd5129876e449e14a85f8a24b1d4c3be51238a3e1504845d08b0ead448623385f6a23f18e4328511d832e0efa88dceb10cc944662d7865ea22f16dc33251158baa183a889c6311d7944463aa86f2a21f0d0c19d80e49f8b18fc7e245d38ba61d0c34d510d8a3e1502885c67d0bed40ee012844120753c9679287a6a15b0c2433f87988ed7009402086910ed5070e1b790ac838307040e18628a213196c17291078c52070c1b051058d920dd40355103888a0f0c2ab83e2a203031434b50ff80ae110c38750fd84f605547c0424f8162093c03650fb8c66199287cc0bb21ef056c04950f5817643ce0ae8092a1e315fc2bd8c58a1df15d42bc857118a143b62de8c648f431e843c650eb8aae3a2a874c57b21cf1514872cebb0c9136a601b8da8a1c7147c2a150e19d4e085286fd04b0b1543762fc90db8cfa1e5286cd0611d5940c681883dc9b8b109c2d34da980761262186cdc31b8a154c6d44305860a186c18650d7804a10c402f50d5896e107270bc2751c2d434e0ad90d1850a0e4a08ac14b0229433e7d68470a19b0a2c0494697805e1a5a865c5332193190431450c7810a020c2f346d584de0a9436a821ea18b11242a883dea13b115484e50c38b1643061bb90bf843a0d6a85ec355200d42ee78e8706a1730e1c16f835aa16f13642e48662a16742cc1df50b588be3b5a84dc197213542ce8018518a16314742a050af8ab61c043a750ad856e0efa855c3451dc542a60ee82fca14f19b432f50a58b761992851c28b072542862728428a13f16a432f509d87960fd284dc5190a2a0efc80183b8a13316cc32f50978a7e1d4c3b450958cd2197a849c3410cad42460e682470dbe3c743a982ef0c3e150a847c5af0c2d41c68269071086d423632786230a99422e37a82eaa113187c29f50878c86127a842c6430641420e33882c50c1d42063398510a0b719bc32f48e38cde11ec28c48cf859e0de418448bb86da197a3fbc7f720b6233c45d84cb11c641fe090907d89c612fa83dc64301e20c8283cc22d1df941de2dd858ca0eb14ac2cf507383220ee2838c7590e4541be32180f1093541b609084bea0d7197432d860ca0d319c416283bea0cf19c432f50658a5e14b401142c180ae01542c642af855e0b02831c3690cbd41867cc839aa0bf063c0c180928fef1fdc26788baa0bb0a7c122505b898e22ea82cc6e3048d415e1bb839aa0ab08b42d050538a561532828c22d06b5413e0da8232a09b015c02a9042a0971e443b45049856e0eda823c451208b120404950438a3e163a820c0310e323dfc7b18f81001a07a281fc0af012540f6059806aa01302f480447138d1e1c4a81dc3c3080640e61ef8fb7008540de0ae80bd1f7940d6298859ea0671a6c1de8382a0633edc020502f89da12f2816c10901f140ae3148eeb004614b40f1502989c612f27fbc5ab1fed3f6e29c8fda8abf15742af8628a04f14ec3145025850a0b2a1e6c3cd0c51408e22783f4a02304ec80850218c46194280fc2d705f9407621e870ea03700dc0b28092a0330eb432f50178d22017a80ac10901c9404e0b380f8a00f0e4c1b59006a02304140cd4fc7806e3f1a807c60b0c12197a806c51d0a85402e0488484a013142c0d04115818a0452803c2df06c140161c58092a0070a140b48fbea00305a47734fff8a0a11ba7fec5d701253fee3a686d29f57117c7d54ff984e2154c2f885d09dcf0a4c7734ff78a5616927fac5310ad13e2e7c5817a9b2b36542aa8d9a9fe70bac377870507313fc6227848484bb097c12e865e9fdf0e9432f4fed80420f627cec4fd02f63e740764f6d8e1e3db27f5c01d03c53fa677581e29fcf1a1c0214fb388ba3ebe1e283f48f27028420387929f570a4c2f44f5d82ca3d6606480f884cb11ec30b426184ca19741304ef78e4e11ba774c3c507b11e8e2d682668f3f1c341cd479d879218a23cdc14f0e1d1e4e2f9843f08e11e2e14983928f131bdc37647878cd2195a3c2c0bd09090c96321831e863b0c743128324808b00b4022478180623d7233bc0330ced1dde0a28f588eeb3ba424d46a9887a1aa23b9c1451f5d1b460a286d08ed701447d94765880e3bda021c02d008500fe016803e808300b4020411580a604520f3c03103cd0186028806080cb0144032422180aa088208bc053022d0f7e01983de80bb014402e441f80ae107a1eec03307b90f8e01983e287c300cc1f041eb806207aa0f6c03103d903be01780ee81db00bc076441d80ae107202fc05100bd018e02880628447015411147618f26)) (q (ReplayFast.packedGroup 6 0x458a688cf450cc5343e25d81288f8f13243e34d0d853e0e72403c2090a9900fe0a2809f007d1fd632183268f9300ec01c863f0ad11c7e86d85f6807f03f47c5803e80c308f403046d187624062206c1a903cd0eb62de8558869b16f41bc90fa849b1c7c20641398ce6197c1d78514805700ac075c4d11b5100ae3e4802b01d60ff4201840102723a5c1fb840108060d3401d87b10cbe1fd48d7808900fe00e401b83ad0412383c6fc8e351b9a009c04f80fd007e1a0c7b783690596181c750855722c904e601580eb08020ff43e4834d049a1b4473381390a311b463e4802b01d6100412687f5080600ec01c8037235e37e471a8dcd1c96027c07e81450da209c47da82ff234a3a023fac50b027239b2284c1cd05e244442a2424d869a073c1fb87b10cbd073e200840307fa3a5a075c02b00763a143e4802b0a120d341fb8087007600e401b850b01d639746e08e2d1be2027c07e81451d161ec432f81cf1c8a09c43688fb505fe39dc1cf878b0c1e159c74685530be224220e7c03b075a08247058027007600e4716808900fe00fc34186851ede1b1c0e782cb0c0e3a342a99164839f06a411a824d039e38ec2b9867984ee19e2075c02b007646bc015840b0f921424285834d07ee00ec6f980eb0f62197c3fa91a51cf11fd601b803b1b86051407e809f0072470c71747b1811601fc8d4848681d700dc01d8dc3028a03f404f80391c5e022c03f82ff0da2391c243803b006e370c01c8e2f0c0e3a4413e80ea8d7f245c14f888c8a1300ec3d8434d80760d3435f85090f633a242058e8e8d7f00ec742434d87fa100c2008e9f0a123a5a015c03b006a00ac77f8d55007600d477f8d61007600d477f83f91ab907263d08f968273043400b82f9027a0392015c7c91aa600ec01c8037006a1424285802b1a8634bc6a3811123120ffc7f187d90fae18b47cb878d1d6246fc33185570fa100ae3e48d530a1614246ad83f7011601fc01d8039006e00d400d8487039200ac1ff8d191a62349c8dc80ff07b246a46868ed10272181c2b38d570aa622e43e880df0fea016c1b4881e827300d401d8ed105f2142c69380391a6200dc68c80171a7a1ec40ef86bf1a3e04e41a880e5069a34dc19a8d4d04720c0c40346bf813200d401d80371a320514096817b0d7e1abc08a47b180724712015c3f70a1200ac03f808b090e00d48dc8d10805700e401a8d35039200ec01a8d5507ee01fc045848723523b44028850b006e00d40158d1d1a5603fc0a280990f62181c6b3827d0892155c68747b1806a142c6958099006e347407f83f72352142404380170c1e35041b48d1b1a7608e43d880df09c604a47628d229a37022400c823306a2166c6914d0f8d2e461400983e2839300d4284807f07ee022c24391b91a1e006c1ec8d610a12472c17c8369007200d4699803b1aa2155428491cb0a1634a404c8051006e346c0a28d211a7a181c2b38d630412207c423827d089234b40e487809a4300e401a8d33007635442aa865d0112006414a860f236608e469c823306a20dac2ea8d21025a1fd28d9d1b3103d472e1fb91a90cbd46e603f91050d9244062d8865e9a7b00ec01a8d3c9a4700e401b803507fe347469a8d2b1ab2348c138814500ae11048804d3d9a8234f41ff8d3e9acb18c46afcf871e59354e01a803b1aa6357c1ff8d649a9f048416f835c8f93353c3e483fd080646e23e4cd5b231a23bc01a91bf11c215e46b08d5b231a23bc25387c901c2464441f88f30c863e5c43291c18f1e46ee3778f2c9a9f0fdc045807f007600d424291c123763a146a751c187ee022c03f8485007600d47428d50a37700ec01a87649d0b3a1420384091d153a16742840b1d0d46ae25d9156835f06c40d78732a30b1c5c7bf8ef11f02002c0764d5b89e646ec8c691ab23820fdc01a91851ab54726294854ca38f188c24e51c5806a085238fc71f0f2d470e13d8fb4a383128425187d701be13343ff51bf8c7e46428dcc3f7011601fc20091b8a37746ac1fb803b237646fc20591851d0946fe1fb808b00fe00ec2428e86a37b19c48a551bb88020fdc201808b00fe46ac8dcc4851d2d15ae37782f08acf15ac3118566a35f46bc20584011cbd46be72e84031cdd46ae01d8035235646bc6a184071cb946de25e8128a35f46bc2048407235600ec74551b5a29a19328d9c63f22e146c63168662a35f46ac8c6803b006a46bc25084a30a0a1f5c0868d26a35f46ac01a803b1aa146b60d49168a3570ff41fd83f9006a35828d4c01b0b5e0f6220ec3c30839469e0a59100a34b0224043839f0725468e4128851039a24028d0c6ef05d5467e28e853ea30707342a25039866e460a003c015000e40e28cec6830e220f72389c71300bd466e3e4846d0fa9466601d8035082d3fce1678ff2a32f422c8585195807600d46b185571aa1464e01c8037006a34cc6d580fd1bb5464601d80370939463e31985bd1e29463601d80370c7612728c4d189006e00d48c5cd4701fe345a8c4c0351a49461e0d1837103394616045807f0909460e01c80370c7a0b7c191518186f23cdc8bfc39922fb1c343d5517b8dde0bb28bcc295042945de44b87bf02ee21e26f6c3031bd945d61b283baa2e700dc01a8db51a8a03f46f25171807600e48b7c5290ad145b6344871707fa0f740048040a2d7166c2ce8562a2d3) (ReplayFast.packedGroup 6 0x185a933d17f23e13e8e7d18616a4cb07d418e4f3d8c763cf2931c08d033549860e69211a4223ab27a3c2cf1e8e192a92fc6690efd4976144832f0dc5496e146835aa4b32ddc2e28b689f730b1c7dc52578c7e0fb424b525582ea05bc4ad5253839a1474928c2cf2116150a90fc62f243d493e2db91f0a49b065c28a524b839a492616782eaa48f19a43065245a392159c0fe8610a14f0d948535243839a0bc2920c5250b8a1622101c6510406183a91fc47b0c1948f61b282df070e0d7291dc6410dc548e6167922ca46f11342885235889a145a919c2bb242947761bc91dca46314fc75d9138a45f0ddc1cc522d838e0baa915c21b24533f441355227889a11643095225824e12fa911c44d08514886316921f8ae2192290ec47b23e5486e15d8616a43318fc2b151dfa3be2dc290bc3cb08aa10a23cfc79f0f5548560ef8262a4273bf41ad8161025148461678f468e4b1c9424c456d8c7215b28cbc36f232d483e8e6864aa41b187c2c7520b878e482606d8022a40f15ec2bf8a40a40b480c62084a71369480e25084a51315480606b8022a3ff023c1c94fc9878e3f228fec36f214d47ee06580e4a3f300ac4524879805621e286cc37921b147de015889ca29345245b551f58cd6197a8f9c66f0a2147c631a83790cc947be0fc8566a3db18fc24b4dc38c5e370c89651eb8aea475c87ed0fd0f4d47a62ba9148a3cf188c24b51e58b02191a8f1c32123c3057c0678128a3bf0de458651dd8de23cb28edc57b0bf1476622c85e68f5b18b43d68768a0970adc82551d78c6616f433151d58c76125a8e9cf1d05e147465898379160531662dd85c518b1473e2dd85c516cd47362b5878ea397008c3b2c2e70c51073e0e78764a10f03d484351c59e5a42ec1ce51c38afe07228dcc66f0a2d46ce2bd8ebca35f0af413551a58f42192a8cbc2b704d535466a88c5ea3133ac487c516d8b763d5a8b1c6f505d945368e08eaca26f41dc2dd91058ec61ea4332510182ea436287ec7911f2d43e62de90faa1e3055c04950ef838e0bc2857c579199520be015882ea12f290c2bd8a40a0eb18b475e507183be153282cc2b70769412e0ef826a9e3f3c7c178502da09641da80cc46d0bf940460bb8922a0130a343074fe782ae06827eec28d0bcd3ed62b791969f3b028c7f34f8b82923e72022c0a3008934862b78d209a3715c468d43ad8c660eb27aac0a322d93d1601890fc9e53027c7ee4d238b5a348a030c02900c13c662b890f09dff0a1487c42658cde0992354c0a70d5134c60b18d309dcf058c6874e9f8ade42c2747c3791e6d3a360b4878a9d1702cc8824e8982ba4022705c2d91c153a162d59074868f0d1c77145998b323c62740c4c5099622aa73cc7f1099e22c273bc05100aa1fe43ed87230fe53916722806c9cdb083c3084e478aae001a722c083010a08cc01084289c77117c14680929c5b0734123484b909620742d58820909716cc2d688f8907715d432447ad8f221922391d04d039a41643b746e385be0c7a199c3490cad01a63d6883100d2213c371805700a220dc2338333105a0a7c40285b30b5a2114838884a8667215c3718295106e133c3ef8e2d10823e541bb84c710761eb44188069109e0ccc4298581039210de268906c866720dc26787df1c5a210437182951f2a0ddc32c865d03220efc3d6883100d2213c233805700a20ccc28a882b09a210dc79b8eb10e451eb63d688411c5b132c41b47ad80d238b441b83d70f5a16d2716c069109e16cc2d688451096413428f8e2d212d1eb63718069109e16b4402829f105a1db414a87ad0cb20f4426787df01b606447ca80230a3214540b4853908fa11d489b8ee7219a12ec2d347538ea615023b6c83b098e20da392d1331ed11856262883a80d338ec2d4884b0b5e2114826876d0e4a20dc37182950cb2015c02884cf09961f7c420843708c2185403488310afe15cc4298fe10fed01a62d485b10cb2014c02b805111c61444099845f07a201a42148d6a9c7716a442585af108a41343c1c7690ea6450a371c05100aa1e0c42785b10b5216bc402884b108a41343b786e304891e0e02b80550f06212c71d876f0dc61da43a98e450f06212c0288055048a20142d99143108939163c1884b00a2015471688450b662014122805700aa1b6c3ac8e3ba0ee215a716c6590ade15ec3fb8fe510a51e0e02880550b5a20143c182449adb18e47944783906e16ac42285ad0cb2014c02886e30f0638b4429857b0bfa11842348841099e131c3ef883b024214640348d6c9c5b1b8438486df0ea616ac42286591c5a1fdc717c51d0ade14fa716c6390ca23ca419b882d10560e641bc88569c170d9c1ad46938d26000c00790309b87412c3254d638c4e15a26aec52b0b5615326adc2d906ce0d7233bc0b300dd001e00386769aaf117c0b484f09aab15f42bb858119d5354e6a88c5d0b72318a6a8c5bd0b76315a0e7c1cf1dfd1d960e78d5d0eca35820e7c1cf1d0935362b7857d0af6316a6a0cc5321de313269ec1a904f6079a69dc6290f3a34e629a80229a6f18b47aa8662851306ec1444d3582b202bc8084d3188ae12ec2784d2d86ea34a63379100861f0324187902c9a4f05941c945e5836607ea2f1c5e301221792691c22d04c5348628e90b10b7a42ba68fc19d1df6066a68dc62f0a3a45343244d198aae))) (q (q (ReplayFast.packedGroup 6 0xa7c2fc47018e021de29b2c29d052e01f29b1c28106b54d862dd86350cc53c8e1c98f22a6bf115c214535d8852130a9adc21d0b1547a62e490db23d14d3e31f934ea6b30fb420b535783e615a29aac33120f548661f69218a6a719049a753518b5e47229a7c3ed0ad14d362dd85f6a69714a4864534989a249ea9a3c29f0cf5437e86f8648a68b3f5c1755343859e18c418353419ed23b2a99fc62f16d54cf601587bea6774c541ad5339859a18b47a54bcf8c5a18c43178bce8867038c219533780564cd644984cb112d4cce41f9318886742fc219533189422552997c46908da2c82996c4a716494cae29285b90b154ca62b4856303ee179a78ac5bb0c6a3c52993c4cb16814c962658b3aa647132c59e471f96ae2c942dd913908ce1c7a219c43326434c74960531f8b022ca2595cb6d0b022caa69bc5bb1a6d452689c9148a63b132c2628b32a6374c541ae531986d64c540119317823a3c3a98ac2e505ce008a35fc6bf10494c4626584c517294c0e14f8398a5d30a04119459986b616643144433886642fe836812109863e2e22b92d697db132c64d49a78996325a454c5bb236110ce95c90bf08664bbc45492c907ae4ba2454cbed260510ce45490bf07ae037c268843325d63e2c6538ca9134e30cc2dd84a70b0234da7c5d2eb217e3e2c96450bf87aa18ec8c680db00462326172852f0c5122a695c88c9262213142658c75115242fa988c3d711922fb497792e9898a132c63992e9184616ec2368581261f1c7c89c4bed898a4bbc2d791bd0c5a0dac2658bed25d24a643258b950f1e1e3416f93130ece3ac463790c38a4a171486190faa613129425080df131d4c0e1b5916925914ba625292e8a5fb05ac1da52e981be265a93cc64103f214a42b248c991924ae28b4c5af2129232621992eb22d2329c46485bb07ae31ac6198467261242fc65451d5a2fe1992885c79508ce16048855169a5d63e2c26392c9115e42fe1eb83d523aa036c85f863b00460b9431450bf8a5e14a48af4f8b88660f5c1b592fd098e16ec5648c250b023e5c37e87ad0f1e2ff41bb82370dde087493c82ea97fb16ec3c7878d0ece3ac483b84b323611eb686e8f968b9316f42ba85f688670dac2d791bd212a4ba46528ad717fa32a463585c907ae30cc3d68ca323924c4c0e38ba5249210cc37986ed0dc23ac4123858723e11eb629285c50af23e5c37e878f06ee0de43b38ba50b160b7c85f45c986d616bc84a8ca90c5a46f45fe8ca515ae232c09583d718661eb465191c92626071c5d282cf06f249247f986ed0dea1bbc14e8eb10dee1e6438291f11d1e3c4c1848ead225617240a49169094e00447c552e986d64ba498185af212a46f4987841b190218b41eb8c25262231ec8e49313262d4c462bc8f970f1a3ac4259927aa61f16bc84a91bd262a4b242d7862d07ae4c4498791c9262f071c263930117de22c4167837924923fcc376829d1d621bdc85b8e8f1e26136c25881af22d14c562d7909525920f5c989930fa6224c3a989c52925614c4631692410ed21e4432484c70af23092987c4c718f526e625380df13714c3604681691e454c2e23693098b021c7c7cb5307a3e20de48bf52af843a4aba982cad72607131c5645301974a131c5cb52ffa3a61b7a97ec4c718fd49761c390b90c86497297dcea50dc21c241cc52f980460b9469d52f7839a15ec97ac62d23412f56316863117a94bce14f81cd1fe546867cb8ebd0f1e187c8d052f1a5d64bbe26592ed898a31c2975cca525d3131c63e52e78f323ab2972ca07099e2cea96fd2df14cd4b862d89062a5bb4b8496e52e3899630aa970c4cd25bf132c52752dd98fa133c53352db99e22be46308cfb17a607342b99249222242c296ccf530566084296bc3c708514b560e68adaa5a7132c2628c6ca5a3133455c52cf82de4772966c1cd24d14b2e5a684c7167d4b2696484c7098a3202964cca9099631d2963cbaf180e0de466452c58c8214d431452c39966131466852c1966a2d0e2638b42a57f0a241ad4f0f86c23c3c1ae52b9a572131495ec4cb18ed4aee1678f4aa573320c2638caaa5434a849594bef97da2fbc2638bfc97db13142658beca56f31e495ac4c719414ace1e3842ca5630b7c8a352af86ee0d7a956c62706b54aae75d86468f5b15e43d69240a5530f1c1ec52a1a54248942d783c708523bb4953c52f03ae1532952c4cb14c929d653a84cf19154a86912906d25414a8e31f8628a4d349a487152a1a42e0f1c21483d901ca1134795529f85be0e3c1ad529da53a294c2658a6aa53b133c2668c80a5370de494c850109ea0e6c8be8f36a5330de475690d90f1a13e47588f36a52f4a5c26584cd1495288e5118bef099e289a511c4cb099a288a94bcc79099e298a94ac6411a754a4e9498c83099e29b2949c4cb2523133452a528f99a6132c6465289a5124a3659a928b899e2802944c4cb099a27f2943cb37099e280a7afc5c524823d7c87d52478b5e491a942c2df0c7a18a233dc67b0c914a0e1c9835aa5030b7c1b1527f839a49f61bc8ff2840b18442b38205082d439687291428e331d0c38c527b8b8a18cc331523b83f248ea93cc2cd06b549de0ba91dca4eb08cc1ad527388f61842938c7010f1949be0e68f938a3a18bc7c9526d858e185a7a1c3771e8549ae16283b6a4d344441784f9f9f3e) (ReplayFast.packedGroup 6 0x19bc79e80df27524c5c1b5865f263a0d2c47185150a32379c8fc8945085617fc763904726ea03e47318e711a8e09b496d8db700ae4964222877724d1383659d8c33898e2d225e9cb4f098e2d022c3c0e308664c345e982df262e41fc321914723221e7497c853b2056178c0e0842d0b0e2be45b78d051a1233ec0e693908b0f161c70692ca97a7038c986843320fe2f4c61992caa63b0dac0c18133214530ce6199269098e4c22986c43306d616d48fa50a18cd61dfa6ffc9b1098e268a60ed06d2142130a5e9cbd3183a34241bc8dfe9c23020c04083929c1b4c240e684c715c137fe57c8b6f17a634149798c1c8b0f37fc70685871c214c2656981cd167d411623c90448b13147c2c45305809e086296dd2db16dd4c062b98cfea5eb11ec20b52ef88664546339819106d60e1c8a852b5867641a28d2c4d11d1d422e0e692f49eaf0de41cc4f4d8b7615ec7ab913906ee1e3c8d2835a9e4716ec86e91389a7310cc33982df06d6048483684e70a1a04fc7918cb7810601b2619cc0715c22ebc66292c725e52f56049838907752b9e57e81cd16e5244631a8379122118860e6863524964e1c16786f5096218824d3c6c90a3125161b58119261924462dd829f23a9239e1bc879f23e1166631c8f16886710cc2cc92ef2569206690b93288fa7132c59b4599a71e166416682e505ce0b6416f87d310322d5466e8ae7176e073417586f50f3218c447386490afe422c62248198fa6166417382e5059a269c48880df17aa22bc40c89450046129c1e88ab897ab166448880df134e1f4c16c82e512b64ccc25383d1164924465ea89a70a3e1f4c2cc82df122230cc40c8aa315ae2bb4318864b0f1e1d9c564841b2482162457285b7196d30ce0e69211260124465ea89a70fa6166416f82cd06d6048483684c309a21064457891097ab1f4c2cc82d925821f4c2cc82d9134e0b7c584863116b60dac090906d0986134420c8f4c934f4e3c3e9859905b22d646198aea92232a8c57686311e991f4e2cc82e705ca4e3c98289a701be244498484a507a21f4c98a49119222275401184a307a231824d3d3050b3234e44d382df059a2f547a549a7a60a4e3c4d353058b320b7c9828d3927764c66262938a9a7334e4982c59905ca189409084c32322482a7a6c64b0f1e1e343b38eb120864abc7a652eb89962e52845c3d1004534e62cc82d9263932de17382e50c4e18940118c8187e2158a619c599059a22be0e6908a8b3332dc2cc93a925d516662cc925d0a3e32dc9d493bd260a438c9804599996e16649dc92ea8b334ee465b93051902147c9de8d390c5a4ee465b836b039a438c75e85710afe4c042cc84c7115e309463d83e7258a4c622ccc643194630cc1f681f9092e159c6ab85989a734ee495c4ca98a6634e2640ccb7271e4ee46408ca8a6af14d49ab53bda75232dc07192c0a7730dac09091070c864eca9d8c12106b932de2628cb6a6eb18fc69d51a5843a1d9c9c24f478c5a469265bd3b12752037c9dc8cb7094a250c96689ac996f4ee465b93a927624dd456e8cc3039a18b47a3925d17554dd665b925d27724ea41b580df27624c5c9de93bb1542250c761878f0f1a1d9c75890c326ea2b6a9ded3bb15c54ee665b925d01c64ea45a4836b169e037c4ac93b1262e2c1c761878f0f1a1d9c75890c3168e4dd631f9107023203e49ba53b784e602a47ad53b5865e0e1c3715311865e49ae338926a996f4ec4071836b196e190c06f910702424c449da938b039a4edc252926913594ede31681cd241d4ed61b58cb70c86441c09092b8a6230dac321910702424c7265bd3b1276a4ee49d980df196e2ac455093b7128532de31681cd234215c4988851b0a3e18a431f8cb6a777147c988d0e326214ee69da93b101c64ecc58b8b0701be25649dbc4a525314ed69da93b327164ecc6618bb124a3147c871c1cd24a1422e84590e2a76b038c98e93b386d641b49d7c121275d4ec69c792c927530dac09093a91e1d4d161679344a75f13bc85153ad83aa008a1f3c64103f214cc1f38568a7573af40e38f0aa7530484010906d26bb13b49ae53a7868641a29d2c6dd0e094e8e29992a2a743131c645539f8af64d1a889c1cd0a3e444a3c1c78327094e7605485f3273709d41535399858e11fc30853978c8e3aec886538fa71e4bbc21992b598f242fc95a511ba2361de2933c3790b76499a9c7d2ef271e42fc975538f81c64e3c9779305259a4b0295fc07d0e821372371c2df257e1b8a8bfc29f22fd4c5e1b5801d262d4e3e1b581210c7641b488384ed09de3f3416f82e7272e0d1c9c75397a0da0dac090863b220e0b9c16f84ed09de3f347918083271e0dac090863b242e12740368105027d4e56172920aa72707349bb53918b7a38429c7c0f90c76485c24e538d9f0a4432977c433217e4b4c26280e3217e4bba2e5c5cb054d4bbe26592ef263a4b34563538b89962b1a9c4c3490ca94e1e7478f2f24914d160e69344a20b44149c2c51f0b15441e8838f0ea70707348915381853e3aa49b98398a6ff44942fe50bb9e6a42ec1765111a222150a9bec1212552130a9bdc12109854de63ce83d8a6ef0b3c7da53758936127422d84f09d6b3ad432553738cfa1c229b8c08f09094dbe01588a09903131c640536d8b761eb29b5c5bb23e14da619b8654a1470d84851835ca6cf)) (q (ReplayFast.packedGroup 6 0x10f47ad53fb8a3e1d543b193fb0a814eee2dd93bb07760a543d6540f86de0afc33883baa81b16c48de540b806e4c6c06780228f1318d43c454098aae154c72f4f258c6a3c9479b5037a06e113c24b5407845e08942194fb1805a3ec27dec0b9006a05a47de4f2988820f0c1ee43ab89fa052479443a187560e8432f4fdd8b363f72a02c5ad20e314ac83854038a56168272ace2306063952a00c0a100854cd629890549f13133441f487b899621ea6dfc36b06b936f6338909e9b4f166c21447eb899a132c3f548f39a361f32477c2cf11d712947a548e189ee17da46ec03b007200dc6df8da70aae36f244bc8970c7622e641f84cb1185225e31f883f112e22d626588b8912f225c0159335107e190c1eb88dd059e132c45a8f49243d237668d8868912f20fc265883490cb0d0c088483fa31a23bc8df88e1107e23ac2ba88f30b7a03ac733483f907e2194441c643232120fe01c80352806500410a88971106237417d883e91bb071c6d484d1270e23ca44bc1c70056225c8c688ef237e2384317833b107e0b3c1eb88dd0ae23e22a01c039006a0864a00c2c511060a546d484d1230223ca86dd0db0c914ffe01c803727fb189c3118322a7f74e140e3821d04c54fe62d88671057e183a9e8c06b04d541461b49050a78f0a541db52b5807600e42b35185a0aa08b495650558b5a4152825c36f209534863198d209eab10ec7aa51038b524f1a84dc36d25693d863398f609a470da4691406181360182818c5b327a13abe31e8eae9efb19cc84d4773805e46120f6c55722063df40f6400581fa3d541fe8ef10ee6004c0029030a34f014c8d353f7a79210ca15ec2bd055a024a854c37321514fd695383d2a7e702e402684869f2302f47c853f18b5e15329f7ca19099e2e729f6c28721e93e8e7d1860c8f431e8489c51af80ce46ba9f5c08d011e179a9f4c0f5238d4f9e07a849d267e126a9f2c2c704254f8e32d8616a7c303d419153df862a18a29eec2b30bba18429e9c2b30bb218428aec5af254e4f4c1ba81df057647242a6826b0a5a14ac033905b22ba005c90453db89a214529ecc64301e212729ebc4bd098640bc0b18092a7ab19042b453d38b5e4f24219852b0a9a075c1ea933724114f4629781d90a994f3e98e8022a79b008c08e931aa7970b7c7a753c986d6416a9e3c5d50b414f168ac8610a78705a41ae53c18cb6183a9dfd1df228d047e08f84bea77b0a0414385a0a6e302049b853bb86ee1bf29dcc15f019e03e29c8c3c700451bc637882eaa71f0a4c2f5533f88b60fd2467c635119d4cce16b9146a3a71094742515d9dda008c242808923a5408e811915d0c214c7608f935d097a12fc214811f1dd91e269248789119d046e08d84bea2e318948b89314a5b7185c96d860ea15b18b48568f3aa62f19048ef8628a61b0f1416e4d4387f610246a153098a9a14b429780d900450b7616d82dd0045477e17091dea5b7114c24251df85c6008a8e9c5eb0c213ad63168eb49a2318b4688514f8c861fd6171862889e3355c27881670fe93d3e3218f4e9c83395472083971bcd1a4e0198692a1fb046c261503b8df61e9a815c0d109394016033813e9cc719247cb933e983b0dd429585ad045a168460e8e63024212fc1af829302d2401a733d0fd2361351e0338266983b14ac2d6822d0b42169422c8bd5183a18946a38e63845a14ac2d68e5d8b4a16846eac45922ad363e1c490049a8f2f541ba8121097e0d7c8c890009a7316b477d4c1d86ea3bf41ad811902420e24049801b084d2f561ba8067057a099a567c37721492a660b58518928b037c4b245878af60de437e44b5961a1e92238c63f0ac910ae219836b085619cc32f85b508660dac339865f0322238c28c851508f21204807894523522f52120c1cd23a61b7c120442b8856189417382df01be30742c3842b0866037c25a864501c60b7c1a582e505ce04ac1fb83d11dda10a49bd8e63153217b423d88e31cce04cc09d8f69087237546c78db7022a027421886b50e5e11c254cd14f0af62b3a25ac0e30856161c16f80df05ce189454c84b5183b0f641e28839893a404c24b44b58866191416f80df06960b9c17288e307a204cc98a8eed085230746ea8839096a398a54cc0e30b0e10ac1b585b50cbe34e457c857b0c9a1e3c3a891de88572a648158433153219bc9d485870c8a038c1b580df263a0d2c4718de70a320f64215900f1d8e1b2468d83c51cc639047378d471b1e3974052903aa5972ad42638ab6a4b330ac2638c38a3bf450c706502b88660dac81551a1869639ba89ecb23098e2c827a6c51f227d2a662c38a9923424ea48a78acf9e9a44f40e68acf098e2b728d0c587153215ec9d4914fa29e18b490781cd15be131c568514f993a131c66351498c5a18c45ec4f4d8c9a3aee3c78b0d8ea2450a54cc58701c62a649d48e0d0a3e4c5c32191911a762c3458ec5710af62d9a586c53f1d76452254cc58701c63d345868b6d163a2a64318857b0c8e0a7c3cc870d23be0e627a6c58701c60dac9d48bd31e9a2be2703c1cd23412be65a5880d898e2cf23bbc02b1019161e07184330b0e19bc3bb82cd0c4a0b9416f80df0c9e078c1a58e0723464c249058e6326f6453c57c81cd16dd453e20d8b4d115e2b823bbc4330b0e0dac3bb902b8c86441c3ce8133229d1dde07185870866) (q (ReplayFast.packedGroup 6 0x483a533d09315a6299c5688575159a0fb42bd8acb0a524d5c40883d3205618a2533d09315a6299c56685712041299e40883ed14ce176c2ee8497093a059c049922188fe012c20b4a6787da159c0fb849727322044910809309d613bc533522189d213b4533ca67158d46c68d8903b0615424e7e98ac921262b3c5478349066e0d144a08a9f155e0b3c56a911386f242ea849c6570cd22b448498ab50aee444a849c66915a21cf4566856f20430f5c56546558c761952567cacf15a60d048108acb212619a4568856f22271cf45665093959e424c56950218682078488982fd0cba196c810854ca227189431386510cb21532567cf51159e2b2c2bf9113156944a61e29200a24b0b647855113a226189c311881101ba34ea889c81107a20b749514acf83c24d445688581159d3d467a88acca1c7078429482fd0cba15327adc53307e215a27a8c5710af22b2c567c3d7156929ae2668ac894cf131456443cf897e130c1e7935e944f115c21347ef8b7a42c4a0a875106ee1dec89447338bee151e892853e8487289c12190ab14d5090e5678a650486151c5138f5114d21ccc2d58a670fde2922531c6fd244e1eb23f7c5751f2e1e3c3ca87670cfa44b421785c88e672b3c5328a270486151c7a88a690aea16f43f887ef14c61ccc19786fd245a487c509838106fe3d6a399ca631ea229a432287329ea316c42d785a913d6298c533851d0ae2438c7a8878f24412b3e12185470cba289c6b68a6b159e16c416285af0b5227ac5318a670a3e438c834926b0436084c0ad80b503f20674509804d1dde28e4500942122252b3e51382430a8e2b3a7a8c751284e4432567ca691ada29ac3168acf067628047a88a630af6381c4f585ad21ca299a7a8cacf068629a46b68a6b0cba19642d58a6714920f5c2dd8a39090616042338e9d2776431c9f5819c959f29a46b68a6b0e66298c52483d71472120c2c084671cd11cce535862d0cba19642bd8f970f1a3ac439989eb056e16b41db8acf14cd1cce535862d1c0e50922a3ca27038e151c531873314ca35b4535862d1ea243a45344f518e6629946b68a6b0c5a197432c883f0b620b142d489eb14ce147c75e857f1472438c7a883b6a1c70cbc19d8a1321c628027a8c2c520d2056c7a8861127ba176c04980b5082e158410c47338cba19643998a690b6227ac91692391dc629aa916c63306760d145008a6b0ae2381a399c51d0c6616f474f94150ade1d441bb8ebd0ef629ac2fc8345278d151e32e86590b6616ac0eb81e10b5e151c5338a0114d24eac5328733059e284c197838721724ba41db47338a4a18cc0f08a01245a1bcc37687631d621ccc89691d70962106426884bd14ad4eae53481e1140235b453593ab14260b3c91686f50f32507c7cb53ab865e07e432093d50aca11742f38287071a0eda7a8c15b08ee02f4049819d051e3d4291cc57121621d543ca9220a44f0ddc9e3505383f21904819c5310ac93e4691385d70b3d1cee21e8155276d199e1bb81e5063d18763ae87a8849b0934323432986da0ca2121ca272156289ca0b878d1d621e3c3778a6b0c5a3e441218a6306ca187433283770cce29a433882c528320edc0f0832f140248e45094667944e505c3c68eb10c5a1874332837723620d943ca867d0f1e1d9c37786670a9a05543f887ef03be07844f58a01245a17dc3d682cf087a0a6415090328ccf146c313852b06b64d6c533461da82e1e3c37785b7210629a430e85bd038e07845328a0105d60b34167934b142518762dd905314cd090e5138f9114d618b4a0b878d1d621e5433e878f0ece503c534942313d6381c500833b048646c433291db09a20ddc14a83b5107e382c7778d5b043a07540658157270a008c0948a670973109425e424394d618b47c8940f14d227ac7038a0127560ceca0b878d0dee3ac43ca867d0f1e1cec36e87510fe216dc2dd85c10b8616f45338a650a6240d42d0821d1dde08c40e385410c3a148c25c866728520e1c50983070612054c3c082a10bfa027412154298676395a25cc419107e0ddc3308d5b0226032c25c8023084a295a9d5c61f059a4eaaa11ca27281e29a47c88a6b282e1e3475887950cfa1e3c3a8836f056e508ca148d2314cd3d6e3c68eb10f2a19f42fb91b11eb6476aa14c5bb27f5508e11a862d144e1fc43f781c70a82443428d8a67045a415485c85b7142617dc8d8866523b650760aa837f1eb5503e16286711f2229ac31694170f1a3ac43c787670c2e183c2db866506ee503c4f58e0714020ceca11540f858a19c41b7940f076e02f41a1819d02ae0d7c10e822d270a299a7c8ca6b0c5a505c3c68eb10f1e1d9c41f941d14c615c42bd8a6514d219c416286170c1e16dc2ea85dd0cca299c1bb9385043a3e42a0eca6b0c5a505c3c68eb10f1e1bbca0f8a690ce20b14a0c860f038e07842db8a010cca0bac1bb941ca83f1604a0f5427839a50967778a00a8470db41db54218ae615fc5328d6d14d55066162867126a2185c307854d08a614ac2f591590522084c10a8343082a013aa0bd41914ca42ac5358f97243e15e4a0b541f87ae28e2a0ec365059e0edc1978a12a83715d47cb54199ada29ac7cb91bd14d216042bd941794720f5c5314f9186ca0d7c1dd81571f21505687c8f851d3d504e6b683451e825046753821286530ca480f4f5b8152) (ReplayFast.packedGroup 6 0x18c43168bb1065618b43178cbd065a331c2ed85dd0c622ec446b862b063f0b5c0fc831f06463d6c07a901b275a4f92196c6310c5a2ec416b862f197a0cb483dc531228d0cb62f686310c5a2ec416b862f197a235c863832d20f630fc195862d0c5e32f43188bb111ae18ac1f681f9063e400424b507b8c5a26cc253862f197a18c45d885b70c9a1e5433e85f906560a541fb81f926090cb616b80f1065a3d3c83d856120021262879c37303ba407a6c3ca57099e31aa6b9c01f01c9115e22b90f2847708ec6c38d73046e3612a74c6590cba0edaa73c9bd0996268aa72c4c5131141ce339837120e5538e0658128a9c314dc8a354df80a209bc11c82a6a82f16c424347338ade14743994ee18b523a14a0b859e9b5f02fc7704da19b5e368211fc23f1fab3f5417554dd8b6e40aaa6dcd5d244d536605282a6a24f16b4a3382630b6e449aa6bc22d220553566ae8432a9a7197c2d48432a9a315fc2a250f78b5a08b42d243a5862a0e941c950678b66077c8e4501d887a05543874f19852643da71cc37120cd380e01a92089c030dc41dd423b9c0238e411d8e029c0308f411c8e009a9b029c80e4d419a823c646a68c64a983178c2f484590b49138627f84e0a9730ff4a5c4f6f8876051407f83f91ede003c34b4f6f81fe0fe47b750c588b253027b7c1450ee534667b787111a32005486250ff829243fa820c4570976109a605d04118160f8a7b2cf6501d9533e18181e6a2cf459c1194ed982923b62a66c43f04fe3e02a60c2872981532e04f810300811dce3b983dca993181c2454f659eca3d9aa63c6ab0e360f82a62c0a31f613f1e05d8fc69db310f476c46a78026005407686a703d1530e076801103d1530601a80b7012552fe02a82791f0152f63ce8022a977009ca5cc0a3008552de05485f508e552d614684590b3617aa7fdc55708923dfc36683df002a3462358c5d11ff607a212dc25b0d9103be07786b1022952ce2648c6ca90716c415d9482a96312447a94de78bca086a6d0cde71a4a04046d054a986d252a2842d1df210952be07b9140a95b10ec28283f908e51dae04b876a9f5b028c20384731f5a0102a55c6392067175481946978d2e1dcc00983dca9533bf40b0835aa94f06142894ded9b4637b46ee456d8a6215b2a52c0b9009d0cce3348332a94705bc47354a19896132c618549f930a132c4c4549d970628362678a0ca937075c6ae504b8b66412a0d5c0a9035550e6a1c8e8ea9330aec30754978b5217aa2b1c6250c4e158aa0cc5af283152562d791bc9ac718946b15493825a05eaa1ec71b287952460fc85690c4e0c7a7c1c36506bd19e67c18678a437196c32e921aa91f16c484a5163a28643943ab861b22c5523601181272635522e295801f045a0b9c82a8ff71dfa11640938426a91308b41b48d23290f09a4a42c0b100d5520e1b981dd04c5520614985a0a8ff02d4027547d89c61442a3dc57113992c7658e8b5d0aea2d82a3cc12b0e253e1e3188f87249151de3888734a8eb048491e47198e320f827dbcfb71e5151ce2268486a8e3064428a4a6d845a42e2121c24314d951be13881e89db73b6c7944713813a3ca421887129f3b10c47ce53a7832e4e9aa36c575138951ae9f6860ca8d311fc30b538da71a4292a33c5ad0a62168272bce271b720c0c72b50df8a4a16e42ba90dea8cb0cec9355049868a4122a31c06704d551862678998a8bf073489d545d84523bf2a2dc1df0b661532a2cc0b503394fb622f93eca6ff4dfc2a254578b5e1832a2ac213042a01341a553c382c64f0aa29c4ff02f9514601680a104de01f2a27c65d027d5136010801906d64ceaa25c62d21c951262dd858a81a716b4116835f06b6189c0698ee70b49511e22f918aa20714c48815445899e018280fc32b203d463e2b7918ea887175481a4e519ca2155470d49dda82a2772a20c63f26ae3d6c0114e478892391aa1fc097008550f60a380a70d3950ee19781f9042550e68be912aa86f144405e85149feb179c7fa85e8a1b7436c2fe5435804e01028c5c2930bcd1ba636186e89b5f462c08180fd1b6d34fe00b80cb2635345668a810301fa36ba68acd3f1a2950ce2288365280534fe07f8d3ea86319cc8a5542f803a039202ec02500b927a626389e8a85b031407654278a5616aca13542b8eca0392a14c0c5022d509e9de8fbea84b0d941dc542386e204fa8d5c4572355508622b9156807f009401f541f847209bc152541787920f62a07c2731ed5500e80780bf090d001e2aa8006a02b032480a53c7804a01029dbc081011e121a9d5c44d25ad4da601183d503c515262a481e2835706ac11b86d4a473007c1ec4a119422131c50752378c7a4da2916c66b0a3145962a991650da61d2c2c14c0b801e00543c049399272302c4c18171146524e649c8a6d02de26fa49cc17702ea24e27ffc3f91ffd489e2618f8b097d1c6638c85d0a12716bc841502b8b56500a185c02f00620c2a810d16104213d461a1926a89ab170426a86629c17139491b84bc8e2b0d946c78e0b0e2a0eda568c0f102212b3e1c3831e94cf0a442f24811a1262b4c408863f1ea120468498ad314ce2ad42bf858115962b442d792a710222b3a4a0cf5b23be3d3a408c811094e25041ea9200959f299c5678a8f21262b4c55a858115a215fc5658579159a2b543169351038e))))) (q (q (q (ReplayFast.packedGroup 6 0xe6aa83c2bb2a0d55162648b449c1b18ec706550786ea196c32e81df2a0d550e9ec954320dd54fe266953eaa771324a9d5543878a4cfa894d12927b155068ef80230a72451aa9fc4c50996291aa9ec4cb149954ee2638a48aa733b142cf553589a254d2a9bc459084d541e847903d2a0d54d60b59438aa6713aca574f9987363e647cb5531898e2952a97d3510a520f54a96c7651e7154ae01d841710f13dc68ef8f708887014c25b8443257d42160e980229ee3190c7b89084aa5350dc0cd8514aa4f05ac9ed4a698996133c53455258c622e8a13cc27b04f238528c8c8972321545e0358260aa073a9c0fd82912055533e2718e0b2a29481e9038a72849b16041265469828651a2a5dc0bd2a2d18762b7861c86430b8c19054ad84f6533a7b7c0a71edd514605394aca83f026ca0f40d386d2034a824c36f20913d9e02a9450814302847b34f918b523e4298ec01d263946be1b891ae885714f4215441d88821072204c4092975511605f9444a49b19cc92654718ce651c22b4c63f0ad13c160838f048a9306e42a453c7812e4f1aa1fc025287d3d6e31f8f5a9fbb11647ee506182664182a21c5a92885538601a8f38a79b0dac9e644f188be13c29cec43f273907b613e81ec808b040c02252338b6648ca962c2e12589524e1b2931a9bcf379c10c4ff188223fc28dbc0df236d51a604c9492a85b052ca16410f821e529202ec23900b94e5601b81b50192008c1458165209e0d4ca708f58a64b0584866428d851a166c82745d382aa19842e9524588ee16bc2ed83eb24894b9606d8ca89ee70f147b950dd8ae2315a859c5b724f138360848fe2986716c47604b718df60c1a164c671059216bca344b6fa7f2540c15f4b6d86921cf25aac375291d05d60ba9438909321249928b54909321245b78b6d1e2d194e335865296db212431d8b6e96bf1d445a4c51b0a7d2cee3398371216641ca424c84916e12cae86e8648909330cc5b68849165615ec1eb8b5e940f117c2f34849a5ca281c26881c906ee3834424836b26f604849ca835c940f2cec26784c7140e41b45a455238b7a1bf2a90c5bd0c6653faa8fc3491e0154769d584bcaa2f114c78c4c33aa2e4a8459d9517097a30caa8dc5b11df5546695484bcaa2f2cec2718c32a42b16cc1b782b724295456a1b84870a21544ea4c8ea706b554460e68fb4aa1f543c67f85c51a09543e2dd85bd19f553266818d0b0b723422a22c45329913f2e365868f288a3f2aa86c63f0939542e19280f8aa1305240a387a0a7af4f5c2118093023713bc08d550786d209aaa82c5b103be4d446ae8fc32465540e229836f24d641a405e8f188c3b14748eb861d075954062d2859f051a17a245dc673117553fe88d85f6a9fb16f4399546ba8d6185a94ac4e320fa40a40658da9078e4eac3ba85131ed21c9416f929521394d0628893410a2953ee29492a2a9f312740648838a9ef18ec9c454f583ca0a5410954f383ca3c4aa78c231038953be55c94ed89962ad2a75cdd91b4a03f46975499851e07eaa48c16107254b4696889e4a313132455b430fa3121d3a084c3d9003e0f241e28497093a059c08480f9061e451a799cf33060d51de0c99384a88f073417751178a36186488b85a0a6c3129479d4f8f883212f26abc4a11e7534ee7c793611a760dc4065812106aa355c9ba8faaa7cb15f42bd8c68a70b0b0c1df4f8fa6c234ec0b4938502423e3a9c2c03b006e0dc48e387c91f5534ee7468643232234ea7d5c45f1f5534ee9b081211aae117c1b58d3b1f573eac6aa938e9a773a349b08643023a0b7c69d4005887600129c1c14502f54d861b5813e8c031814300865ea61b0b8c17083d2a60319a4a4c52ab80764c32931c08324c512d625a9360a42716ec9c251fd888e13f41ee94770955435622190d4a33b52e421d919c9e9f07c47a751ef86d208b4a458c1d242546d67e1938f06b5448e2d691fca0c3032c0ab81289aab19bc84f4d419a823554830857f0af233a2830cd5520c233d2871c4e70235418629e8d5526013ff6a68857f25553d262bd86fc9e5f16b41168cc386d209a2177c7510dde0bbc2a04321870e48f4067832f064132069248f2f23e10afe33885b1057e185a46bc5d91ff90cb60b79060863f0c7c31786310c5a18ac46b8bb1197a0cb44d980f103f20cd424e8f4f07e2477a196d3e50c5a18bc65e863117620cb43c1c3ed23dd0cb6316832d196a186461f857f236915a62998c80865b18b43188bb10c5e49e465e431f8c5e18c4316862b0b6e235c5d88cbd063e0cb42ea8cc30ad214a40fc8f5b277d15a63168b4f196a18b43178cbd0c622ec446b862b03f23d6c3c1857f187e0fb49ab856927d2008a3c1c62d0c364e0c57182bb0b621e0c10e9123038e0da4131432d8c5a331c18f8b4f0c5e32f43188bb10c3607e419690e3066a26cc9f28f490c994f96316862f197a18c45d881f911ae18ac2538c3f07da127407a9440a1c718b4663862f197a18c45d881f90c56438c2b494910a62511c89950e38c5a18bc65e8631176207e43158f5b065a235c8ef862d0c5e32f41f68c3f0c622ec47a789b32037129c737432d8c5a18bc65e862b0af6160465a8c3f07da45ba18fc62d0c5e32f43188bb105ae0cb418f8cc70af632d419590e2863f18b43178cbd0c622ec446b862b0bba176c195831e865b) (ReplayFast.packedGroup 6 0x3943d883711da12156338908e90a3068477d9190909b23f407588f6904b4664412484792164ddc4284843834200e401a833b0431209699b81a10ce600e401a8519032208640d08017221d1ffe33983711ee91f8626894708fbb2144426885523d6211a3ebc1a1006e00d40cb81108f9b4e9475247c98cde44623dcc5b926cd1dde16c90a28d7f0dac6a745fb88760f722b6c5750fb9151e2578426861b16cc76041a1861a068401c803b0ace022c044863f1fe9150e0f08d5c834306841868909007600d4015889b082e1184486802b11360f5c47b8543231a242a2a1c039006a18b4874857b038e45e486d430d834200ac1868835237e226a186c83f034246fc45a41a18a863cf42a1856d0a9e17ec3e4808b0112021c2f481a10f9a241447e903910d20e4c1bc879f0a8e23720d0c543061a0cdc0d0430d861a150c044854f011617a40d0877706821afa3bbc5fb010e01fc01d80391bba3f4c0d146bf8112021c1c9854f011617a43e4803b0ade246c426886d0c660b3c1bc8f330aa61ffa186c5430112153c04585e9007600e401b803520721afc2a38843061a040c68e85551a251afe04480870726153c04585e90bf61f243ea87d90f7215bc2de83791d05151e07f80fd0fc1150e2b687770bf600ac3e4808900fe00dc01a88a50fae24042a3854302ee20fc41a82cb0d7e34522a3c035007600ac452841708c214742a780390a8e08540ee8825122e20d48c84825a9fa247a2a3c2950576245c44885470bf9150e480851d006a00ac452808900fe00e42a1821511120b2a2a1c901104a00ac45287c9038e150c3ab870d1a1a245c444c835117115b61eb856c908700ec01c80371b5637042aa8dcc8adb1ddc01587c90112021c8fc9039114e216c1c983790ada3cf4450456d914e153c0458089007600e42f6856d0bd23a0c71587ff8aaa39ea3bbc5fb034200ac3178d1b10861ffc2ba86490f321c3444e933d1132222410481df117e1dda444c575007200d46ae8215111247da45fc7c9006e00d414f8d151a1903ae48280eb23d522763178d1b10861ffc2ba86490f2a19f401d8035082e11841eb85c91209222614a87dc9087346c2fd8843267a0f5c3e648438bf61f24043807f0076222441a883f034612940bb88432325222601591a91132222482d85fb0342005c17c915d01c922262fd802b010e01fc01d8039107e45dc0d184a51bb6210e6f885551bf120d601d803525e91ffe01588a107ae23f23f0c039006a465469945fb83420cd42fd47dd8c5e1f822fdc1a10bf61f742fd802b10b61f2401c80350ffe08540e392490dda3ac445380eb1d1d1ffe2fd802b10b61f2414a87ff0e0a3d5c45347ff8bf600ac8dd885a8fc316e459547dd867e20ba2fdc7dd0fc217ec1eb81a106920cfc0e387c90116022401d80390ffe4ad42db8ff50c5620d44288c81123d20d63e488351902246c8748904906b213487488428fff1fac31887fb110643a42ba8f8710851fee48490e911ed1fae428891712024ddc48547dd83420cfc2fd801907ae078c1048dfb232117ee1eb87eb01be1f840d0833f069217ec3ee87ff099e230a3eec6310c921e3c3778f2d0fba133c41a45fb807600e401a8215082e0a5423085fb0ff6133c45f45fb807600e44448f2d0de619f42fd85b70ace2244480857511ed22462bd856f12152226428857b1085220e68d88fc8fd7037c01d8035082e11ec3f5883e90bf0dd42d991f48fc3037c3f047d183c2085a0d0c8890342220c32a87d7237e0f5c47987d08343217c043807f006e00d408880df0341217e01a8037110604440c5803b006e00d424c8e89082d1f863f084cf10bd22360a4817a911300dc01a88891b41222e72a8db69113021c03f80fb033600dc099813d007622248518625093922269ff92b09107220c015885b0caa47e43e48089010e00ec01c8393114e0de48df8da91136134472881c88adb00ec01c85b70b7a16ec44d856d113921ee7028dfd0aae382243cc5b90bed1f26448887b10f200ec01b8da9238e13443e48fd311191f263e491eb111121e6445887b10f211eca95487b90f620faa95c0352a5540160c69004aaf708c41b05579845a41e41af862705be05a43c59054aaef0d64314557594d215ec94b5477868651daab9d4c91d0555c646491ca9c9b16bc334908c8ee717bc2fa8e4c8d2f19cc28a400f8d2e003c3b94d6b80a2015c6b554c7a98e03b277bc4ff1ded0f8622483e0aadf0da41ad556d898e32226fdc5b104c937ce21f85f308e537766fd8df30aae3772ab5c51902ba144286fc62f21bd55a687b845920a9559e2659565899e090aab1c1950181184e2408612aac316b429c822b0b413d960808f64aabf17bc4e2947b13b1479e1b4822d0f4543fe8f39217097929a65348a51099a31fa6d3c4591b4d3b9677284708f37014c3cd4ef78872029c87f8ef6aabb025c7234eb39d5a3acc8f8555ba54212f26d6c02f006236b2aacc0352395048e09184ef097d555e61384cf147550266a08e6e9d3339d4a048e269c933a642f88e48aaab340c685856f19f1554e98a90a2a7bf477c9ef555189ca1302aa7d09d0c7e126aaa6c05504de3e02245c0bf09155326a8794c89b0701540288d829eef10747bb8f28aa9740c41e95549845a40aa3cfc79f21f1551e2b9919e94c3131c5304f339e66)) (q (ReplayFast.packedGroup 6 0x44be3ee915b225e1e3c37780e31e5a2cc23eed49d17121f745c78b93219a41b426880e31606399c97b8a9d0b6e16f42dd8b8b266a2e328d4c5d52105468e1b694648073065c01c519b89c6126a8ccc66f0a2943368668b84a32b10942cf498b81be262a340c6810dd914062809438a327553c24c51918c621b94598518d948a133c6185179856e40848cb5177856e45ce33981911c014476339911c9677064459d94708fc31f840e4515b98aa4f94633512f8c923e5c3188b92a2530a7c7ab45df8bbe178404950358bbe456c22a9034a21f35cc9af510b8106121287ac4cf185d43c61a18b6ea19b131c5c150859866421251bc4cd16491ec63d88a36930b24a42678984a10b0daca6950659fb6290282fd23901c9411e62992031881411691280e4a07f05bc6864a37946e131c51a5037a06e133c2668c24a07315ec53450379472132c51a500385560ae4049500181060a4402782149feb15ec7edc4cf18593b7e0418ede9f9330bc2678a429f7f28842678bda9f770214047819a9f73046415e4f77896e3dda7cac1a10b4d3e266178f7d898e30f27bccee929f11f1e3e38c269eeb2e1c2658b8297bf2f6c2658bde9ee32c94a2f8ab89e7330b42658c4685070a0c6214f19985e132c6244eff964a132c5904eb9842e084c744c0b7009d3a0e7c98b2891fb0b0c47e4e7b8332146272ac199012501be058806e800f001ca964e3b800e38ea728c00721e138ae00395709c0b001c8944df1800e55026eec0071e71376e00390849b83001ca974db7800e552a6dac007292536ce00393de9b57001c7b84da9800e554a6c7c00725c9353e00393d69a67001ca5d4d17800e4c9259dc00716753456003946a96df001c5b74d13800e3ee2654c0072619115e00384569847001c6544941800e4dd248fc0071281235e00388d69237001c7bc4917800e52f2486c0071e31242e00393169213001ca464905800e4192480c007239523f60038fba91ef001ca1348f3800e4da246ec0072881230e003933a857b001c15e48bf800e40da38ac0070e2922ee00392009173001c9f648b5800e4fd2453c007279d229600393cc9143001c984489d800e4e4244dc007277d22660038d8e912f001c90442dd800e0b72449c0072089224600391de9113001c9d64883800e4c52438c007263521b600392f890d3001c7e44865800e482a1e9c00707a5216e00390f490a3001c866484d800e3bfa423c0071ef90abe00382ae9087001c81f483f800e417a41ac007208d20be0039000904b001c801481f800e3efa15ac0070569076e00381da8127001c04947fb800e3ae2011c00700451fbe3f78bda88570dac6968d5508551fbe2638bdc8fd7068482a47dd971e15ec5c847d98b624c023eac41b225d1f1e2638c348f7f131c61d47b1899e132461147af86d255e23bec4bf02d2130c2d491bd045e0d4c2ce914707251b4611692ad21ed122e2ce836088c7001c1b5812126f6109498d43b38ef64d9a19ec0070972008a180c1a10c510a0e2658c2884f70b9c16c80e484bb0f3c0d0c0071fb503ae00393ad0a6e18a2045cd0d26e64d9a044c06723cd00ee10e94dc80730d0c1da40378b5a197a01ac1570266066a015c66f247d006e88591e4802f02fc14140078342001c1a28016803315bc3f7401783423b8c003c0070342006419d8017232251c426880eb056e0b141eb86d10b6a0cbc14a808b011200ec01b801b237e138c8e385e90fba371410e802b109a346c120881e805703ac0d082b7058a468c3f588708033001c1eb80eb03420adc01c8035003200ac19e40878ce63c9a015c0e3002d001e0d08017000e0644339837101d6022ca018518800f47e40d0825d107e001c19d832f00564cf4417885b00ff12948a64007907e47e407581a1058a097414a80070faa1efc8cd8581094217f43be879122721f62003c02b01d6022c0d082c5091620fc4508007074e01fc8b94007907e47e42528017007200dc18e885b0c62001c6d88e1b0602038c7a5882e800f47e401b8039063a216c31880eb03420b14450808b091620fc14a803b006a021c6d98da51a2e36d413d80a308c6391c0038b2a810f20fc01b8039063a216c07581a1058a2284045848b0606388403fc4691125005e12e80170f5e3e2412e80170f5e36a427187c6802f068400b833b006e00d46d0825d002e068419d87fb06da03ac162808700fe00ec01b80350766067424e86250c7e22ec3d88eb705fa35040e78899038e228445387ef11351fee0d0801706760974043807f007600dc01a8da91b4206742858416802f005c12e80e48faf15eca2f47d184fa557212ec25d0fa20f5c8fc47d181d6068415b8343007200d410b801901c2078a12ec0e104ba03ac0d08039006a006415b8343067b078c10b425d81d609740d0803b007200dc01a82c5068621943eb83a7112e0c741eb916f00564dbc42d889b0aea395a12ec1a1007200d419e87d081d703ac0d08039006a0d0c10c40eb807200d410c884303420cbc0758871232200d44128039042a071c1eb89010032210c0f181a10116022441a8efb122e16b442385e7256903ae4128843232206841978835034219cc01a8039042a071c00b801907ae078c428825d01ca068401d8039032251c47ca8d3b0ace2f3c3fd8f9301d6220a412c843104a068400b91911b52) (q (ReplayFast.packedGroup 6 0x4ab461a539184ba4a5a134c64304d24ac29c2c2bb1a45310e9bb84f105be310a91dc25d26ee48ea884c4cd14052b4612e937709e2332c88484a5094227045688c4ca213097427882df19da332c9bb8c4313824ddc2788c0d1e761e643868f35098a0ddc65686bf099a29ba621cad12709097612e8c4303ea190c958929304d30dac842865901b60f440d088971bba10cc88481c104d109762b884f127360972532d39114c909769588c7b098e133c6518a6501b6048412e539ba73615c427893ad099a4efc9b084c50f321c3479a83770996293435f8c6ea77f132c4ce53ada6ee13c42b884cb17e54e962658c92a7374ddc5688c42a723133c63d5057899a54f2621c4f10ae215fc9bb8be3188631749c8898d094a05dc2668f3b147a1e6416f836b0e1a131461b905727614e462789542a70b190c83793d9079a4cfa134c13704d14dde0fa931186ca0e1c9884c5598aa15e467653759d921c929b9c06d28454dbe33894e90c1d4da632e93e2a6a72d042658b5aa63708a413152e58cba4f02910c38f0722024a29ac5350a6622ea843c53307b12a663378a990735358e337943689e34b940fa81f907da1e0c98d8d630bba421c91084eb09de13c2910c1f52442024a843c1f907da421c46e4dfb857637ea99bc83f11c54c6e2ed83eb0acd3e3e2688f8ea1ff1f4c5a841f58c8a07d499b8d41263615c42bd86451e060f4487f933d899e29ea87fc5710af6191478180db21fe4c8e2638cb8a63707d499b8edf8ae215ec66a864509963c0a568c335009a4f6406f906f01ae2b441f483e500463b7c42d81f10431478e1e880229cf71fec73d80929d6b0b7c1c391e3247928ee9918b5683eb191451d93371d6a4c6a0cac335009a2b440ca8185267607d49e5533b8ff6024c1f48f2a9d6b3ad432293371a8228ec6fb83d101b643fc2638cb0a1ff224427191471be243fa51dd3370c8a4c2451d5337a66e4b960fc8f5b07b128ee51d85751d6a19146a08a6f26764b94656533b89c640a4992811f07d20f946f884289477160499b920114754cde1f6864307ce46449ab93e900454c962719132a6374c24539531781ba008a98ac6730662065c97c530d899232c2984c4cf1bed4c0652c84c714954be61c39424a5eb0f4445d52e5898e37da971c4c719193ad694b8eb5199e46242ba920919953ad675a92b589963222956c3770d7d48fe2658df6a477132c5f84eb5a52e3ad41c386bf0aea47dc91d52099b1e464275ad2970aea482460680df138233b425285751d6a0ddc35f923b898a32b275acf3b0f321c3475a920b8be20e62904d29724030b7c6c79146a3ef0e1c197923aa32307e49a9518998821604667488991120ca28c2c3ed27b144a61b49184a23b52747df866f1d1e2aee26893408fbb1f7455d84db0af63ce43398c2d098e4d042718c3a9ee30b6406e8940987314c495149e5843a51223eecc3915761f7489489e51582422c59649e5a2521f7461c8abb09b63dc44f284cf225e422c5904f719ee2422c88e8efe9ee34474a768f70956f41b455b49e593f64bdc4f247158ce60b641b28f0b06763c44092871522b706649c25129a252038c83251298fba2aec31684db05b22cec785511d832219cc31687e10a320ddc2309173052a436a61ccc390fba2aec26d911d289630ac2678a3ea23b16b477d903698731f7455d862d09b630e488e8f3898731f7455d84db208630e4a258c45a5c6311261cc4db0fba30e455d511d9df616b484bd0e518bd410e15b91731e4b0ddc3f04c398c5a0adc6918b3b838e43a255dd55709b61f7455d8d411e4a30e40c88673167614641a1863f01b63dcc41c4ff586862cea792cb890f1e1bbc0718f2d164d381e1a1911c987331049b0898a821318fc0844abb97121f743168abb1abe2c9a423c343108d2aee07195568fbb136c62a8b9322b618c43ee8b3128be2b1489d81c7056e348c8728c628fbb038c8c644db8fba136c61c8f251576555c7fa9096957718c47cb878d0f323ac437b870d1576410c451889f17ce2cb4520837923e23a3c70388cf22560e64225815302e64e6a821cf970f1e1bbc8948f2d16252aee6288abb17c13c968ad8b31059e464261cc4db1f7e3c9416c84db0fba555c61c8d41212e15ec070899102de50e426884c9187648944a04c398fba136c7928f970f321c3461c8a41225605bc070899098733e5c3cc870d06f2072426886fd0b6e16f42dd8f991eae0a7c61c9225208644be4f284cf1569410e82187eb02de03844c74c39987246244f24c39a086132461b93351871410e51e9335147d2aee1bc8f970dfa1e642db85bd0b761c346268c4f1eae4cd414f8aba9e4b463426dc4db1a82037c31f80db0fdf53e41f8886c89b7038c792912f0fba410c3f78f970f1a3ac4318837923e23a3c22591291146227c61d8b2d09b6381c33d8f9904ea5362894cf970f1a3ac48f885b706f21e643868631069a42948fc91f722522a32821c12106d618c47cb878f0ece48045f38b1325ee2ab4904837726f60d7c20c821d045a410c5f252099f2e1e3475886fd21f242942db8be3266a2f92900c78d1d6210de21b8e8ea3f347047cb51f796524cd442451df85b241e408e87ea9e4b44bc3ee8be106f2038c59382cf23be30d483684d11e8e3c94a1c80ff1315477e2638c26a39716dc8dfc1c71901) (ReplayFast.packedGroup 6 0x3c6a502cabd17164944626419582da15fc2bc8195140a2d742d783d5254e225c2bc825c832b06548a485810af205b464784c7217e32e28a4c5810af20654866c16d264a29ea0cac19522ba06542bc857f02da3214263937d195942de9538896a10f131c2658ca2926716c415d950703be4e6c135419582da421c2d790b707aa15e425392a71176065449950b782da45342bc80f3142e133c5cd508782da15fc2bc923a82e728f42ba8a4082db05b484381729f1f03cc3228f8f0fba0aec2d8837504d6037ca955087a9a63e3e81893e29e17176c04945cb89a254620b6c16d0b96292e94a87b090330f54011417382da03cc322817322e21f723e3c8a91f1e41da0b9d17102e5172e0b6903682e705b4079817301c64df48669259227a4b2c92887c682e7421c0b982d9254505ce0b6955701e605b40b9949d225e1ec4aad84d11f7e463474787a50dde492c9e5417382e619bca1885cb10324fa43048f268b97172c0b9481982da05cc9d387b10e2b443c07245cb81c20b641b2909b1e16172c8308f108b970b1484d833b0e2a4fb40c388930bb618420b9c16d086640da0b6c57f0b02292c8c48819261a129c833823501e645246778bc311fe23ec4e2836901be038499c8cf7240e4a545b08c1106f23cb48ee8cb10dda1bbc0b681731d621c148f890b70b960e62986c81920ce292c2c0857f01e62f0caa584cf191120668c48a4b0b0215fc40c84a722e24c3240cd171103155966398a51098e297a639c4cf099231ca95dcbf7099e28ba40cc81901e6160452591490afe2f0c60892bb2a9729cc071914d16c14aee95d89c502de436467b52bb81c24aec5b0530d938a037c9039295261920668c48a4b0b0215fc40c84a706ca45c499cc84713892066aa580e301e6160452591892a964ce4a1885b50a52453459e8819098e2d2a40cd06d27524dec272862510314ce65878b9f17b2131c5d693392751552e5259189286216d4aa5858101e6286c8a6955c94372e7c2678a1aaabb2cf4aa9c4cf141146268c49067149616042198a68aa9f129c25089baaa973adc1ea82dcaa83132c5cf5189949616042bf92b5231154f633792e0aa5f13ac9a0552d905e145272dd1610429351664684cf14ed350e6a18d450806396aa95c34b22c2086a887c127221d27fe4fe84c713fd2e5626784c91729292e52591718a520f548b892a2972f13345cb54eda4224a22a6ec4a7094255944cc4b97899e2e5aa6cd4771131287e5d184cf143d292e52594d381be03cca5ec63f29770f64a4bc3f129f1524e5cc84c7174d292ea49857f0cde03cca4b8a4b2682138c2638a58a92f15fc07984cf2682138ca5954938afe4a5a880c4a12201443e25f910f09855196a328930a91b1344aad546b9766132c5cc5465899e266aa20ca15099e2e62a1bc62d0cc9509e1bc8f5722fa4292a12c3792149500e37686f71e254ffe28c86c9027d4e9e1b293a6a7d319c421993e928e23c9c1c4838b10691406337860e89eb13d428053f5a0fe2e9a9f6c08303ee4c129f4d17308654f9e0c884329dcb0b3c0e6924b19024e1c3c486ed0b6e134407386f729e63b929f2d07f08654f8e1ea8896a7bf3eec2895229a4520852919d50724650c4610d831104294f5e1ea8891228e4ddc48253c1898e2b5a98fc481211d32a62658b56940b28142ba931e940b2cb42bc8b66832b133c4ce40f3940a16042ba80f3032a32a41eb83d51852224499188970a5e451a991c4cf147928160ca9001032a0f5c0798195140a15e41ea8c2d11223f6c52093c10f7d281650280f3032a0f546478891099e29ec99193c1a28e14bc4535325899e323a922c6731d7d407e0f0901e88d711ac7b651918b663bea82bd029242e4c92800c6430b564efc9538fef85be245a654c6430a5207e493c919122de3d6c1f9914f116a247c7d185ab1952179a7d1c1d7004532a61439000923f4a9c01148b58c8607e419a891e873f40a4705842883b70e7c7f740f3832a16bc82b81db04ca0b1c23d802b116a32a43378f9f248a3e8c6ae85d711ae08240fe80f3063a24340b485169f4719bc9eb8fa2a48b0b1c2d788b50c824d4492281f904124f0404953d788be14429e6c4e70a2d076e0ca85af07aa45749e681daa79f488494053cd8a52242a9e5cb21278b133c4fd41db87aa550c9bb81db01c94f060798322a0af06541eb9056a77f14ac8a7539ba07a4e6a9d6c5d722ad4e6e03580b127894e4695381e10a9a14b498b53778c864f9a82bc19522ba40dc502819522ba15e4823d05714c9076e0ed9046a55b01ac1335107856a0eea823c9050a9921561628854940b4c4c0ca425d940a133c59c41f5995a13245374195832a097488381f489e32fc42638bfe832b0654823825d03ea4ddc2788f35247615e4aab523b94de133c642504783ea097482391078c86036c8578dfb11c60f4409e8133112237c488350af87b20f2495850478afe15c412e937709e207d40ca8f1b1e6b19bc23d88e32ad63eec689847b11c609943089263292d0656278819504b93c6e51e84cf185106560ca9542928f32148618c8680b724c44cd805b128d2b46606857917c1262e2bf90ae84d33c6c8a7425d83ea097456885791316310413493909887344c10a498b95a218bc2bc825d03ea310c91d93910c8a09a44c590470c961e6438684c51e6a)))) (q (q (ReplayFast.packedGroup 6 0x40560868645202a4c2260ccc110ae23062878c4e3205254749ef8428a02b05b40798f0a9a7f51ec4e2404d82da0f5c0268d3f0af64a1a69fc04d021a557253bcdf714e7133c2b0c5330ac101360b683d71a7e15ec0268715032b3e6c980404d81e605b43c5819507ae34fc2bd9441009a2bfc0b9863114ee133c6438a73191929de3188a7714e629c27cdc4cf296534fe0b6878b032a04340798a1b2aca0b3c17686ed1d622f2c38a95651e562bfc90b92bb234a12f25e5cc9d099e2a2257fc6731f3529ce16785bb284e47c464082950f4e071c10a86fb29e529962719256942b333c2b88cd48f1704340b68a690af60f5c94b456194f615c4539453581e62f0c2b88bca832b0654148c3d702d907d62628a48832b06542bd8575021a05b40799297247611d431f83ed1e1614d4994419583ea065408685b5286229a20fac10d032a03cc50d92bb2aca5474268955d1e5a1bb47588e8f15fe33dc9288d06832b06543c58290832b06540b68475052219cc1b780f30ac215d42bd952f18aa4d0415e850b08220efc80a950d03e915860ca829106de211c9d5856123f6130a477c36f056e381a0cac291032a1e2e81e904a8ac30434ab245338aea15ec91d447f899a2852148c16d07ae0a4408686451bee11fc9d590290a6511fe148847e8a67133c2638a5f14b215bc52d447f91de4a4a148c10d02da03cc31f83ed24ae4d5c22893290a6622ec7854195aaea04360ca80e301e604342b08a65032b05b408685610c8a03cc2d882bb032a0afc90d86111e6a074c903915923ba4ab47e1808f0f16007c69f419582da04346fd85610b6211fc23b82910ce23afc878836f03290a4608682bb0ac216c40b680f30c8a0a441ba91891e690a46148860325c20432148c10d02da158423f82bb0b6203cc32292e505224ab475392f50696105410c51a382c21e2a2b0c16d01e643340b6810d0ac2520c6c7c0dd0452478a2b0c10d0576363c30885b102da486c15f80f30c8a15840e991a2a3bb4bd40724561a8aa48ac2b08f2b0695462606d91889b1f04340b691dd1b1e481c11481d303e60b940e2520787a2225a8eec0f302da04342d8847f05760da414891a3a5ea3c2a8c4c3d11bb5443e1f688dca20f047401150dd8c6218bc5df4f35a8aa3a9c1314a65857616c41b98a65290524ce833893294cb3a9c0ee92288523074c9e84205a54213020cac20527f10436086816d01e6065423d866f23e6238cab58f271a2a197409990dc832b10cc086ca65032a0a44337816d08f647cc471956b221e3cd40268f2b07a2124499d88bb01ae377408692d894cb05b40ca82910cde11ec88782c526d21844ab585111f5638ec1e888c292e3336425289d085234a4c0b683d7052108162f5938f011a0812148c195052223be07992971446278c2b8929b14c90a460b68195220e03cc1ca85e5052225c40798bcf252e559c9448571133a23bc63d497181e625c42528bb50ae22eca883c16d07ae441a8a4d4ed13c5441e0ca910701e64a5c51189e30ae24a64532510fa2b24e62883c195072a4a5cab385711f1f31ec2668a4c8bcb01341a1828e8523426c19d91a302b60a3c026804b03390a3e162821b04321794148828f26dd0816338819d220d06560b68195040a3e3a86ed0a307a2220a866c0df1e1542de1e882dc9f1f10cc0ca4f3995aa132c5764f0b8c7e0fb4a7c420588f608121f5c4e71a2508169ee93370bb60fac1024c8f8322238a626c36b11064ec25cbc01f107105960b48165093106560b6819501ba0f4416e894095a3134492b49e3972e278a509c1872799174e22585d293c30b641b38eef13c2524478849e185b20d9c777904f06b506560b683d702da03cc4f0928908f6238c8f9819502d6134450984cf13ee27e4a1c8a0a94272c145a094391629283e31f83ed01ae4d5c8f149e3941e132c50949e195a231340b680f313c2278c0b9929714ee11ec471953523e5278e0b68c8f08f6238c8f9816b09a23c2c4fa943913c53c2e0e69251145a4e1c5424c8fa5be494440884cb13d5278650a8a19259a2782626c16d01e60e540ca92972ace20445079251149d2b460b684cd099e20445688c4d08f6238c8f9819502d61344647817328723232647c1cd24a232649c38bf4989b4a5c9288c7c95a3133c0798b99259a2e720cac2c50ce211ec471956b27ba18440cc8f0a82e72fc42678a2882db0654071816d02e60654071858102da15e4866416d832a038c0ca8a0515a205b478d85712aad22860f088a095a306540718ad0986f0dcc2d8948303ba0aec753826b042a084c19f916095a315e42bf819502da48ec502c5af272113d626792a4832b05b427a819501e619143ee8a0515a230dc2ba8c2d098e313461d4c3782da065427a80f30c8a1f745028ad11852131c61b8c4d989a196462ac4e3268131361ea92a7114d2b4614185751e71281627a819502e705b40b99065099e15d461444f582da13d40ca8b290ae22c9c2d792a707aa225c62644f5832a05b46268a051a5a4574a068c8f1f1e0a0c0e385712422315462084f515a1323e0798b890ae22e2a502cc4d140a313e2d78c3587aa42da502cc4d032a05b40798c4f140a15c4613cc27098e4df461a4c4f82da43746274c4d832a31342d787b107aa4a9c01188bb221d31366268571032a555a626c19502da) (ReplayFast.packedGroup 6 0xcb450c86490f1e1d44267914317e128668728a2893df044c25284a7065a01344e983d7184a275e2678a3893a718c487292968adb0cb42b69021130318c40268d5e8adb15b408984a7065a26041eb8a4a930318c402686490f1e1bbc3a88777a28616e679692868adb044c318804d0c921e3c37787770ad90cb6071832d0b7218c402686490f1a3ac43c786ef1e5a25f44ae8c4f12c250944b2497d809a4392496c959098e255a2dcc1130c62013419686490f1a3ac43c786ef0b721ddc253953d07ae45c47968b311143473c8f84777894a129c1eb8f2d164916e602681130ada129c31886490f1a3ac43c787670dde1d441ba953d0fba3c2c1e88f2d2286220c5b290c316b915b625286310c921e3c37787511e5a450c5a8432d865a18c4089804d0b7254f44c086490f2a19f42b6897b130616ec89083d712f116e64be84a112f20f5c2b6d0e512fd0cb608984a5094e19141a583750c62013419681df20ce16e4324879507ae1d742b68be2865b0dd4318804d0eee34b43ee864921ca0cb460a4777a1ca302235bc229118510be4db846913390cb63c68eb10f1e1d9c86683d1181a220c8614113809a1914217877716fe25cc326878f0f321adc38688a117a224b450c816f065a34341ce837715520a541b489d303be16cc135805913ae0d2c0898d5a93af419c0ef85b32822098a4e9c42f0eee22845e8804d0c9a1e3c3a88bc113a621247b88e2f1791274e026864d0f1e1bbc3a89130914310bc3bb93ef114210bc3bb8bc113a648fc4248f711a362f224e9c42f0eee0da42d889d31432133482d8bb693a710bc3bb8d2d25b11dde4e9842f0eee24b44a549d3885e24b4026864d0f1e1d448a1944092970f5c94a8a108eef10bc49689e28eeb046c81484e31eb21dd239dc5bb1e4645b4454873b0bed10be2178777145a303c4f7804d0c62191c3cc870d0f2a19f44e9894b15f62a1481f89d693a701344e98a8117ea341a4f7c9ef1ee2303c516842f0eee4adc02686310c8e1e6438689cb0f1a3ac468d8c36939729e44e5911d19f930de6778ce7069a33ca3bbcc0f13de30dc3378c55255a538c1b38776986f10bc60792dc945b10bc5168c0f81c627ba502cd1b181d27be0268631085e191c3c786ef10f33cb4424442f986e01343188a050c8e1e5433e8ebb24763dc44968e9507ae10bc94a9565202a27bc79a442f94d240dc8238dc30f7221e4217846d15913a565028ebb2476013431886470f1a3ac43c787671ee224b495d8a2317f60f5c2f192950b7622a49598e9509660d9c16c90c3180130de75d92b72475281675d8a052475036606c8c369e6b2b8c3dc8cbc9ce3178c73848a18b5e228491d45b986960aec2d88f350b713aee91d804d1d5a1e3c3a880e31d76450c9789295032943c687881949d7748ec0718ebb252d4bc60ca83d121e13aee0268ebaa5bf11b463c4ebb8c623aec32345b9857616c42dc5167a2ce0d8a06cc93301b236da96ccbb709962e72508cb9514214b4e4ad91a18996255a496c04d0c8a038c8d0492b9256133c2648996925724b4263892aa043248c26789568adb1f745f381df0ad9291e0e385b984c609ac753902083eb07d4523456d8a4a437c2dc856d043a156c14a826103ca408295bc3d520624c5a45fc091117d1f7632287dc8c2719bc309500586de40126f9c0a91be5017604b805c89c310f42704fff814e3ffa928c0a724a1001604f8004a55b54cca9746d186d21b42952c4eb294d41263369048a533007c98e4d6b80a635aa941d5072a09496604d94dea33b0ff48ce4d4d82923532270c14909c149562d694889c8f09f47234fff88763ffa928c14928a548fe0268bc128be2aa28eed1dd1389404692a9011140148ee322834b009a39ba915c4671d5148a6aa28a02a4371324599499f86d2267a88ec16f2255267ea549282926b267c26789349e4f4bc48a1807e9c9318fc1f6883897eb0de41964a2d97ea133c5164d01a23a46325fdca33099e2fea638c63f1e1652ea089c113026127be2649530929701341bc8c711d5227bc196894a8fdf038431f80dd0fdd0fc61f8883898e33d5c2f98eb294bb31c452e84c7149d31c626484cf18e11e2e1e893168ee71dcc72445338322032ca1142918ce651c479384eb09d211f43fd8899056245ca0b6d03b2149043606d83d11106376c01182291dfa04dc130407fa5a64ada026c78b009a0a44079807f0af614cc2ba810d02da1914866923f19951e2e07185330f1524c64da84cd126114ce29980e11a0114ce0b6829100fe03cc78585330aea15ec08686451bee131c65691e389c641f4a8e81330a2514ce0b680f31e1614ca8eec9c312fe4dac4e450158b763aca765cbad098e2e7a60cc6590cb6098a03fc07f1832340606f804c9833038403f4a1599ee15c4680407f821a03cc60c8bb905223064086816d1d9603cc7858a15163a01fc69f4ecb81c640525dcd5411771306680a810d02da03cc60c8b9f098e2eb4836937b07a24d7a60cc16d021a0a4432280f3202a038c7858b1d1bee0b3c26382ed0dda1bbc75886f70e0a477460c91e31d96039c9dc88cf097e331a8f1c4d109c63a3c6634ecb9d961264289921702d640a41cd8379198d4776339947118aa13446638cbf24f632e28d2c12121454626487904d11fd4056148810d02da03cc80a8f0b0ac1)) (q (ReplayFast.packedGroup 6 0x22224ddc01f26ed222606e849d0f3a457a1dcc3290c860b5c07a8eeb122d07ee1b6833b03f60ee433983bf03320edc4dd8898877307ec44482b106da07ec19d8a570ce60ee40c38093137713a49a0488986da0e9c339851487e3532473a41fb86763b8c0fd83f105ae190c1e6832903aa47dc8af933f0d1703248a043f181c207ec1b6901f0d1647dc6a0868b090607ec0e790f300e20b5c8a380dd07e23be458885e9111206841e089ef1b3e3a4474e8ce71acd0fc60fd832906760fc40fe86eb870e0ed21f8c1fb05ae190c19d8ace83f70cec77181fa85bb4cfc1fa8c15093507ee0fd82dd03aa0f1498b42dd83f60cec9558f0883f71fbc16e82b10d16120c19d81fb03c235040e787dd181e39a20fdcf09042e0b6c0fd42dd81c20cec37582db05ea084416e9499144a07ea16ec6eb05ba189406e80e107e11bae06e80e106760db417e894103aa26ea345c2c518dd0aa6a1f868b0dd60aa4a0f8e1699cf00948ce4c6f86da19c419d83b7070e0cec7b8828e98c703147b245158a32145405f900f186f114424346178b52185a60bd1572a0130560478f58981f3194617846918912a061e39316937708645408de7293219cc512446588ca26ec233899887fb0ff46974c0d93b215f44e34a2596220ed24f7ca2513dd1196232846d13412fd671181011b492faea628fb1012e36325f2c7dd13252f8e5f185530aaa39825f1ce1d0aa238a25f0c48708a6246c7ca43fd9c3a0ff47104bd18fba3f225e4d4c10b412f065da8ed7298214dc7764bb5834216825c6cdf91ac203f46e64b89812e027c6b84b7f81323daa593c3c5039d2c46041808d03392aa6a6485e31d4128966a98a2495030864a4c83b694e3027c0bf4a578ce6456a514cd431451292e2dd94fe946f338425189d88ee71dcc7508e4b0be63a5a516c483039d28a66a48e6907fa397a512cc5918cd28662328c9a940b02f424449ffa99239c24f7cd5118c527a632180f12335275e482889a93a749c43244947a10e31bc2628c7a83eb251c0fa89cb899a1324635497b92f6133c4f4497b93ce13245634973a196308c485432d8b620cb24a2c62d12890cb615d81f91cb609aa06cc32d01b225b49f7494ba1121b923bbc4e313a640a22b6c1c7048d036606c832d0ada1ddc06f894a8adb0364070856d065a036406f94408adb0134196856c90f3071c89d4777865a036406f89e2865b03640708631009a19243c786ef10f2036407080d912e625ec4b6832d13de1dda196c96d12e618c4026832d07ae272a4bdc9730cde275c4bd8631009a19243c68eb10f1e1bbc9a084d11e5a3a3c5e947778c62013432487770f1d25ee026897312da275c318897a93df18c402686490f1a3ac43c786ef07ae4a54796956526d62f4a3bbc6ef0ea2037c3bb49d7a052138c95049d3a42e47b24e5d29512f725ec6af8b1492f7133c2638a2492e703640708631009a19243c786ef12da3cb4944496d81be03624b4c2af28c6024a4a3c4cf098e132c52b4931926227fa49ac5b30cea4552498c4cf2435228606f8369114222ea495ca3713f5249e2dd9120924b0da4450c2e504520d84a5494e28eeb008415d8ddb0b620da498d4373852a4062089d35d097d036608980d906e625cc2538b8d1e160f5c5e48d1b17810dce06c877506e624d23bac3730226129c06c8631009a1dd432487990e1a228451f911d18c52286318804d0c921e643868f0b07ae272c68d8a71223a33ca3bac0d917ca3c2c60b83d714090dce06c8631009a038c6af884881b303641b98113114225a43ba84cf12491dd64b483d712ce0f5425084c712da1dd44b548a181b20dcc026896f21ca18b44bb437386e6044c25380d911420f5ca4e48a186e6044c25380d9009a22845c4944b172522867858bcf21ca51021b9c11301b2129c252837311420f5c5c184c720fe2e12450c3d7170d0dce08980e3009a036425384a506e615b45cc84c727e915b687291630c5a2c421b9cbb3170e3c2c68d8bb481b3044c1b9856d01b2228449583d7252a4a4c497929b28c1228606c8373124e133c4bd40d98ada0dcc06c8631009a038c45086490f1e1e54377867d07ae457479689611276255c91589549143038c3188d5f12a515b61b9856d009a18c487294648adb0dcc071804d0c6219243c786ef0ada3cb44ae437381b218c4089804d094e12941b989310c921e3c3c686ef1d62251c1eb8f2d14960f5c071915d166245c4450494787ae309421989d692630dcc08984a70c6201341eb83d517d619243c7878d0dde1d9c7588f2d162645c416e836715010dce08984a70c620134324878f0f1a1d44758837301c624c48a192f11a021f72498c37301c601344e9456d8c6243921b9c631009a0dcc324878d1d621e3c37787510226129c8a18f2d164e2d9478591f10b8a2d721b9c113094e18c402686490f1e1e343a887671d620cb40718a1922862f8460a84cf216e3c2c1b38946865b18c4324878f0dde1d448a18f2d163503662b692b701b227bc318804d145219243c7878d0f321d44758870d228627248ee8e8f225619bca9340d98ada0dcc322832d0b663dc406c8fd8865b27bc1968631009a4394498492f925e128449449ef8ada4adc4f78113094e28b4318804d0c921e3c3a889ef065a0f448a190f09503430c5f14a2daa7a1f72514c04d0c62) (q (ReplayFast.packedGroup 6 0x81c25a80d901fa0d044444289833e0f5c159819f096a081c06c80fd067e0d040fb94c907aa4c5c464862b0f16136c1448379172228742bb894c8513199414487ab0aee1c3437f44db81b225dc8be84da8f1708a415546ff93262e4488e8a4289b7273c5e6911d14f90a2631990f929fe1ea433e93671586119c56941f7833e0b641b38207096a14a483381f701ba0a2423842b381c612d410380fd068203645fc84cf1461081e25a819f03c20d9c29582d909b6037440c419f896a03f41a0833f033e081c3c582b31b1e0aae0ee82d906ce12d44cf836101060aac130813700d506ae0d585f885670364a6482b313b2307c5eb8d0b11ce05bc4ee42b3856603644f986ff1a12340c5808c210f722c343bd49f381b2532450380e3155215bc4f9894d929a25d45298aaa929b0de41a6879f0f5205bc33e936712992aa64e78bcd294629f24f9ca83143a27cc9b5848d0f71294e0b7808a940f036450380e31461281e2678bf893bb038c54347ef85b212d40ee822d1a460aac4cf478b833e181616c836701fa12d417d80dd03421e2c26dd4f104620be60f781a885e7413c0d442b381b20acc5888cf515e22f1467c8c1322fe47c2144cc1b27d64764503820f897a294a103c19f01fa0cfc1b382d9144a3f120fbc1f7051206a61ad839302c30d6c0b08360833f038c07e83410fde350419f84b5033e03642f194c906ce0b641798d6722c2083c10682071b3e393c7098e37144a06a47e58dcf009e52b470889dc85e712d43f780fd0682067c19f80d909b653242f18d411552101c2008e9d1d923a42165d09d1f66167a0cfc0fd033e0cfc25a82f305f20b2c085810f009e020406e851309c6294a165c0fd05f20bcc3f782cb1fda544a165c0fd05f60854a4280fd06821fbc17d821505f20bcc19f84b51e5e18141ec83c50596073a302cbe50fba18146328be918d2316c521816f0f3d0b2e05f902526c60b2a588cc13178a0de467c4a37a006085250ad3a1196524e60488c0d24e9136e5f28c6514862fa46348b9118c216eca5142b3942a33d20f6c4cf192d067e07e833f068212d46738c0f041e083410380e322c20d9c16c810f144a013c5b88e111a8236b495483d90f3a0f1431581ed033e28dc159419f833e136a0f6c1ed1cfa38c41818dc885673a8471a90eb0565067e6a086490f1e1d440cf84a72a9e12845888e2f136d067e0cf8e0f1d4236747258df91d2e014411e89392a124e72607c4b501fa0d046738cef09060f641e281cf181e31946298c6929fa316a677c4db09063ba40e74aa981b22aa2673c2d924722502331ca230cc64a4a672cec724da013a66ed56b0336146207ec36701f928de6078ea3146d31be7378de901fe36e260dc0912316496a60ac121084a130a606c09123fd2f4666b84cb19212dc604180850bd103f607180fc964f0a1c1654a818c6a19945b887a693c3521c13149dd9a8255ca4bbc0d92992340c60d91f1179924de7518c0e81fb038407e488b93b2273c4ee89c68dff24dcaaa42fd8ade276207ec0fd05fa07543c5466386f2278a17ec0fd216e0bf217ac8d717690ace66b84cd14f903f607e82b3009e12d40408eef03aa4c5c00f82f5150225da1e6c3cd18190ace07e8f011dde075416c90a901fa12d437f866f213e278415986628dff037477781d505b203f498b83c51502078425a86ff11164edc4bbd02914a5222e0e78be48dff3bbc0ea931703c20b6425a83c5144a36847dd86ff039e136c7e4466384324fb4a89460589b62fa45c8837918d10f362c0857f138903f61e684b50c0a1e1c07e84648c0b03f425a82d91dde07540f080dd0b6a245c32f863b0ce9119606c929c81fb3bbc0f081d5038e12d498b801f0a6e03f42d4909508ca013c105820101720204708861101f216dc16c8a530c520cf42688491206e18ac0cf860511162c444bb86630f4a1d44a68929c92ef067c49c89771bde37b2588c9c7240626d2445c4a7253918164458e4116fa3ff45c0446581fa3bbc0ea931705b216a429b81d51ee21194a8984250cbe167c302821888cb12d416c83c5003e294c9e18a25093103f677781d5262e14dc0f081c705b23dc4314862b0c76350407e804f01722f447348465253a4a5c2538ffc81fb12d477781d503c20b645128f71262e14dc314863b1a82067c07e8483164e2f92567c08d01020b2a529c129214528969dc8f5d06b9285667c85bb19e124de50a85750af633b2444cc9f099e2a2a375ca53099231d22cac937099e268a283c59506c112d689281d50f1606ca236c423205d0db664884cf14f903f66a48de901fa36e219dc4c519750b6e96e8a69253a3c8c94941fb979e19220d9c1fb03660db419d8a5701c2013a0fdc33b036607ec194820b02161baa0f6ce9d1c623a4c0f68e8683f707ec84d810b036507ee0fd81b31d6e189431382db07aa55621e6c1dd1ddd07ee0d98eef1dc6075410581c706da042c1df83b50cb20f34070863f0c460ddca52804f1eba02147d7846d1a822a0424c950109a239a4232901b1d4628640fd446d8fba319462d8c69282a314a1e6c1b31dde075417a846d1176041c1e6849c88db06cc77782f50416042c1da804f1eba02147b8879d07ea12720d9c0e303650ee6236850683f72eec6708cdd19ca12d466841b383f60ca4321833b05ae0ee419181b303f2) (ReplayFast.packedGroup 6 0x2a3a4d8c0b925b5012623e80492ac50ad61b282b511320eda4cfc47b28f9222604893131111262e1b580810306046489a488981220e84444496d89ca108c25e4939a5da31f2464c127244d222606e809107ae550c3f047fb8a5616ac2d293ad20550fce7dd84e90a26114ca9c43318ff6021a158c3d706620adc19882b122ba535416dc08707e651c2158c2db072a23241588888926b128425389be92030f544eb42b19aba0cc404882c5056241bc9ec83d5267d23261988d5d0122037449a82c505621f82198c33101220e861ea80db13ad0cc604888c901ba0cc4048943b0fc10cc66ae809106621b8a16dc3a1056e0b6ca6a8d5d0122464492e45e783224dca16dc901074235749a882950cce191416d809112020e849a8832f1272493457f83f3817e30da158c64103f249e4158916f07e6179a49cc1f91d712406048890101ba1f82480cd5d074224d414a86670c8a240416d4935a49a50cc57f4901858a0e82323c6730a310e8648083a10c8d24060488647119316cc1b7826b070e0cbc7e783b48c8f02446ae86470dc70d941c386430dc51f866b9937701c9191e19780908c270d949da43a9830e395211bc0df2662256a048cd5d046e25b41d08d5d046e10cc11b8d5d189e0244333896d032219cc1b883d511064ea476583a9098e2e749dd8ba287532eac9dd8bb0857b087486f4091846e024415e896d07430f5444b822924290af611b80910a5616cc15e861327c50af604882370c8a0af41d08c4f12690e8604882370b66089a048c23701220af421942118462225a048c645057a0244295823727e219d42d591548123084411b88c90a5616ac8e48c1701222f2411893e2842308dc46485ab06e2197c0908c15110631344808c3903b60e841d4950328463f0410842bd846e0af42d9898b12720af611b86471aba25b4a38808708a249140c8867306e20af43338ff505221454243917301660ddca2787e106ae08ec56284a7129d262e77d896c9273307411b4647927208dc4b683710322262c4cf89b10cce18c48e08646936319cc33380dd10924eec5e9499f81ba0af433386310c8e1e3c4c591bb15f1262e49c8237129a25b249cc237057a0f544418897120314ac2d594f123922402236d24506d6048460a90e31b510af611b87c906e235744b64227823646bc1ba846d1a9e0af41138262919316ac71c47c793d6133c564478b88ce4cbc59246eb8b6609aa121c6490f1e1bbc37542378f1608dc2d991971fa20adc83390e1242908de3c59419046e0f5c6ae878b01ba199c49c898b04861f1c1ea9227024e008c464862b1abe278a4c5c0dd0cce1e2c6ae8977127324e4913812706ca211c07249399262359450847c78f8e128481b47c7aa7631aa121cb3509422c8211bc93914d224e46ae878b072a0374333898b046e44e4a928646846f1e5433e8237149e090c52a8d370b76238211bc78d1d621e3c3b386ef0c8a4a244e5929313c60b6c96e84cd24921f1c11b8ac893171e2c4bbc3952acd25a6ab2894d8ce6315249cc78b0ce6037462a8a11229a24c2480c5ab0a563a9ca8181ef17912226a6e90368fdf114c22f90808f17357406c46ff8c7e2402375ca111e5a24c217dc0670bbe0bea157d1b5055e18421cfc673073d199e6ae804c8cc716a42ea802a8c2708ac72e46058f3a07822a1c9050c51136e2d7826484d326c420d89a284a309448b941e19dd6409a0eac5b112d103767b880dc82c308b40b0410f99ca085207ecc8b09963342075c46725bd037608780fd0c860b6477781d503c20374134891681bb0b6408780fd1dde190c06e80ea896b1bac2678a60884308ac4f043678b42168c29b84268683008c064849a804f009ca5c433f8c8207e4819432b91ae168217dc1a1232a008a17cd4150cce3482179c5bd26cd0ace5e18575177d0a262528cd4821f0cac087420781fe0e6a0eec5d5033f14c490c410f81c6043c0ee8367033e16c415d826b0fde3dc4103806b041f45643094207821e12d43f780d90511043e0718f71096a043c1078543040d083e16c8367236a023c49c845908be00741074207821e16dc7b88367033e12d42d4905b0c0a0acc1038663252640dc37e84a113150ace0cf85a906ce416c144c0fd06824a72103c4b5033e16a41b3905b1ee22f3c325878d1d62043c2db8a23252647c44f1410f833e043c9cc80fd067e0d0425a820705121192103c605021f3dc416c8367033e03f425a810f056607842d78d5d254e081a159c0fd033e043c21082f305f6067c3378f7105b20d9c07e833f096a081c17c905b042a182415942f381fa12d4210819f06ce0b6426d81d504120bcc49c910b0c21136e07e84b50842067c0878f7105b20d9c7f6820685f33a9c17c4207aa2624e41038c42884303f40cf810f06ce3554210410f821e39b2210c0fd05f6067c2d48f7101ba2ed40d08ea70462167c10a9317079610841638485039e40da159c51924c606a47f6823285573c3c10394e282c30d840b094e2851311ec3378cdc840f0234119816083ef049c011419f83ee067c0f082d906ce03f41a084b5040e03641448c1f1a162f5c19f89d91a0a178ca648cff23e214943d2876705664d6c15542b3a3e21eac38687a50ece0de46828afd0b16239c10e839902de0d8411b8239150e04dc6ba41f781c607da144c0e30512)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27c40ca84cf2052138c95492570ac127c600b88890cde31540ca49ed802e22244f5cd65288125ce4448017250d0b1e5a49146802f037400b82c712e6266694980f30c5a439496e4973802e03cc4cc82c713d6517c92a897293d70b1c944497394d627aa163c999002e25cc1638a550992415c63b42c792e6266400b80f324aa0b1a4b9c01712e627b40798ad493db03cc31690e5109125ce00b80f30c5a266401c888913da49544f88aab01e60b7c54789f701ae25cc53b49f79f2e1e64386895702de34341ce8b3d052a16a4132905e93e32c54a2f8aae93db005c079925513d72bc44fe49dfa0a23d0c69149cf86ee0a5433d499981ba005c16f80f3099e131c4cc945f1a36273c4f589df20ae4394316929293d7297418f90e493bf03cc5428a791f2e19043c78b5f0c51273e16f925520f627b24ccc4cf01e6282c7cb878f0ea2346c29f825d030f146c8644017802e061c81c89990072005c06e80d92512278c31886490f1e495457e4999802e061c81c8039002e037406c92890996133ca2f925513d5061e00b80dd007203640c3928913c6288c4e785710afe40dc949929b149231ec9679103133208c497a49cf802e278c318803901ba4a240c380d90c921e3c9c28afc92974a4464141878072036400b80dd2512132c26781870ae215fc27a890d83ba40da0c3d45f270a27aa00bc01701ba00e44448187121a252c2bd857f17ee2e7c59e8a510fba327496789bf941e26824a5c90d12962b5401c80d924aa277a4a5c039121a061c06e80d9162a2c1459e86311682161c1bc85b7273e4cd4547490d830e037401c80d9121a15ec26792bb143628245e58ee5137d243606e890d0c5a18c450f490d899e24344a58648937f49544f8490d807203644fc8a0913ee18c45058379273e49544df418781ba222432281871bee2f3c324878f0dde066468d8f2d1735066668d8b38830f03740c384cf1a3629fa0c3c8890c8a061c6fb8198830f2224539862d099e346c12e8d5f142d005e01c80d9002e15c42bf81870482324c3318c30848315fc2b880d90b5219bc06e82410cc6440c5ce8bdb17062c84116829524fe2042120c0dd17e62ce45cd8c291bf600ac40885b7039a32020c3c57f0cde037401c80d9030e198c8818b9d043a08b414a93c5048244ba0c3c03901b216a4337818708f600ac13285d72ad6344a0c3c57f0ae24c8a00bc03901b24e1400b818701ba0b1e4ef8b40830f03642d4866f01ba066488194430baa2e74117860d058e246c5df818683332b5453b4017802e00e406c938501ba273ca2f890c802f00e406c93850b5219bc06e8187033214c4a2185d508e22e74211860d002e2efe27383a9824a12fa0ccc0dd030e267c7cb878f0ea2066484583a9225d06660cc825c973b16a488a4a6185be18a24bbc0dd251100e601c888912ee4a5a159c0f3056525de530857b009a00e44bb8b9d15fe29a25cec57100723e3a588cfc51c92034461c4a61807229849494b0da8be2bb2530cad514c12c0606e8b3d15fe2ce24bbc03912ed2bfe2d491a895fb2bf4266944713cd2bf6a238ac895f7517c5644af1a8be279a530c0dd00724a224fac2c508f649cc90e826526d23eaca74403980724c5401c832914c227d256ac62d15573e5c4a5c78f0ea2252a530c32f14c129de68d825c94c319cc32192ad07a2039400e80c9068236ac2748e7a93eb00e41948a60921b133c4fa43a99f2e1e3c3a8908b099e551c4f64243858a50ea0ccc4cf2a8e27ea01cc039033219cc1a18aff249a11449f9821704364ab400b4199807222240cc864518e229da0ccc6731112066462a819511de090c284897a848703744984199833222246384199979e03743398c550485061e7cb878f12f6511c49840398072042633982c5009a185c23c85a9210617642408093030e54b433982c5009a185c23c85a9210617641b283a880734e9c01c81090bb617741628aab08f64da41d488e303322432555c88929790ea633983a9077504261628611090211e444c8889058a00e493986730c1e0424a744039aa3600e24cfc66f133d2aa6262953a942719cc5094a5381ba51523f7c0dd1fd11df61ab877c8887053c22145d384fe174a3eac0a71db11c5692b93748477482486641f587a2380a01cc0dd111200e40fa8af10b6e08ec2f286710e2a294a11dc0dd25262aac73384d1208907d616281f5155200e42db82c50ce20374444905f08f6185c03887ef21023f0c268823b1cce2b545798afb0faa2b8a554c2c503ea19c406e8889133e417a38ad2a9205e22641b29476807300e4444871501ba2bc201cc71500720ddc06e83651b7a52340e492928e2b0b1401c8611090211e444c41f586ca381a01cc715058a2aa401c81f495532aa438a80dd11122bc69498aaba52e25ec845928895530b1493980dd14c3222482f47159112294c38a92971a36411a38ac0dd06ca355438a4a5386ca3d42508c5ad1a4646bc50888992ad2189c0d0811d20f1293e1ab944e84a319cc8aa838704a242e2518c8e9143b132c45e4a11845a1b447c1912908b23ee2503c5ad045a4154a5485df179127ce6918295045a3e5c3ca867d0c5a2d5c59591270b7a2d4a113c5ad044d277ea2f8ad493bb16f489049d9833e1784a3884eb0661275e3389084939f133c50549cba87a0f724dfc9df099e) (ReplayFast.packedGroup 6 0x23965f68ce0915b345490e430f861e38ba41bc0f51be120ce27292352aa120465b9856f16d11cee88d93668e3b0b7c82846d59f0a38ba2f5c57d2305178649b8ce1143231922d3c1c113c115863ba8022808f011c8124237846e1294996453385c23d3a22fd1cf1091103e22f8610811b023404785ea867b02ec72842e781ba01ca0e5c11f067901ce039804d039634e408481cb00e601341b88d550a7a0424039857f0396064433983710fba51c4043845108fa179c0b18e7b07120b9a0e5c1090396103c283c6711865103e1c080730afe14f43ee8f0b1dbd072e039804d0212072c144c6710b523afa0e5c073009a15c42bf857b0a7a1f741c081cb16220a2469f41cb80e615ec51d857b039649845dc41cb839620421c0c0df02110b9e47e83ba84af2f5444c41cb89962ba2039c5e104ae01cc0e581090a7a0b9c06f8f0b1a3625c2173c7dd01be24d20e5c0730a0e0424326878f0ea20b9c5d186310396439464c42e784ae01cc28384cb021219343c78751177a072c31890e519bd072e2d68a11045a0b9c0e38bd5113215842a040738a0e0adc2f081090a7a072c03984a10da901ce08482570a0e0adc7cb878f03961e347588751046a0e5429e83810996103c0398533021a4df449c440f82120e5428382351f2e1e3c3ca867d03960e043c68eb109961d4441988370e7614cc4244381821217842838f970f1e1e3475887510c5a0e0429990e519290e0626581cb9f2e1e3c3a885070bc2095c0e591431f2e1e34758878f0ea20adc084853d0a6604344dc87dc8397095c2f08f970f1a3ac43ca867d0f1e1d442838235072a04242d381cb116222b439d853318f9072e2f082570a0e072c2d3853d1f2e1e34758878f0ea20adc11a83950212512c2998bb714622394167838103921bf485685c302a6103a1c0c53d289604247cb878f0ea21e34758853311ca28c45db82b7046a0e541c0837f081f103c36ac10d0fb9103e7cb87950cfa1c7431684672242436c20785c11f51169e7cb878d1d621e3c3a8862d021214cc8728cda8a6716b4508822d0a660b9e50890510da2074c173889c8397095c2f081091f2e1e3475887950cfa18b4283823506e20e545ab883d10821cec4248b3b13e501ce7cb878d1d621e5433e878f0ece18b49b69397209a484c0e5873b00e61b52299c1c706ee445c2a0450784ae169c299837704ae04240e484d120da141c26988eb28be4e2a475c4d3106b132c5994647a19a1f722d3c5a7264e517c79c45a7961a2d6a299c257021210cc2318507021210cc231853328be4c62299c1090866118c990424184822292283d32128be4f0457d42dba77203e41738dbe84af042416d82b722e6095c043847d08ea226212bc10905b60adc47781910ce617848aa88eb0a66513c12b85068a67042415b917311de0d5c283c087021245cc1c4837709a2072429e87dd03221ffc7c684511f7a226403394bd04c22f3c0e390e913b6129c5c642db8bc214f416d85b5248a042216dc109052204242f082db02120644339837122e63afc41a85070c8e02cc299942306ae06844758d3b2842169a475d4710211141e0908c1526f6220c2834835821245cc1c4838b0bc2179c08e835717c2021a2f0c10913ae0424162917307160e24a388835010d158628d95688aaf35fc2ab8d9689eb071c4ef425d845a06a2120c231118507761bb92fc836f16dc99a41098a7a04220ccc22d266a17840d4410981ba005c0e3825d033204240db88790af6278c92486ef0e0a07745fb8c7f14a23cc41bc8c9c83bb09740db8199021221e42b8857f13c6036412084f5099a077461244f583ba28d2120c017038e4924377870517e631ec5268f3106f2252a0dbc1090332097432284f50af615c42bf81b71e0631fc5cf87dd0c620b3c47589be836f013457f8561179e31ec61482cf11d617944ce41098332097400b864509ea15ec2bf810904823c0c5cf8a5117ee1f740db92f5193a4b3c4d041b7803a06dc4a042418ae2013412089f11925042627a857b0ce6042462a95648ac32bfc5cd44f590f20666944819901b2097427a857b0ae215fc59e8b390cc62c8227ac25d160a18c400b81c721cd066612e81990a9e13d4026857b160113d612e8b050c62005c0e384f521d22cf227ac19904ba005c0e384f50f1e1d448868aff1091066612e819889eb3e5c5a0425d802e071c2b0839501b2097489d857b0afe25cc27a890d14d113d600b81c71f2613d24b9c017038e158412e913b0afe3e4c1ca80d912e61f744fb853107a218fc00349f7a27615ec7c9933c92e70e5406c801713e20e5406c85a9099e131c51e8a5b04ca25b64b6866f255a344a12ed2890ac225cc2bd8017038e3e4caa9839501b2005c4f8825c92e7133c4b98a0a93e319bc5ce85d50a6207f423849ed9fd603924f4cfed03c51586267856092d316a416282648ac315844b4857b0ae228cc0268a7f15fe2a224b4c96910f321e400b49699416158600b81c712d201342b0496992e6559c00b81c71f2615ec2bf89e912d228ba4f4c1091456198c7df4973802e071c2b0cf970f1e1d442a240179112005c94b80dd002e22240ca89e91112005c0ca8561166e191462a902909c627b433783c707b2495c6fb456181ba005c44492971112005c4b98561032a27a64f484e32089158600b888913da)) (q (ReplayFast.packedGroup 6 0x4dec65d41aba14a1ea433e9105271a06ac52545098c2629f2059c36d0b8e02cc5e88ceb06422f34167837115ea22bc2848cfb052235546a040b386422f44339837122324d0405980868c2713347668cd68643190c19045c781ba2da2190d0b90b8e08a41908fee8b8f00e4309447d83220dc48b985c7027d02ce228819108fa324424380b3284604842638cba88fb114423e88990bce45cc0b188fc84bb0974828829323bd260e4c19102906f20dc8a049c392de27144e18f151391288e8e88b30943f3b1c06f903c93232d5c2b78b50837b07bc0de81a89147132c4ad489f96322d5c14f8a92902320445b1481f967e132c5ac47d18cde455400b41158d5a04522e3c2b7058601b220fc5c7083d1d1e01c8432845f04b46c84039870e0cbc3a3803920e6190c8148eb480730b7c91e8039023a01be0d0914680730b7c988874723ee037485c823114da48f41c3806f045e00e43e88e8503c51f4619783b502ae2dc49aa819c845f3d0494e41fd9922326c8eb8c9e80df3d0494e889f065e0d9416f91f7262242e41178a6d01e6228c9e190b5103e23f422d806f007207f41058e271452352473a8e5f0fa23642451c0f3065e39ca44fc747065e48f41c384d1113e07f418e84bd23c1227e7a0803925391efe7048e43047a364a3a3d0b90b3a4ac20c6c18d0125126e4c193f08033291c00c4347838e53d2048c16910a1011e048804718ca03cc3ee804d07aa35747ed8a4103ae225a048cc671fb629040238c6501222f9c0d98347143e1f721a3c09117ce06cc596804718ca3e5c3c786ef1fb629041a381c7185a49242638b8f28ea30ea1a3c04711123192048c34701220ddc7ed8a4106f22e3c16f8dbf023a24148a34091868e3f6c520804718ca3e5c3cc870d1146227c37e81c91f320e642db827508960524052869d0e9a126c62f85d10a5640ac2a780dd146208c495880910caf036c479449b808e31942db83950b0a316493c80d8868f011c6328fdb14821f7406e8a1e808f41940238c2d26fa1efa023d237171e126c023873d052a0d1c5f380dd165a126c3a3865709a2319c3358c4709a630ec31d8497213a12f23a3cc6706f20b3c24d8a3b270e07940e38212808f2e3c02383478e8e0d1c4c848cf983a4952023c0dd165a0b3c63386350a7a2f9c1bc927d23aa0e640e385b70e0e1bec4678f1301ce07948b280470b6655248e489ee808f1d1c4c8849b042e084c0238e568e8f288c3a38a33188e126c6338b8f147a0de47718be6947b0b3c77190bb17cd28ee31a830720763cda51ac2cf222528ce780849b866e126a518c5b72a9227ba24dc49b0692264224dc0fb093628be31d82dd87aa0b74a7c449b971e18e4327863901ba2cb463386590cda47245f381c7270e1e2426880e70935288e06e8b2c943f2cb450f8c5118ce23dc0448ac0943f03cc633862d212e314250dd0ed18b5286644d8f86942f19b42d58ebe941f05bc8e24a0b83be2222504c34516dd0ecea2383b2940f0ddc38e49f9843a0b7cab748f781e6422a3bec77d0495230e4ed81089137071c4444871809a41d20b6c63502da0c1a1f5c04d26d909663248f970c5e3172125c8f7078e096421684271aba023c22c87fb0c2241ac125898329c621c212cc8f704b24da430883c71b4e230a19ec1d90045096619e81d710d2096219ec33d11ee4fc44448597248e313c94e425987d6196c12c460d913603e21f5c3c710e10966a6d85af11ee44643068259051a0f1c4418362867b23dc2d7866f211e18347cf845922ae0fac25d833d23710fae1f584be91ef4eac6ae81d7275611348ab88f713ef21a425f48f7889a455c29583c71aba001c31289f711ee12ec4fc8da706c527f6178928893f34b9443849f7889a455c27383d726e11036138840c93b7276c90089e293e707e49ea83c51215278e17380d893b7510c881823110c9260e4c1874a937f03fc0808d2a93070f5c8ae874a8ebf19a4842474b836a03740f146d58daa475a280d0790c4e43da0e1c343038512460e6900c8807125477543df89223baa12fce8b0d92097c768409b81365532100cd5d0b56161429e8deb1d0a0f7c1008de287bf3a146ae902b036a14ac1ef8e85078e357481581b51bd616ac295853d1bd21bfc2c28ea705963b246ec83f71bca09f42a985ef087e17442c187490ee10f7e1e3914f0045080622485b71bd20f7c69282011bb2082c6ef8ff90ee23fec1fb83fb1bca02e422694730a0212121efc55108060f7c2c185f10bde377c6f281fd04b637645c48e4687bf1544224875f0e961c4434683df001234646ec820103fa3494a008dde92ff020c805493d927a254c4bf908b130526e66b980e511224f822f4c4530bd126861718f2092e7517c9a94971802e12d24a5ce1d088e38921b9c0f30df907761b981dc92734f641f288ba926f376c13048eb8c8623aa49ac3d51175194e31e8652921b16ac92247a18aee27723cbc52b17911d1e98993d6877322d4aa141dd894244e43cb87470f4207741dc47f5963605dc4ae46518c7a194432c91c90a5207e48b787f5078a3e8a456d3bd17810e4623d866f115a238a1c7c2e105c6481c07242b985be0aec2d891e720a241e41168067072223bc195408985be414483c838f11de281c15c808891df04740d048eb85c64f821dfc6590cba0efa1f3c3e71121) (ReplayFast.packedGroup 6 0x387402493c70d061c442fd8f290782410470f404981f60b7c9dc40459a5e00940288a4b012a3ec2020ce1b02d6010469780b7076a388c0208d2f016e38641cb8273028e009c6bc80510006292c05c8e210102141402280fb01fe36942498f591c3a224401983c1139501160288b7f110221dc02487ba8083051c0138d7900a2000c52580b91c42025401680251c46141408194cb0d061a2438786c304f251a41ac8dd0804f02e471080ad016202bc6978e191bb20e5c0a380451c45000e00180411af1000e0be80850006020c08b8dd910b6386403e8d2f1c46292c05c8e21004e4f1c3b5868d046a08f411c872f1bfa38543c9904f1c52166c04d84391c3d009e0be80850006020c08b8dd910b601f469780b91c422fd4064849509261e746ee80271c3905f605c84351c41045e03e8d2f004a388c0018a4b0172388428294cb02061a14344868d0d1e1b0c39794691ba2045c21883e0822f292c05c8e21012a020402f846f087228f203ec07d1c3a02dc70c8003149602e471083c508264cfc713855f0bea1844023407d815a35e402880b51bb202dc70c8e23000602e47108095044210c470f83c71f16508482084af1ba204b40a1807d022e030c0628301092a369203ec43b0066141435a86b30d5a1cbc03e86bd28a20a6c0be42218172388421d80b51bb2388c0018a4b1ffe1cac3948f7f0e421a3c110800907b908860568d79016a376404a808100be0884095812d095e0186a718dd0804f38646fe80270d220182204cdd107c346ac70f4221812a020402f841d1479000e05c8e211c4a000c0d3c4fb1c45026e52580b91c420254713943f0bea433a001ce25000638740208d7907c2376405a804b1492387a025c04b0176386405a8d2f00a200cc05c8e21087a292c04a8085010210242cb8e15078e09bc214858501361b5c7bd86d90d0e1a548a993c7029e369407d8dd1019e183204dc23904de00cc11081a7113a0fd404d814f02a637440678da487c3014401980b91c4210f4525809502920f843ea8f81063634bc05b8e190bea389a1f0c04b0172388421e83e11a5e02dc70c827304de386c70a88950e521c842048e1f078610c486a855c88130f1c6d343e18172388421e8a4b012a0c6c395843508dd0c6e0128a4b0d0e1022025c0330172388421e8a4b012a38a40258e190176376418d8e1f078610c42378ef70e561ca41f08721083d0c6e714804b1c3202dc05d8dd90066292c05c8e21063616fc354872b0e4e0f840d285cf09c116fe0258e19017637640a480b91c4210f404285bf0b860f8439f84df095e455a1f0ca4b07973dfc1f0431b9a5e00946ec8051017238845258d4d0d061022025c051006602e4710843d1496025404082750be637cc3ea872b0e4e3764343870f203a1e6c05a802702a6386c6e88d2f149236949e38e1f019e03ec07c831b1dd62272020c0b1015a0862013cd2f004e37f2001ce250006010470f83cb009635e40588a468097389400180411c3e0f2c0258d2f016e291e70c827504de291c714404b8172388421e8a4d1c3202ec0254a4d9496225439583f58d0e50fa025c0411c3e01ec05c8e21087a0fd434181a500950fd66ec802514961022020c0b91c4210f452580410e561ca4343868f07ea386405880bb016e35e46ec8d2f004a1026a658e2287eb292c05c8e2104e609d41378e1b1c5238542048d79086201846fe81b5287e0fd4697455d86ae37421fac085078a104c01183f51dea15743b244099c2a292c05c8e21015a02bc6978e270142102407d94eb1bfa094c9ca4041949602e4710809508de10c46bc80b1149a3862001c0b91c42389421e80431af202b405880af1c3222546978dd9017238845258095146200b439587270d0e35340018040912b292c05c8a4d1c41010e05c8e211c4a10f4525809500a2010c6d2802f02a62252025ced5095e1372021c0b91c42389421e8a4b012a0214041804b1bb202d47e38d2f1c320094021868d14a31cbc526d4b71c4d292669780250172388421e8a4b1f39012e712814900a202e4710843d1496025402588958e1e4afc39384af08de10c4524404b82d6292c05c802d1a5e012c2898894949702e47108e23080b10147134a3d947a387a524ced51c3d291e6d38e149483388c205c40b1c4d28f6095812d1ba2032c6874a338ed6018411a82391bfa0a3470a40b9817202fc10c4a318206388a4e2cf5929d523be2b783b291c3071c6ae47978c6e0de42de91d48c2716ec47088a88b8f178c73a433b82420cea284c0f3039111f60e3866688d3071c1b6c29f24f90c96448832486430c841b6433b8f5e41b2190cbd1055b3244263907f197502ce28480b306420ab48b98cd7044a0dbc1af812106750c862848cff0166184c2f185c70102023c08c847d19ae324424484690166142408c8f83045a0c84753847d19ae2f3468194c91c6639fc1818dcb02ce41b474d84d31975184e2d69051045a189c5e445c78b8e02cc66b84c519760484802906d09da024a2e3c50922ee02ca284ccff01660c845e683770712340c31a850919d6171c67d90a50f4a1d9c309821d2892146ca2d4613a42a02ca2e3c5b3045a1e5a284c3890166171c2d6822d1792189c77e88ef01660dbc28445c799fe340c1908bcd0c6a0ddc67d950f214a1e943b3858919221064267841b14fa))) (q (q (ReplayFast.packedGroup 6 0x12445f87848093000c6ec802f1c42020c6978bf51ed2190c01a800101f605640648049027a143c28588bf092e54543e48ee88093066c0d980e4806b000c6ec80831a5e2fd47b4802f1c42000404a8475244200bc71080031bb202542858e2509e6026c70c80831a5e2fd47b480c902b200d46bc8097005a03ec70d950b226609cc0244095800203ec0018dd9005e388401a8d79010634bc5fa8159013638640588f690c860252058c3f7012e17b423d84770346461c1ca86710cbe0edc2ff88510551026e0418d2f000637645fa8159005e388407d8001013611ec304860b033a3afc0d1409b800637640178e210136142c38a4049809212fc76a8dd10886387a04dc0031bb2020c6978bf51ed2190c0178e21012b22fc5024083805e388407d8ec680c7116470f402f805e00d60018fdf1bb100ce09d8d3503663c1a017c063005e2fd4697402f80063764017815d1c4a055c6e8808f1af203ec000804f07ee104c70e84bf22ae387c2188f76805f018c6d280331af2000c6ec80351c462fd4697810b1c4e0fdc209802f1c360a141d38392805f3874013802f013a01440a880831c4a22e47148be307965332041ce1d013a014427d8083218a387c042c4311db5020e7148be30bde174a01ac0fb0002000c6ec831d074e066c09582ff1b4a00d40778dd080c7018c01980031bb2056407d93b901f2007c000808305b636d40cd4083874e434a03dcd2f004a11841e483c7078a4ccc70f8e1d07fa51e47834063806635e40018dd901f6000471380f300be00841e483c7078a4ccc70f8e1d1e0e10c41fd8655240e30ba02fc8eb0c8605640118325050a0e9c0cd80350382401a025c3c7078a387c3898e1c808b125c1808f8a806738646bc809d00a2000c6ec80fb0002037410c8e27260a084c2fa84131c3a00cc21d80451b4a012c072801d01960f5c6e881e3029608d492c82a71c2a09cc12a8e1b02b6347a025c0031bb2104c70e843b0066389c2fa8d79026637440a592591c2a06d40fa404581f6000c6ec80dd0432000498282130087104c7838725080607d2020cd2f0053101c7114027887e10f471488b91c49000e0228e2701f6000c9dc80f30c86057c0678a311a5e000432a80dd009e443c190841317c60e3c24b882f2a15000e5188d2f01f6000406480dd009e03942098003202648dc1e88e2701e608ec1928321105e2f8a001c0fb146234bc000804f01ba032407284132266125c7ae86251b7d000604080030c4a012c0008d79015a00a4095802701f6271416b89b8804f00046bc80ad1a5e02c470c80271c4a012c6ec80b91c42292c04a804300823852021c02d029210f4aa686871f4d01060008d79015a34bc01680b11c32009c712804b1bb2052405c8e2109fe10f400186270c4a0254abb83531ba2386c0298397281d00a60008d79016238640138e250096376405c8e2109fe10f4525802914a21b12014c0011af201040588e19015a009c712804b1bb2052405c8e2109fe000c04a808124a205ec1cb80fb1c360c5c4e24001804e38940258dd90172388427f843d14960254028817d08de1ca4393872d0d1e1b0c021925100be000401480251a9a37f4697820b1c320a5c0314043809637640218081025604b4030404b8086009c71290611ba2053c0018081010602144218d7900a202d469780250176386405c8e21004e389421e8a4b17d609cc1378e1b06a63852021c027095e12fc05c8e21004e389421e800301020d5470d835905be055470a80431af202b405880af1a5e38646ec8f6709fe0e5c3618a7101f62712021c00306aa386c1ac8e15004e38940aa80b91c4210f404a80431c3202ec05b8dd91a5e00b418d94be8087000c021812b06b2385402a83551c3609e40138e2502aa02e47108095009634bc05a8dd909fe045c1cb817f01f609ea025c0b91c42009c712843d14960094a624043817238840138e25034e026c6ec80b501a235e40138e25029a01ec0218a491c3a012c70f414d8172388452580271c4a10f40688d790136376405a8d2f09ba0fd439f409b817238840138e25087a000c04a808109fe05240a68e1b0136369426e87450d8a05ec07f8e22829b009c71280b91c4203446bc811724a20e5c70c80b71a5e0eac7114117804e38940a480b91c4213fc028843d1496025435e86c5034a1cbc26f86a908de19842f684311c52431c70f859b04f2010c38780331c39034605c8e21004e389421e8003012a020405680b1015e34bc70c8dd9005a13fc020809b1c360ed41cb827324a21af480e85131109026e0688149062e03e426e80fb0e8a1b140bd4041817238840138e25015e376427f80ad012a3694a7593830d821a1c020404980922fd2022ce2301fe3692013c0b91c42009c21d8e1d078a220c00140419a5e292c7d340279c46009c00180451a5e01040818bf51bb20c5c7b4404580061894022849d078a220a022c0030c4a0c5c0688493020e20e2020c027149602e47108d2f0082376428280451b4a124c70e8f550e7212aa022c0411bb2292c0228ef100fb1a247d34045808a000a020c003149602140408083108635e49e386830d4201046d28045a85a0d546e8404180060c5c068901303263842013c003149602e471080850106386c0138d790082376405a885b1a5e38641398045029a05446e88da50926) (ReplayFast.packedGroup 6 0x389a021c461078a13cc0008e27296e3864143809314262c9c6ed8216808310f42718e24804f000c7118407278e1a3439786890d861a143478097001e0014279846f087a10fc21c8e251c52387c7738a331ba23864a3480271bb100b60078001008a03246d280cb1ba2000c01683f7082634bc9e386830d4250b2016c0c91b4a032c6e8814b0186388c00284f3000603b43528ef10d821a24a348dd9021634bc20593c680530004035800f801e35e409d8dd9026e37440a1812b000a00040148043005a287c697402d9c3a13cc001809f02f61b043618687005a37f4a1a84011c4500b6364825b04a6097c70c8e1512963d9a014ce21005238740078d790276376409b8dd10286001427980030256029c0bd86c10e6e388c1fc84aa80530004014808f1a5d00a60078d790276376409b8dd102860014279800302563884053817b0d821a1c7d380291c41003e002812b09e6003c697802d1bb201047108029012e000c9e3804b0d123894361888c808301046e8802d1bb2003c69780051c46025c09584f3000600040218e1d08024f1c34286890d1e1b0c0bd83ab028e389470d84511a2e209470a805d1c31010e208844f1ee645742434041805a37640078d2f000a13cc00194690d821a1c52093c6805b003c69780250256001400181331ba2010c6d28f6920fa00b4710807b0082016c2188e1f085a508441b404180823882016c097005a13cc001850b1d8a38947118e1f005e110c70e826d089e20fa021c0030296010c2858e25285a1a8c3579429095e12dc7628e1e808704547108d2f00061a0c01493c6801f04ac00280030002388c03e80831c4201646ec818b0266042c6e883f70826389c70e843b008636940a580c5001e3bcca63826d0e262f8c031883e808703740858f6900860f4402f821280b3020c710800500fa00047118059025613cc001816b0a261464916865b0cde04fc0658163011e38741fc843b002636940838f591202389c46e80f301360ab2009c1452706004c35e408f8826037c027408381be3b1a03ec09d013238846ec818b1d8d016e9e38097202d004e38886a107ba004c076404b814e000c9e386850d121a3c36190d728d21022022c06b1af100ce16794031e59001600180951c42388c02d80331b4a10140228d2f014600144c480e101be04445928a3902d612ac39a87390d421a24a1693c7286a3c7c0984005800a38741e280951c42011469780a31c46016c0198da5080a000c000850509f63764712845b02ba4cfc77a804b1ba250b47788689278e50d46bc8dfd02760f7c45d819c8097032c4364045812a3884711805b000a3874202810b1bb21414000804f01be035c1e28e27008a082c0258e290bde011c3c38c4901e604243338c4080970f1422e8fb31dea21b2022ce271c42386410985f529c2011c77a845d0c2100ce71180951c42101471180951c42016c0028e1d0926389427d80031312041c6978e23012a388420380051c3a016c00184931c4a13ec4c484ab020a1ce403e8dd8800b016c71180951c42000c00083db07f2001406480830a0a13ec6ec8e250216057401981051ed212546978d79033a0094017812b0096387c4488044800b023c71180951c420fe41ed805b0002369424c849d09a2190c0028d2f0216013c6ec80e10a0a3dbc5928c4b170e0dfc1678a3a800b000c7aa80051de23764a1690611ba1023e71180951c420fe421d83db00b6000c000808f1b4a126427784ed012609b47b78dd9021634bc0518693234e05446e88e1b02660e247f3408f80b6388c04a8e210002020c28284fb1bb23894085815d006604147b484ed1af2068c03d8093071a0c92041ce23012a38841fc805b0006262425581070e723d54697405b87ee388c04a8e210006000402d80df00d635e479583e51176020c39c8689278e104c6974083800612ac25684fb002e0f7c712405b812a0f441eb8e2707ee388c710800300021954041805b1c3a105c21d80dd01ca3c1406180cb1b4a1264a868dd10142052c05894c71c3e2f8c04d8a271f16048c46b405b800201ac6bc83f70006104c1f68d2f01424f1c21886891c3e1ce490b84ad095603cc084850509f6016c6ec8e2506d216b476740838caa02541eb8e271c4638840018083082e4d641f480a1011e387c2188d791fbe376428289b5136e15c44de408f8caa000476a92171a9e389c710800304324f4c76b955f1c51020e06d8655012a0f441eb8e2707ee388c71080030002104c46e8e1d014202c470f808f0236020c214809327a6026c21789cc8107389c2118459009a020ca648e28811f109c2168a27011e37c47ac84988163000c79484310e2e35e439c8fdf095614146ec40a19336268c2b8899c8137026ca3689c6813715c417e409580023fc404a83f7082a0f44713809b1d8a4eac226848901420ea40a08d2f1c4641046e8815d02ce37646d2809f18c502862f685851c3a000404988d704da38a45f184490e31026e04a84151a5e0fdc0008ff11c3a388c70f809b1c4a114424480031e5200bc38d8d790d1a3a2c050900f1c31026e1e1800323fa00bc6ec8fdf1af102560008ff126e225fc24184851236114c77080839c4e1e1c2b38be3009a0c82024c1071d8d00be200802e806b50b46e8402f9f6e4f1a001c0031bb200bc71080831a5e2fd47b48643006a)) (q (ReplayFast.packedGroup 6 0x12a02dc059281a258202cc05b2342016202dc64505ce03644b2804b007901664b2895b00b2191401e804b007201662bd8645109201143398965007a16ec1b7832f14c501164b2804512c5010e424851f12c6278c90f878f0f1a1d9c7588965007a1714021403d92c600f44a982e724ba258c01e80b512a500f64b1839500b601642bd857112c200f44af40599276258c31687b70f6a3e5c02c87950f32257c33e870d12ae133c265892313b6258414f93670b82170c9cf90db1a1a0df423540599a36258a025c96312a6012c02c895f0ae23e4c0e481c709a2005c836892c80b308b44b194d728ce25842db857b00b102d601c82e6813f408404f83d712a9027e05a87950cfa027a05ac5811f2e259204fc95708ce160444485fd016a254c04f8849124e259205ac29f03be24ea04fc90d114502361ea809f0b5e023426192a703ed02361e3808d016a4d7c91191b881df226491080d8807f37d46ac8d9b007e371a06bc26913a9033e06e8b2e813f027c04691988187375c1178de8813f027c04688e2813f16bc95380b50cde13ac274915d1266027404f908f0c1e120404985dd018626ec09493ce81873f4c8ae84b50b5e02d48de80d8813f13a42758d12811b16bc337808d0a163452046d1f3013e023469985af23e6027c04684790cde2134307409f8b5e3b4a046cd63016a16bc337851108f25474061809f031602349539507013a4a0472891e124c9023604f8197031602d433785112a3a023405cc0d90969027e2d791bd017219bc2888d6308f202d42d793c925c2498c04f8e511e1a0d8a061c66f0a2211e423d8d63011a02e405a85af05ee0ebc061834b254e541c8ae809d24c6394494040c3816a19bc288951d075e023405a833501b2030a046c5af01ae02d43378fe1019e3c042858139100e183c0468333279254a206bc5af0cde034668a91f2819f19bc311864e817316bc337908d01ba02e2062c63323a902e606280b90b5e19bc68a40c5a3e602e605a850b2a3a02e40c580c5030a538a062c0b501722224061850b0409030e0c584b48173031406180b9017602d42d7847b08f21534313852f22ba498c4268e5122cd031633794570b5e02e406180bb26a202d4046819b07224572061c2c5017319bc05c80c3211e3b1c10d40c38cde0ebc88c40b98b5e19bc307935109b602d42d7915d041e02340cd40b5816a02e474285d70c0e344c27591f2817302d44b6866f22ae11e42eb9456816b14ac3378f91017202d48ab852b0b5e355483e812506a20caa05cc66f1d0a02d495688d6816f0e2c8ba40b58cde4c7a058c9db002d02865f18e98813f06d404ec23325d2402204dc5bb0b1210649bd40978b7606aa04ac5df2669023e29590f703b2522c212802281072cf40308ca880c7190c06f838f01b6450c180884880c3020c5b0806300c2037c45a810880c3018c0418b6116ea18b40428c3900c225842538047071e3c2a042c97d1091020e031807d911214a431f83d5000d01ce01c884880c72d9c57c907d0196346c5b0888907aa3e8a030cb3d101a2d2c030807301e62dd40318377262601f425f84d11cce117c231955280fb2dd479d878d1d621e3c3b38061111220345a58b3d16ce01f42db8d1109a241b4aa9407d80fa3a1425e9349109101f620c84bb2482212481581b50396554a031c07316ea20345a5806111120dcc28485b709a212f403e845f084a018c815407d80c201cc5ba90b306e501ce5ba880d16960184444807300f7152ca184073961e2c7c06c8eb306f216ac29585b71e8e16848e984d100c706d4912802280c320345a58b6100c22c3c0398109163e3ab43c68eb1086e2dd2030cb6116ea03cc918851b0a3a27cc5b3405f8b764c3a02ec0cb026e039202dc3950089012e1bb8379009501664b186fd0b0e0ddc025c71d12a1011606c8849009a18b47cb878f0f1a1d9c758804521ca2572024c751058d0116022931312bd0116424927b2482134420c84b3097a2562021d4370b1601061bb89f8807b14c419f803d27e2230c4ae403d867e19141a585310baa27c44ad921912aa128473780f3009a25444b28aff12a6535c4c190d913e2404201ac62f13a6156a017cb1d102100b61bc91d48053492c3778705059e1bb437b8621190249f43c493871e2644ac13e829d02a6112c27c92be804b0da4375401383ae24d2007c669223d000e847820b27e10006711800f0006009470e80011c4240f46bc80291c3e004c0178d2e802700b40128e1d0052387c220800f0002388481e8d79000a13cc00184150092042c6d28dd90132004c0969029093213ac030402d804a387471183ff1c4d00a60008e21004a387471180291a5e10040008e21005234bc007903d1af2000c9e386890e72388c00284f3000612aa014c3c72756105476392a901ae3e8c6ae4001804a387471183f90876003c00284f3000200a41e38e1f00d635e404e80848053387471183f908c20014279800309561cd43888f291c3e009c2718a26804f1c9428940259c46003c00284f3000600040128d2f0826013c08581071b4a009c7108513080a12ac39a92a509c61a84a718034804b0094710802788223b2431f844f00023dcc6e08486804b00a46bc8025007a00b4711800509e6000c20393c70d1a1cbc01384311c3e115476a80411f5a17b40218e290bde) (q (ReplayFast.packedGroup 6 0xb7c0ac836b05d2222450581d71e22047447941599f9222240eb87b1119220620abcbe9053e2b0a0a7c6670cf505360a1814d008e02347ba414d9706050ca4e814f02ae131c5c29299029a4ea421986251e2d055e1748d5d280a075c32b414fa93a053c5c8804d170616ac26384cb170a11b45c3414f9726053c5c88f9711121e3c0a8c1c70ad5053e5c18a0d172617b40a78d6d068a2e2c2de8a170b8d053e5c98b8301b6053454e85ed16f2132c5c3866b098e2e142cc8e0b171654542de84d126ce12348eb414d920a516a0a5c0f31f2d050e613955682830afc9fc84532505045609c8b5900820454505812516a104e6020808516ae282408a41178c5e20ea042c041022a045c5ac808505ce2d440ef82b0810b0214424804114da045208bc085109204548918040810b010404281171e822d6208bc13916a2021408b8040827304548338b53010a010408a92151e82087486f8b58810b010408a808516a204e45ac9067242a0af45a94139822a02145a88041026b0adc90a81df28250216584804105ce2d645ad80410cda021408a8235107a21047f280f916a5021629e85ed008226446b68b5280830104424813516a204e40428b0882732d6c9608041109204b45ab813516a22c64944936b0f4a1d9c04d4041a51204540208b53027204540968b57166a0504592878b0afa050c0a5937f038e3cba0a5c115052a479a0a1c12d022a16b47608675022a0504592812d16ae15f40208b530c72050c99085310b5a18a448592c505c6109487e82fa82872d6c0968b57166a1e2c08a804116a62c64584863506f206dca7f4141822a16b40208b530a62050431c9035240e008411585a50676109a0a0c1150b5a3b0409686748273419c5a8412d825a2d446279288825b04e45ac8041025a2d4a09ac04116a6419c08a4041808204d40798b59022a497c5ab89910aee05045928db725122cd494c8b42826b2c240208b19022a04ec5ac8143132216c409a414382762d645ad8115027a050c5ab87630f520d320a1c13b16b20454a02903128b62124313813d16ae15dc9958b25043a0f4c77e811d251104f60ef8e4c827704542ba804d0ae22d5c116923316a101062a78b1916b604f45ac8e630f1a3ac40208b0923e23a3c2db84d1022a03642d6822d2a9244a45a88c0d021241b41b34041822a153c09e8b591cc61e64386878f0ece2d6c58c8041109204ec1b985b7022a0b7caa48b5109ea3e4a020c5250b8a162c02086fc8283501408a413d96b604e45ab8b19246e2c241a687a50ea204f459283d71c5e2d4209ec7a90cfa277459a413b940e045209cc669022a2cd4619928a80c718dc2de8062822b2d6c0918b5702722c6444f811516a604ec3cb8b088277006c91b8b588273006c8558b588247006c5ac81230b5204d6334915525190456091853100362d6409a812f022a4864592412f8c7219a4a5585a90405045608a8b1916b604d4091812f20a62c241bc8b5116ae15f4549938108ce2cd209ac1150246175444f85b716322d6c00d8b59246e4c1c584412f80362d640978f3d16ad04be091801b16b235742d5811516322d6c2988a93053e4a9c0978651161218d409a85b7005904d629885690dfd04be31c81ff066e159458485b7260d045600d8d6d16b1018e1bc873a807719243c787950dba19f4752803b26cd006e00d8b5316b6018c5ab9289022a47aa031d28900c619c40928b510b5e3afa092c11705cd018e00d8b530c5e049407986490f1e1d446278b5100c6551c5924063824a313c5a88b5301e618bc324878f0ea2018a092cb1916b62c241bc8b53189e2d442b881c9022b1344836932080372a4c00d8b51022a2c2408482e70c622c645ad8379273e276c5ab4115822a0492096c9db25110456079801b16a2191419f8b57022a227c5ad87ad025316dc829412580362d440428848824710cc944401b803601344248b5b166a4a241eb915d046e1c7a00dd28d166a2d6c3168123205616dc1eb8b2522ba08dc00d8b568247048c2958b5b09362d5c1eb8b350c5a2c943c5823723d209345a983db0c7e45aa091cb350a5616ac5ad862d1fee167c24d85b716ae0f5c59282370035045e3228b5901e62cd45ad8f970f1e1d442678a0106e22d64079806301be2c947a6954729a221245a981c71b7a045419781f90b5a45e208acb590a7a03cc17f811516a619045ad8f970f1e1d447f48017065e07e4000853f0a4607ac369871b01e63e5c3c7875116ae14fc2908b350f2a19f43168063164a08dc3c59121049a17041f1411596a2346c5ac4085a46e2d64042862d16b502162c28084822304440e6829f04920bc43778705025e3432088c1cd25fd02be15b8d2306de3d0491e90b923ee4c441c3832f045253a41db83b5232e19cc057813502ae06742f192f5002e120c2f094c91cd5023e04788ce820f19d401b41058026222207cce2f0ea21dec3a78eb10b7a43e4a7e91d7069a50742fc409f8b7a15d43d6405b8aae367a02cc5750af2011a025c1c7002d011606e803c80871c042fb403d808625840228963007a027c4ae40459fa64b4a021c9570086132c4ad808d0cde257401e8e0d12c5010e79e8963007a0f5c4ae403d8c8a00f4022803d0c8a278c021895f1092147c02c896112ca21c40e38242807b1914025803d12c9012e4b2805b0c8a) (ReplayFast.packedGroup 6 0x333c5d98ccb059e15d437241939bee35945cc413581ba0f44070863b0dce196409a801d285e074c0e08cc3026e03d209ac36907a242ac373863b0cb20f5c44b80230682033406587650f5e0782086c02101ef16b429c80f681c303842d683d101be0da445d822b03a6278207bc22b0441038607083d106d21adc97a40f58046220ca2e40e181ea03dc070816507a2037c07883691176220c114892513c219640868f07038638448689516821b471c24c81c509da53640de40f581ea03de0e992f481eb03d497a83e907a2220c2099217003a08a477e91b7296228da07ad21707a205a425e88a081e308f410b82df037203c43218eeb0c0a3f1407a891681e303c407b8197127103de1dc80f1847a08cc1e880db004607c411e80f1226652bc1f48413146d03c611e82df0c8603c4193849d02d20fa42099003062103c611e823307a2036c01182490c86070424980f7042e3e2c0dc80f105be064cab7937b021a178c1bb8313200613a409a80f317c60c8209ac4d1026a072495c4249847a482411942438f1e1d44793423d837242ba11cc64326f108ce06e8160837f070466141b985be53ec0c240f185be190c0dc80f106720c8c7a98e0483730cdc16f86430f3a451c1b480dd02c2036c8558fe3004619640dc81c1037e0c941318cc327fa0a1402e80f7200d05860b080e483c314ec0f085a6842f0b7c10b422f8c06120a110c5a12a6e169210bd1470342036c0b0c0f50196088483e821701ba0f5c7e9801d1f8a05840f1897082c3190c1eb89a1019641f4171836902c1088610b80f50c8600747e280cb05c6007c11080dd07ae078c83c81e08443005c91b929c842f083c06e87e1262648e2109c3cd001d040e5c689bf0205083e00e801f1175082631f9496840b22641ae41039a3a040c6d1420384d6293c13041fd8ade15cc02341f781ba04520f5c01d01b6033415541d58a6a15ec15941ab909201348864135864228548cf874f1d6207f42638cc50daa3322088c0dd0695043e30d804581e61922014c63100333c743c8924908fa1922007c019008e003c4c78029028635740eb808d01f100a6022802912f2003c4c78019008e16a484a8371130901160d5893f005225e40d9803d132a264c088908a80530374087804513262654007898f0032011c3e087bd007a06ac49f812f131a14740148134835700640238045132619a4007898f0b52418a09ad25f12cd043e00c8047001e263c0e380dd007a073409a4045803204440878045132a071c023800f131e422c09ad385127d044600c804701e615c408489db1319043e06e913b007900660228019132617b408781430af626547cb87990e1a4bdc49f8be52276071c00c8993001e263c05a82df13be25e2087c0191326226c29e80191326043c7c3814c821f265400c899301e6259c0878a0b127e003c4c785ab06da452c4bc410f801e263c2d5852b0a7a26540a6945b254e24fc07c867306da25e207cd3e3206d006607c80191e82259a00cc99505fe03e4336800f131e0d146b6898d021e24fc2d6813506de0adc00c8142821f03e46b6898d036600f4167800f131e54440a185ab214d03e64bc810f132a0de406e803d0f821ef4088814325e606ac4c6856f01f106ae4bc80dd007a043c4ca83790222050c979893f03560a54007898f036b4cd48e58d228357003c4c786350f2e00b40db898c8223003c4c79405127e11a46ae410f821e24fc06e803d12ce0b7c4ca863d001e263c0a68337039a0be44c685312509043e1b4800f131e16b48fa949e801f265406e803d03aa25e4088853d029a003c1018046801f003c088853d01ba00f40a681d512f206d433485af021e16dc2e2860f131a08249a8410f8b5e18d41678c8123e200b40e387a7052a1beca79810e801f044429e80dd007a05340ea8979036a06ac023800f1e7e263431185c5237e4fc20d5c2cf06f216ec933816d068e3202088c1b50b0a050c4ca811103d60e546b68a09209226344f7804706ee18cc2b781aa83d7265406e803d036a25e40fb80470406259c19b81eb0c661cf44c641eb836a037401e899512f207dc023820312ce0cdc0f58929099a194c4c441eb836a037401e899512f207dc023820312ce0cdc0f583770d7e261c78094e483d7037401e8995028625e40f581f7008e080c4b385bb038e04440da91d5220a0a5410e8c190efd080e0fa936a83ef26544bc80dd007a04440da925f0fb2259c2db91f103eb46ec3d241eb81ba00f493481428223050c28f899501ba00f40da85850f821ef449f81cd03aa25e4014896724be0cdc02381111252194c21941d5a15606d60da80448397071c05741b5836a011c0e5808d293d072e4c28585132601340a189951f2e147c4f1887128be1e540e3893f06ea16c415d832d27f617144c641b58b0a264c02681b50286512c4ca41b5930a16144c9804d0a7a26547cb85bb034a1e543c686fd052a19f475883770c2626248b9897926d605320d3c5a9072104be2ea812e834b16141f541a380721b8a0cdc57b0bed065e19a8532832700743ba418b81062dca0c2c3d727ad05fe3398e7a82fb16a417a417b86ea07520b3c3792385057e33594ce82b31b74815821d1d49053e318927d06f2071c0a7414d829a050c91b900102b1056e1b591071e1d05660ac815b185e131c85f8c3c82b7))))) (q (q (q (ReplayFast.packedGroup 6 0x2b2429e84c5158e30541ec40f58172278c173853d01af48e47f6889d019b08b42d686d10a02468c2d140c186d6030205cc0cd0212008406f800501c6433405c8d1b15ee2a9c4a48a35152d03361738109004200148668d1b156502fe16c825c8173008468d8ae48043008494980211a3602e405f93a481833054090821111060d8205fc0b913b6037405f80c128be193432484a5128903064ed853d01e615fc32340bf81ba00843c786ef017e03cc2bd8b7524962f6205fc0dd004225ca05ccd1b004233644ed8ce30af6517c0fb40219a360084173832f017223dc071812502961e3475887950cfa03cc31684cb167219044ed81f90106000426a8613109214c431483e7046e3bfc99781dd21b6093426b82990542302a010c0210173042447b8976804308d429e843301ba02fc0108537182a481c95880c113b61f742bf80b881834c849378946817f08d4219836b01b6220c1088241034237c40d48c0d27660a4c6e240b9a1164c82059c2c50ce203ec1b2906924d60e2c05980b910aa2dbc30b861108660674a2c91590432086c0f981e281730d94935838b20d202f44eb819c81670d94935838b0712224c07d82c50c220d94935838b071202cc4fa85db02fd02ce1b28a57009e0b14308836514ae49ac1c593110ce20a3c2ed82b4814713343ef4087829a2cba01fc369000a00dc1ea803f2916021a04cc3f3182d021e2d9833d0842008a01fc0f100ba4a5400280b8806f001402e80f107b24aa41e48037007e40a425a403780ba0f641e492a9006d00fe87b80d8806f001407890f708c9001601f80db004a0da400280df00ba03c4043900501ea037c01b80db07aa0f1441c86250c7e2894102849909d21144059408786d203d41e288390c4a36fc0b290a2807f0da402e80df000a00dc07180db004a03c42838d290222021c06c803f01ea0f1441c8a290c4a4dc485140878342033407a403f801e2fa46348c49172228d459740378216013c056813e804b037c078863b29f20f1406d80f5000b037c07893b901b604dc002863b093a0f1405180231bba19640df4005800a036c61180f1254618fc06f94971105001601f80050266037c07893b900ba009401b8d4118de003c7448ee906d212640e78daf017e1144a0b8ed0806f04dc06d85b307aa4f8c19e82291985009601f8037000a04cc09b80df01e201741b48087004a07649f140878bc64ee46a08c6f010e0ed406c83f0810f0ddc1ab820304ce071c1df80d9111500fe01b8005026604dc06d80df01e24ee4095805d02220adc825809909e64a54043947122e64eac1aa8461294a13444a08d41007e040c4e182e701ad026606f80f1022204dc02e904b056e001406d8099126e098424181ff041a3d6c1e280b3839e02ca04cc0df01e2044409b805d056e0014099836906ae0eec32c9197041a046411280990126120c060409981be03c4088813700ba412c8cb81ff01b6376c7ad820d000a0fbc51680b2806f001409b8369006e03dc33a80990762479a07bc22d01e234e406d81a10b5a16945da88652346513204cc0db034216b406f80f12772017404c85a51a62464a04cc369006e001433a813306ae4162002c2bb0b62038c09b836904ce3b0433780051a6208b495040058b6204dc1b4819304ce50340788ec100ba08d411680df0cd20444337835701b6008c099813727720d649d19513000a02648ac93048133036408885ed013203f46dd8deb060603da07ec0d9064204442a98de90222395c07bcb8112ea05dc5dd4099806236c46c48e531c7a378472c814500a202641388445054d038695a8cce8167050c02387dd18d2286c2f08733016503361e390f681470da402e90991c19017607880e11e1603c409a80a301ee0b9c02e80cd1a724a72066c0dd01c2017407280cb01e204d405180f705ce489c25a405d826a03c405180f705ce033496480a3240e065415b805c81ef028c1e880fd020e481c07b819583a6089a083c3d7014603f469c929681fb028c15b810701fa04d41eb805d032a4b0a02ec0db014603741e880e106d2489c453805d0266064c32c8e0106ae24da0cac3d701e2437402680fd048619220c9cfa104d5041e1eb929701fb0f5c05183d1073e0654066c0a30ce64ab41e880e10662021c06d82b71bb6481c76381ef0429028e09a83d701e2033405180fd032603640be8a1481470da40668d29026a038407881110146041c0c9c3690b5a34a406e83d101c2036c0d092070456558407b85a508b23b5c83e805d0f45028e27983f701b227fca6485e3064212a439a87370e221cac0be92b31cca3ca47308411082639d47358d4b0ade028c21c847282fb40a427193ab242e009a083c0dd01c20394065907d01e2042425a40fd819a037407080e5019641f41eb8194819b04d41eb80fd019a4a5c1eb80dd06d20f4407080f1240e036c08380d902fa046c07b410796c6304c4e38bc519a228d467c40cd826a03f408392c901ba0da407080f10326411407291fb09de0334851419386d2481c06d811b217e05f62d8822b2ac205f43008d46820f0da42d880f102120364903822b2ac2176408686011a8e353a07ec13501e20da407e810701b103f607e813501ba03c41b48321103e239471792c9253a1d5c08d86f505da0b348d240fd826a0f5c06e80f101fa43fc0c984cb21ba) (ReplayFast.packedGroup 6 0x16bc75f806b1b3636440ed824a80e7024c3c7876701a203dc0c381a101ba1d9c02b8055281a01cc1b28dbd116e23e42c6858f099e16dc29287f30fee4dec9d492170ac501ce3b386dd00ce014402a82e7209a035c7168072837f21ac92488448343019c0c9931105cd064e46684c7116d061e03388ff016a462207bc0dd0f1e1d9c37780f7292a019c42781a110dd03de01c9311109e243c07a81c700ae015490682ea81a3024c068878f01ee061c03382e7032623e469c88df099622da0d0c89b2491064e0338a0b01ed061e1b7806705ce1d9c02b805520ee241c84c8673034103de03382e70f1e1d9c02b805501ee41dc48380671112071c3b3805500ae41dc41486dd0263014402a824681ef019c17380f71096204c2659431103503de09880dd01ed04c63c786dd00aa014412381c700ce0b9c37788891e5a21aa07bc06705ce1e3c36e805100aa21142b680f59112019a068c0670f1e1d9c04980f301a2413407a945f01ba01ca07ac0930f1e1d440688767209a035c07a806701e600e442481cb227503d603380f305ae0ca40e390b10a82061c3fb40d780ce02d441040d18f1e035c07a80d706ca00e4068884b01ee3b3447440f780722872057c1df015d03463c786dd00ce014402a80d081eb1d9c033805521be0b0485987f681af00e447c80f5120d024e0e2809301ae202c03380f300a20154a2f888701ee1e3c36e80d081ef024c16f806701e6192431794fb0fed03d6033805700aa40b40a540d781e2024e0e2885900ce014402a8093101606e444380290dbe034644d82468127019c06c80d1110e21f4047809281a3019c06c810910fa0cec049c4c710fd019e06b806701ea0342033c0f700ce024c07ec0dd1009024e03380f701a2024c266881a8127019c06880f70126014c02880fd0f6605bc09886b91e3a3cb4850880881fb547c049406781a2024c02880550326019c07e905d0db63ac42668b6d0fee23d41a6923710cd03f60498067032603f419988ec80cf064c06881bf00ce13343e540678326037403381c3014604520e1c0d102de064c049805300a204c435c8f1d1e5a1334476925f10cd06fe0c980d100a2015482e86e10e12133481f87ca8373014402a934483273f4c049412d80a2015497f905c824b3f5c92440d180ce04b403380f7024a064c3fe808d01a216a473b419380ce014406b87e701ee1f6c02a905d0db61d6436f8f1d0126015c4018f2d20ee1f8c3fc9285212214ac3f940d181ee019c3ed809300a2015404680d11fc21fcc3f487f71c5a07342b9851d0ea61b7a092c067024904de606836681ef03dc09b84cf118d04de07b80671005049609287f08217037442b40f781ee1334085412d81ba1f7a085c067021603de07b85ad0126019c1b491f51cf1040e06e812c81ef019c07b8103024a04dc049806700ae015483b876f0ec61aec3d4936b0326133c3f890a10fc5064e049806700a601443f688b110c23abc3e1816f026104de3fc84cf1179040e1b480fd020622c4a9e88c08207024c033948f099e1ff207ec067024903de03380d70fce03d6267887c812703dc033c103026e024c37087090db61d6406b8103111e019c413805700aa248407a8919053e41dc489922f08c503d608180f501261b6c1b58759011a240c8268d551225024e0818067104e03d406b888f00a2015482e8919011a240c71680fc80cf03d408180d700a6014402a81b902420cec490891300ce35a46b58d2d12323f742dd8d6e80cf040c06b81b90676244c0c987630f5203d44908369111e019c83684d109ca139c747809310e6089494f41b9820604da0c9c10301ea015c02a904d120602340c9891881eb03d4081c0d71fa6040a09ac29f0f2d040e09a8103086606fc31e8337037106fe08184330237048460a836b023636a20dcc2df06d6014c02b81211ba60d842ce862882072d5408141a1834223d2081c135037206fc0e18102838b037441641c386760f3c94281c3099621f20e1c1a100ae015426588bd10c218d41bc9136837f06e402b8055110a23b447a833b079e23a42dd9077250a1d8c43387a923e106e609081359d0204d20d0c4cb118d0676033833b023204741168d23012a04340d088ac832b3f7c4d340d18cd6238c23d80d082cb0dac8fa41458cd6383206bd0ab01ae03de07b880081af059406b81451a72244a0bfc5ad045a095a0a2c165028a0ddc06b805700aa0e1c49088730c6a44dca8d891882cb209c0b2891301ae014402a80dd10a605fc36d86ed048a0a543ff832f1e5a21ca0bfc0d702fe240c046891900ae01543ac8193a0ee24820bfc05100aa1c8a0b2c82701ae014402a890d1206037401c8853268a21ca0a2c0fd01ae45cc15b88271242035c8399173052a015c0288055065e0b144398919059e08fc12281cd0db6240c3ac890d20ee244a09bc8d5098e231209ac8cb098e22c202dc7f700a2015402d81351aee35eca5a85511b01016e3fb813300a201546c294b500b504d602885530aaa36642cd8d828267015c0288d951af90496266810b89961fb2083c4cd1005040e26588c081eb03d447840fd81ba214a06bc0d7215603d207bc4cf118903d626588c481af42ac47840b98a7a02e417389e301ae008405c80f515462ae4318857f0c921e3c37780dd1e5a045207ac4cb021200844f180f50172)) (q (ReplayFast.packedGroup 6 0x4cd4927890680a3000403380190016006c3c786310c9215ec382829f1eae241c03380190036002c000878f01ba014402a905d0dbe18c4324858100520272005c00100361e3c029806700320374415800b10d6501440488751f2e199c0e3812c8017000400d878f00ce451443a400180a6019c000886f0b52002c435803f821200369e480b880170004437801b0f1e019c046886710ea355c1eb885c8003006c3d2878f0e0a1be4029806700320e54322800b00f201d43188ead0c9200fc1bc91f11d1e16dc268800d0a9e154c02b9343060a3a148158ea70002044407d80ed0d561d14895816b09fa137402c84af1d8a144a02cc06701ba04ea006c01b0f1e00640338ead0e0a1be40298585001a002c03c807500ee17443b886a50d9a07a4182820701d9015e033801b0f1e18c432486f9243e154c9a1805a807f019c00d878f007e1fdc90f890700a65014085882900ce006c3c786310c92199c0e3806a807f2474029853129ae440c414810b0372241c046849b020e23d200dc0dd00a6085c029803f038e006c6918067002e014c00c8395067604341b4822d00ae0a1c0d4862710ca43da01fc05300361bbc0338019072a0da401f806910560164175807110d60b34694913b03320752034c6ef007e014c00d85ad00ce4924034810920e22112034c07d003500fe01f86ef00ce052c0228eab10ad006e06e8073003600fc36e805300ce01a40498823103a15ec90f86490fee18c429892b11011024e00c805100aa417442781cd11fd01a636e806880e71b740338889038e0374034c131007e1bbc033880524920bac08788088037024c01f80dd0146019c034802101a222240e386ef0dba006c06b87f70c5e4924022807281af00fc06e80930146006c0338069004203440a8935081a3237c26687f28147014c2d4905b014603443fb9103069e30e2068c08d00a616a4033862f0c9215e41c881428147014c033810905be487c61c87f68127014c2d48c4f279200fc033809311be241c06f93610f9d024e033921f13b61fda038c067017206fa034c81b099a1f6a01fc0dd007e01c436e801900ce014402a8069100a4174427801b2792012c123401b900a019c00d80210146313c422403f80e2014c00c839501ba00fc02080a30676185201fc019072a019c322803e80fb014c00c839506761db2038c0710032019c36e8053072a014402a81511112005c1b5807d1c5a204c68d84c70fee205c2988c1520da220c48593ae80fb1b74029801900a2015440e88b720ba23fc2d493c90996237a039c131101101c602986ef0032019c02c878d1d620e54038833b002e071c175861f059a186c83c9051024e0ddc3f585b7234650dc0798ebd120d01c600c87990e1a1bbc0298071038e277c16682ec80e3014c377806700b20da42d682eb2492187c30d8193236601c445588c1098a416c458407180ce44ec07984c710c5016646781c705d60b3404791ee80af014c00c83950b5a08b4894833b026d014e02b80530f1d015e02b806700320e5402c80d880a7014c0338019072a036402687511a3614fc3fb851b13e5014e0338019072a036402b805305be23e40268071121e023447484c5099a23443fc81210d7e4a646eb83150a8501c6033805711f2222400c839501b224540a5878f0dba014402a905d03be208202bc06700320e5406c80570ed21e440a580450c5e1fdc46384c711b2132c3bb88f480af019c00c839501b201c43fb864100ae01542c7851b14c101c602b80550a4a163a02cc14b12290066049801900e201640d040198032019c039809300e223fc173814b123901c600c807100ce01cc03e8f97123901f606e884f00ce03cc333886f038e077c035882280e30164049806710aa424c50580f500e201340798aff1d8a3b2436487f714ce04ca038c09310aa019c50580f52126015c02880550d9236141468d9a80b70374422401980ce024c039805b008a0b9c02c8019032501ae02880550249006604985ed00ce01cc02d804505ce19242c085750fee0374035804d00a201546ae81c720ce0f5c0a68019101d01ae068884480b7019c316863110ea019c31787f723ee024a02cc067012601ac173805b00e223fc02c807d0fed0166033806b00b601c4437863101260b9c47f80730c920f5c02c407180ce01cc03881170fed01c603380d7012601ac173805b00e618fc0739067111214a47158f5b03fe01c443084cf0fc630549f2407180ce015c02886310c92013460a842500e2362a073c06710d6241c31882cf1f2e01342c085310fba3f1492b819f269e039c26885b703ca46c206bc09300ce01ac173805b01ba01cc422885701ae45c43fb40d780ce1914a0d818a81a3019c322818b0b0202761eb88308033006436f824680d701cc049806701e6192431791f70fed016e02d93110125016e04980d10b5e19c475f806b00ce014402a8a0b10aa4a9c02d80d7013a19dc6c240d780e6019c0498aff03f5016e849885500ce282c2d7804d0cce14ac57f8a6705961b243fb805b02650346033809305ce01ac039814310d618c4068804d0af216a48d487f680d701cc049806701ae03cc0a5899f01ee01ac48340f780ce00841978b6f1051035e039809300ce0b9ca4a886b0c620344026896915fe237c2f28ec30f9d0346324806680d719c402b80510592) (q (ReplayFast.packedGroup 6 0x50c01f9169008e16ac14f814d0f2e499c622859918ad046607c865d0cb201e40a19099007e45a402385ab18562ad414f9267029903e632e803f00f2050c8b480470cb2426456280f9024e04645224127853e00fc2668a0f1896547c007411980f2050c61885ab098e42fc02940f980f20532067c5bd0765021e55c815f259501e629e803f0cb2383203bd0ab007f01dc01f80dd009a021c0a189e3008a1e3c3a8807900ee00fc0438143019e001403b803f010e050c4f1804d28be01143c7875122862afa067c04d10f100fe043803f00ee050c3ee80450f1e1d4416f808f81e60b1a03ac23106b500fe04380770b5200fc0438077011e01d403b80f301ba050c067892b2276071c9c292d0819f54f4897407580ee021c03a808f057253ba03ac14300ea037c007408f808a1e3c07980dd02860084a238075007a037c9e5408780ee023c44483d51f46075c9f18086812f0d3406b408f80ee22240eb80f8810f032c83e87b080ef033c6178f7d010e31a40a190f51486025c5f48119008e023c5618157039a0db45c8836b02420b7c35f836106ee08743e68076811f43d40028a42810f021c61790f51486132c2638c49187a023c8f14087812e046402381570a7a0ba409380770e0a1bbc043412786ee30bc87a8a43012e2fa409386ed1d62131c61e906d0d7e13445c88e8f18d1049e29e82e9010f3cb404340979f923c640d98b2f0232011c8a88b91024e0ddc6348635012e31840fa90a4812f06cc59780971586049c634837722a22e44339890d0286492c3768eb115763cda04bd1511722049c634863506ee19cc1ca8119008e0c340a1812d03fa505404b81c714223182096c23518d218d408c837703662cbc1678047064204b463085bb02da44140d682770cf2087a096c17f0a6255a2093d17305860adc2f381211f110496046823882333e2408c937d1f9104668ae8fc8807f00fc0a1411785ca55ea087c2e7252d043624d87fa821704341b4810b0b664f0c83392330576077c112826b022e103c087411788a205ec81e410f86d20aba086c62728b5042e08582df228e14b43458560821740c40a085b320ce04f491982bb28b6077c75386230a5a294c1b482632046089424f8d272815035e8f88e8f08960de4167870d0dea19fc1cc839b24923c4c052814901ad02ce1a280b2820b02a421e8092816347ac0aa809f0b9209cc150843d02160e0a01ac5bd0ade147417f8045006a47ac04f8f9306e61e54206875d0cfa1b341d685c9087602a405840038b5e1534046820b1362000a02bc62d053e00ec9b68848808b03cc022862f1f2e03c402b8af701ba2daca2f818519d9015e07880f3008a186c30c8f972626015c579853f0eae1bd406e80f105da2a6a02bc10501e63e5c989810d00ae03745e9945f25c504368148a652551041e25384c9098e295406f89a4820b03c40798f97020e043c0824107821a03c4079864d1f2e1284252810f020e46144a780211391043e989810d81e203cc32680450c5e18ac7cb8af719b2008425084a519da31744e888891dd624e2053c147087e029c1c2810b877a024a083c14300422b12082ccd300422bb207ec2df01e2415c0f5894081ef3c743c8810f05d500060008f6c81eb000495f40e780024d9206bc001235903460009152816300047a240a380021a7204ec0011f01024e000869a80fb00043c0407787322fa203ac0750b5201dc3e8407580ee02c407982590f1e1d4406e807500f3450c424407581e6096403a80770cde073400b8c33157e2af455a8ac50f1a3ac43c7876724f6490420d84d1156d01d6079913b00ee19bc07980dd1662052c3c780750b5201f4058807880ef03cc06e81c700ee024c03a878f04b1024e03b81c70cde03cc06e85a900f203cc89d807d81ba418c5464079a8be3a0a03bc0fb01ba276c0b040758ea206ac88694472a7a2afa039c2930c0617a2033c2cf053e3fcc957806680e3138c926406ba5aa2d1a015c5a9005501a65a58adf28be32c2033cfd51d49016e14f831f1655015665084cb18d9014e95c80531992015461f83d7196a03745a780571762166465e8f2d0de61d547178491198e37ec571405780a648dc664405380a6015c65a805507ae30fa02bc05715c60084a2f8055187e01342bd8571198e198c65e405780aa017461f405580ae332406e8055063e192c3c78751169e483c7a581c70c3e222489f8cb480b30cbc97c40579fa64af4655405580aa26cc25384a319923f4c655405580aa53dc664405580aa041465a405587ee14f402a89b3094e128c66481451955015602c805500b22ec41a4873d066632f4663856f00ad01660cb8e0480af0bfc02a80dd169e0d2439e8cbd233e1d5c37a8f2c80ab0e04664405381ba2d3a028c0511c8617d473540518bde17c471f401b817204242798fa480330dc41c58119016e04fc1278f82801737fc2ca907f29cd000600c800b00a6019c00d878f0002011431787f70a62186c0a58889038e4ccc0988fd510ad0066005806700361e3c000814b01e6241ca2f810a8017019c00d878f0002052c41480f10003000402a805100a65014414400180ce0064005801b0f1e18c432480550cce071c02880010f4a014c1bc91f10b6e17c4aa48ff301f90156028800100ce0064005801b0f1e18c432485750fee15ec3d28053103a) (ReplayFast.packedGroup 6 0x4ac2012c093198a014c0238c750b5614ac1eb800f08ce02cc19080252a424b2492292b1258d02ce5708093198a03745a685ab00a6011c8e481c726262ebc1b68c07248a4b22051c52b0219024e04692c8808f011c04984b481373cb4021c3790dda1bbc758870500863a3a023c0dd008e042402280f30f1e005c0e382ef1261011e06e8931008e0c7c04d8a59111202340e38a5f00664734324409b9f36005c0e3809b008e0234639803314322e5204dd1cd0089025679e8bac81273f4c023404b935235744d64047aa7e361a019c58107ae003a017c02b02125102015c2ff021205cc01582ff02123512015c2ff021218c401580dd005e19243c687991d62035c943402f85fe042406e802b01b2161401785a900960a5404a8093008e079404d85b70065026e2d482ff0212183c33780a3013649dc53740a39996026e2988470808f0b3c14a85ed06f218c404d8a811e6616dc052860f008e19bc46d409385fe0364084802b01ba00bc02582950bda0de45018b5d173a19bc049817522022b44007409586f209d4138829715020b3c5ae94d71529012e2f683790b0a0bfc0848631230200b47ab87070f221bec756804b04fa0c1c9a182cd18722d72025c44b06f218c42e887710d4a1b343a48583094e012c0a980ed00220b540f48f1280970c1418482d303d100be17f810901ba00bc7ab87050dde16e2017c2ff021203741bc8631005e012c03b829f1e5a2a52025c02f05fe042406e802b06f203642c286310c8a23ec674818b15de14c41678297053a011c0f2804b0b6e11c2025c0dd0c8a062c019c04b190100be14a80dd00560bfc06c81090c8a00bc67481b5031500be17f80d90b5a0a5406e83790c62191403b85f1286e1eac386839b02d6418c8f38d230cea40f40e3851324921ebc069802f02c6384404a40318e9a1d0c05180d100620c12015c2ff013a153c1bc80d90c62191406e8033005a3d5c2db87070f221bec7cb85790aa6003c9a1802b005d00ce06e82ff021200cc0078579002e071c7c3928680670a5406e837900c618c432280b3031600cc324878f0dde03e2019c1030aa600ca081c579001e0de4031863121f647543d282950dde037407cc64501663cb40c540b38b52099204ec109252d026e16783790c623ccc51d934309fa19fc97340938206333a03cc0d906d6024c08b80dd161601e41bb836b06ba0b3431686e50b02481c007407996fa2a9414f862d23aa01e433d40938242524a043c0d9045a16b41b4835f1e5e067400b40798b02003c06c85ed056616dc0cf40778dda1bbc758870524161992031c5752a45011e5408f331476112c2e881490e86024a01fc52b0a5a14bc0ad40258aee1604190400f801e009401f4043aa4e0e6a007c00f007e01dc0b280431e3500962cc800f801e48dc01f400f807e018c6b68bdf2942018c01f8f7500f2009451c80dd02724b3c5b6800e804b01e47ba8379007e018c31c807701ba04e40128fe101be2ae406d94f9078a011c01192f3254e050a03cc03f010e00940438f7500f2003c0bb837900c60e6c3818eb10136011c9b5809d099a28fa04ec37907361c0c75881b723e1021e81b80870865026e7f0803e810f3dd403c800f02ee0de4031839b0e063ac48f885b72872134c26886350a62037423881e51e6641b41678b2280f3018c5b6803e80c70a0c021c0432942010c8c6807702ca00fa021c0630086037404340638086018c03b803f05fe026c0a180dd151a429c03c906314462c4c02381fd0cd654843cf85030109026e021806301ba00fc546809b10be3bfa021c043059e018c03b803f013a429c03c8aad008e0d348bd87a4813b001404dc077007e0da48fa90368087018c03b803f214e01e40238043155a418c3358bde80f301dc01f866925c242541b5912e808717b42de814d03fa026c01880b306fa0dec0218fb51d3e0b443a7875103ce3ac43bd8f6323ae17dc08285f88087010c1bd837d006216f469e86cd013a0a8c2fc80790ef5010e28e85bd0c6603e430e8559087a010a07cc43b088e463a059c5bd21f601e43d2409b8bda07f428e85bd0c66156c3ad80798ea2467a031c06300f2011c2de809b016601dc01f90a7013601e4023806316f20b7c01f863d029a0cdc0e682f8816723bc0a6409b81ba018c043c09b160501e60318077007e497c84a836b2939018e03180870286037401f80b3008e4e4c03c40b381ba00fc199800f0166494c5894063810e050c06e823500ee00fc03180470666003c08c91f111ce1e940bb816f0dde492c07c411981ba00fc043814300c6011c334837900ee16dc2e2860f052a0e6438286ef2496212484f836b1fa624aa07cc123279227ea031c56f00c5021e01f82ff0a9e28bc03b92a7126901e68558b1280ef037407c803f010e011c2d4807900ee2cc459088491652131c591925f14463d7c20c84cf26f627ea07cc03f010e3f84023408781ba01e4043809b807e0cdc3298efe810f01dc03c8b131606021c42485ad151a2cc4590829f230244f426784d120da27ea043c079160601dc589865d0cb2021c0a19099151a0a7c9338b30810f01e4581807700f22c4c598936b0f4a1d9c590913d099e026c4fd407980f2050c03b808717b616ac26384cf17ba42fc51040878cba00fc03c814322d2196484c81190996021c07c865d00f2)))) (q (q (ReplayFast.packedGroup 6 0x250a014d23700190066850800d80a6011c0148019007200cc06c803b046a028c00685a9279232840238029003200e401980d9007608d4051800d17fe4a6c5d3403b808e00140068019007200cc06c8029008e028c56c400d8052006401c803301b216a40068046806b010c9254033803200a4023804501e61e3c3c687510ece3ac40198035046a00ec88680dd06d60b7c86189db00d500ee00c8033006a08d42c280450f1a3ac43c787670052011c219808d06d60b7c86180fd195900d601480350066161408582df003201143c68eb10f1e1d9c02383750066430c01485b12792251c02380290b624f2402a80190052276c02340358066161400c80450f1a3ac43c787670052011c1b582df27ee16bc8618ad913b62b6a019c03305be0064022878f0ea2023a019c0470052313c65780470052313c1b58d5500fd00a60238005003200a402680330076016c01a8add00a601a49b64035803200e43eb8bff006a32ba02dc05b00a600a401980190112013403b936c8113006401c80d9008a1e64386878f0dba011c6018add26063a94043c36b05be430203bc0190c5a00e401480d9008a1e3c377803b00661e347588767008e01a414f8c0305d642941b582df0c3e0ddc4f2835a80d30064316803901b201143c68eb10f2a19f40268ab1102a2b7414d82a3214a4d34454837d017d016e44d8018807700cc00c80390052037458b8849152200d614f81a500a500ce01980dd169500ce00c8029009a0ba4034889b007200640148cbf01b201143c68eb10f1e1d9c377804705d60b341b580331972430c0294033803200e401480d9008a1e3c37782eb059a0134174934b00d100a601c801901ba00a40198c051962234c5a5803515be01a401081cd01e613cc5d6805324fa32043c49387052e0a740a9844b01e900d60238089003200e40198c05005232c45d68631006a15c47c981c7012500d60198039019a32e46ea9334806700e400c80330076016c029807728be00d455880a9010e3d2403185b7266a3002043c03900320ddc04340a9808e00e400c805b007601dca2f803501122ac201ac01900b600ec03b945f00a63e5c3c68eb10f2a19f43cc8097016a2a8440a803515b604a437e819b1cce476c1bd837d015202fe21e84f701e902d602380890076006402980330c5a00e4049cd23139e021a03bc03b0032014c7cb878d1d62016c06e8039162e01dc0498b070b0e0d342db80b4812700ec02980770112011a03bc03901ba2c5c00c8f970f321c343ca867d15220a7c1798f57168e2c1c29889f280b7014c014803b0032011c7cb878d0f323ac402d80890125016e00c8f970f321c343ca867d00722ffc56c829f00b60bcc7ab85b7195a414c5d3403b803203cc014857b174e03745a2803917fe014c318837900ee3cb2019c02901ba00e400c81c7007615ec5ff803300a500ee0e38019005200e401d80bf22762ffa05fc0190052011c7c3913b174e011407b878f0dbe1c1c37782eb059a0dac0448ad901673a9486093028077071c02980dd00522d1400c862d21d100ce00c862d01e615ec5d38b4506f201dc924402981ba00e400c8029180a2c5c05f81c720022dec0198f86805300644448019005200ec5d680450f1e1bbc06e90ef169500ee05f81c7003200a4029862d018a02cc01d40c5803214ac50592b1154102fe44480188053014c00c8047141603740958379017e234c5a58adf0052053c38387a7053a0e6c8f88e8f0292112c07386c311361e2490880ff09fa4e0a05fc379003218c450580dd017e053c5489303005a222438285b7038e056205fc0191416037414f8a91005222243d381c723e217c47c340b5a66a2d1a049c04706ea2e9c01c8bff00a602fc1a680d71689016608a80dd106900e6062802501260064023837100b202d465680390aea36f4658403980b200e407c40598126037400c8053009a01647cb82df0f1e0b9c3778ba71e5a2d12062c093003203148fb80d301f3006417380dd01262d146b28ba681a700648fb82e701262bfc65880470b02003c4ec807e818b03748fb82e7168a26045d3405981260064029804706e2013421993e71f2e19cc3c7878d00b21d9c75882e7195a430c65740b380660062049c047012616ac61a409381660064026804701ba024c046867303222d2c02c8a19175902ce00c8047141610cc00c804d00a6011c1b8867303224eec06e8849009a016450c8baa812700640238a0b086500660298047003200145704019818a33140598baf01ba024c5a680191966492c9c986f306421d542f58f0b001d031606e8b4d01662ebc167804706d64b2400c8cb32a7a355457088af198102ce9648019008e02cc0c89245007209442da88e301a502ce01280f9198a301c57080c5016616ec66040f9a592011c06e836b169a0064659953d1aaa2b849668cc081a74b24068c2df024903166628c0715c202cc2db85bd20a60c82059c019196603745a6804711de4804190409381be011a00cc019004b0014023401981263314570804700a6009466085bb003203449778c07053e031405940d18126331400c8053004a33045d78635214a1ea433e8c7507ae003c3d080b3a2e20c8200cc04706ee006417283d511490066023802506ee02cc219867327ce00648b9836b06b60a04198851481674b1c02382df007e) (ReplayFast.packedGroup 6 0x192479d86fb1e3a0de494d82ff072a03642c28f130612054c000839b0e0a1c0c38586dd1d6250dc2258011020203a47968009002a06bc258848f0e7e1372004c44b04fa01f40f486cb0d9e1b4c7bd868f0d8e1d043a6822309ba17447fc84c9098e12c42bd85ef0ec202ac293800900ca07447524011889609f40a9802880031e4479d863106f21bec184815306163c4c94d82ff072a03642c280ff003a00b4052827100021a9c26c801128de1b2c3678ef10d8603b400d80c70e621d82008c0ff02a600440d880ed0ec21a7c351401d8f223cec31883790df60c2407f81531e26192494d82ff072a03642c2827d089600747ab8703005300a426e873f0d4a1b34a614029889609f40a987910c9212c43b081af0d6215ec35381e90a4e1b4a000c0f50992000200ec44b04fa02940188ff8802729d464584c7001a0dac090937b10ca0f1c08b8112801f131c0064003804a00a42d5800f28620074009802501ba00a4007800301ca032c2d5852b22e241f404c400f80260074015800f003a071c06e91488053004c00e800f038e0374014802b229100a6007802500f60362009c0250026003a00ec025003a0f5444b949b004900760128a0b004a003c06c807b0865003e44480248007009401980d90c8a00ec6ae80290a5616bc16592a707aa4574046800f1176044451480031552007201dcd5d005214ac2d783d5254e02349b8897f0726092c742822f288a000c6f388bb022100cea4a80248057003c25384a128c224ba014c1d70a56510c1e386fe804b0374012810901be003c012857f00523e5c3c7862d006602e401d802b007a059c1bc84d123f22a3c9cf80830cde4d0201ecb05288e2a7a01dc0250212131c9be800c80732b34a2f8b38805300ec00680250c8a00a408880b9001e04240838038807700949be81088067009405c800f0afe0424014864501c6037c088802b006600e677483d9172e18fc21594088067129c49e402b804a001408440258052003c06e802516fa2c6c31882cf005630242508f4a805700a401280dd1636003c5be80d900560dac6aa8c110b023592012c02901ba003c012802b00662d948a684a701be2722019c025005203740198039007648148a6403b8052009406f802a807300ac020823721b2037c3fa4033804a00a401580dd0072036401985a9279100ce318800f00662a5457785810c921e343cc8eb1012d00ce1bc86310c8a003c019806123823ab47cb84a701be084a012c02900722f1c06c803b176611fc5d9811b004900ee01480d928820dac03c8d55178500e6014800500565102019c581268d00a6019802905ce19140078039094e25bc6b28579009a084c57f89c0807300a401c914d05ce524a01cc2e7006600a44a69205229a0b9ca35403381be06cc01989e9002d00ce019810f00660b9c9478507001e00cc17380390b02038201cc03309060b9c070800f00660adc173823501d600e4902805f007631e4643930b0b6e16f499a8c848077017c7cb87950cfa1e8489085b70996333499a8cca807304ac1ca80fb03120d0c1da8de51c7e0ddc05281c90dfa05242e181790dd20a92019c0331a720134821803305ce003c6968cf7191a0b9c5e386311a7201340c8867308ce436c14a9173098e00340909005106603ba019cd3900520b9c02689ea80530b9c0d9802916c200cc3e98084806706cc01482e7161618c40078b61006647943ca867d0b022d94339803906e2064459b84670bfa0a5479283ba807306cc17392868067129c250803d022a3fd40389228805306cc173940d005200cc2d49245250d00ce162867103662d940268b37099e280c0c89173016e0ddc1c481c909a2224c28b4029822a00a42668433140500a61449108804b1314006401f898e2cda00ec00d004a0f5c2d592a71032007400f89f70979007e00e801f277e540a00fc01d0052007c85a8b71043224d4027401f803e007432d867112124efc74640298b5614ac32a85a10b3e12ec271877d0b5614ac6ae865b0596003c241820f145202848b0947f04160c8409f8201005229ec4e6817119a900a6007877300a2129c061892e804b16ac1ea92a70a561bfa00cc07512110036006803900322fba006d0ab0019006606e800d1fa6016402380df004a00cc00c8a3500a5009601492eb00330094029800d003200a4025803b174a02541eb866b001e3f945d480430b7a15dc3bc808b1d6205ac9ed91d680970094029800d00960154335809a80ab00346518f3d026a329a025c053004a0064006804b19423cf4653829f24ce0db44708ca4809716640064043801a02545d4857705e5006600c8042806b16f44774019801a19ac01281cd00a600d400c925f001a3f845d4851d22220bc200cc053004a003433580350032166429e802500a62eb434c80cf1751010e01281cd00a6010c653836d174a0b7c006863d066e1cf417c8ca2808700343af8046807700a45d34025804a003431d803915ae014c019804701b628d4550843305be0c0201ccfd3001900ce02980390066250c006802912d63cf448889ae807300e40198943039a003401d89af06da48dc4b5403b8066250c0e68997135a1f14006812f24be26ac4b582cf06f2320493e93870de2132c13a85cd014a052407a40398066250c0068029009625ac79e81c706da26ba019c235004a)) (q (ReplayFast.packedGroup 6 0xb7c002801506d6131c0108025005200c4033802c803b0dac001801d022e219200ec0030096131c0018005023a0374922836b1aaa00540108025053e00940008029006249f401682df00dd00460118231176a169422c8546801b0dac00892450006012c6aa800d000100461b580050006012c6aa800100220074006c0dd001900760c894230d923d82006c36b002a001400e84c700420034012401d898e00c2008c36b06ba0d841458005000619649e193ff107e116c0c883931aaa3b743a581950b2616440008015000a41ec5308039062a0c6406e887b0f7e16f401b40038022131c00f801500024b340014015800a00ac263804b002a004601e80110092010c96b4015800a0072006c29f06c20d7410e837725f5002e01e836b0cbe0034922801506d601040228117000a0044286813f1f8201b445280231c22032406a8db31b42002a020c6270916012200ac049001a49141b5865f000a0044286813f1c8a32dc020400d86d6197c0028433002a00340238048802b0daca03836106be189ca40400d800a10cc022836b022e003409f88a51106008c1b080150192035404881690092002c056859d0eca0e946d0400d809a19d4027800d02ba3f32027c04d009e02ec05e8081000a10cc1b5805300a2401a029c35f00a3166c308404f88ae0042026c18103190116022804880970dac01e8049022e011444b404186d60d841af81692179003601e800c80770134017d471215600bc06e90ab007600a4263804080770134027803b07460ddc855832f09a2012c01680170c6a1a04796404b86ca19cc263803d27fd00ee855803b0095013e01d90ab0ffe002201dd0ab009e0b0c004803b02c60142027c04f0d2d014627488fc809f0644026d0ab0011012e8b98008801b1304006404989860032023c42300190116212800c80871394006404189c6003201ec121001900ce0dd8032807700142f3403383e206f2017c0050011009e2638028803349a40014009801218fc01780330eee40a421285310eca21b2004c02f006641f481484e302fa12e443488372682196c337800907ae42744418231004e0064039902a803f03740144009807200040048033005e007c01d830f06ee15bc1e88883233e1b54a7e874f09a211843ac84bd0a22106432d912d0032000a01dc0010072172c36a401f803e133c01040098012133c00b401d803a132c0154031805207340154013895e00c2000c0010025002e000800a80730004190403780022b9a019c001096900c600092c8805f000494e402d80022e82015c00115a500a60008b3e804b00045fc40218002326a00fc001150d00760008aea8037000468540178002327a007c00116ed00260008a8a8007000464b800f0002000c85f8a82800707b4000c001002e002400180dd003a006c04681e30a920b848a340038052006c00181a701b10026004801f00024a5a00fc02b008a1e3c37781c7000203744fe401b803e000400b81c7005601143c786ef01ba006c17880828037007c01582df00520114012934b004200043ca867d01e600b400d8a7f150a1ee45fd402d803e40040154021803e000400b81c7005601143c786ef05e2000400b81c7003e00ac079801d099e0082012c01f0056400400f801d0002037400b81d712f62324479401f8012000406e8017038e007c022878f0dde0bc4943401f800200a4017401d80521914000801703be00da00ac11f0019000600e8001002a000a00ec01f0002000c002801c803f000400f915d001201fc000801f01a2000a00fc00d003e22240e38a0b0002000c022878f0dde03cc26382f1004300a406e8083162a2a3c02b8b40803f00340048021098e321c6468001000601143c68eb10c5a2ff404390a4800301741eb8009000200b403f8029002a046a000c02d005200241eb80c109e20f5c016800901ba0304006801f005a030400684c707ae00b41b58d5500122b2c644829f004a2e6464682cf1eae027c0004025853e002445980f3004a1eb404f85b70f063212016c02900120f5c06c80450f321c3421982df275200342638bf1159622cc643802d00420a7c0d28024805b0dac471847b243a05ac0c1818f15320e741bb829506b638ec939402b87ae000a014c0290056000c19780af034500ae1eb8029801200a4988800300564a5c0149311000600ac00b80dd274e37ec4f6402b8ce2323c842402980520014014802b1df6005c12a90b900ba000a015c09d01e200a60048029252e0374014801706ca19cc8a585b503c6045c42391fa805300a400182910052000c1b284330056048408b92068057002403f4029a2a21d1a00dc02914561f9400d4029809a3e5c3ca867d05e60a7c0d28a78804b0bfc07980450f2a1e6433e870d26ce3aa4686930304fe029a000d18100021c1a010c0092ad9007616f93a8803701143ca867d05fe02c403140098012006c078810880370014004c00905ce0cbc0d14011897e0032004c00901720084008801b0f8e002405c8011002b0b7c00a401b85be132c26689e7002b036c0374011801210cc4cc80b880130024026801501b10026004907f001a0dac29e86451aaa131c00880f31bee08ec0124011801241fc008801585be0114024878e80230034263853d004a038c8668d1b0071002608480f3008a1e3c3a88017038e1512000c6310f22) (q (ReplayFast.packedGroup 4 0x1c00040038022001c002854b000500160038009000e002c06d80050866001c1ea800f01be0034011836b005e04440198eb88023001c004400f800e0f5c0004007800e18ec006800f29ee3de2007c63b27123cf402e80070c7642ac00694f90fde104c007920703823d4c10a8acf21a25132007d0ab001a037431d94f90dce104c003805d0fde196c7858f3d28560394a1786270196003c56790a2801f544c10a4007800e53dc1eb863b001a0b72003d4f70c7600347f2852904121964003854c801b48dc00680db00110036007800d01ba0e84072400f81be0022006d23700030004004400b800216ac001c0050002000c958800107aa0014001800b06d6003406d8011086649144c58da8801b00041ea811d123d000e313803e8003000400284330026012a000c03b01ba0dac00680031aaa001402580150002005c01c8531098e4ac400740178002009c2638021006a0092007c021004a00a4018836d0059003606e800f000200540e6836b001a006c6aa8018801b003400b80050bda16d4263804a801b003400e8016801b0374006924506d64f240058001002a001400f86f30dde1b8438284c70042009401880b2803f000400580272486005200ec4c7001500363138003003a00341ac85a4801b49141b580031aaa012c000800d05b2) (ReplayFast.packedGroup 0 0x6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33848 : (runProg 6 (evenMask 217) (s33848,get4 s33848 0) p33848).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 52] [2] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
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
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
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
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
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
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h64 h69 h84 h93 h102 h106 h107 h108 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u42 := (R u106 Z2136 106)
  have u43 := (R u107 Z2189 107)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u105 := (R u121 (R u107 (R u106 Z2112 106) 107) 121)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have u98 := (R (R (R (R u106 (R Z2183 u105 105) 106) u108 108) u110 110) u122 122)
  have u74 := (R (R (R (R u106 (R Z2185 u105 105) 106) u108 108) u110 110) u122 122)
  have u66 := (R u98 (R u74 (R u65 Z70 65) 74) 98)
  have u10 := (R u74 Z440 74)
  have u34 := (R u98 Z1712 98)
  have good : Claims4 f s33848 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4115,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z999 84),Z4945,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1827,Z5627,Z1827,Z1827⟩,⟨Z2908,(R Z7510 u116 116),Z2908,Z2908⟩⟩,⟨⟨(R u71 Z320 71),Z4441,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1158 71),Z5051,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2076,(R Z5736 u102 102),Z2076,Z2076⟩,⟨Z3341,(R (R Z7792 u108 108) u116 116),Z3341,Z3341⟩⟩,⟨⟨Z555,Z4686,Z555,Z555⟩,⟨Z1355,(R Z5312 u127 127),Z1355,Z1355⟩,⟨(R u46 Z2467 46),(R Z5867 u127 127),(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3613⟩,⟨⟨Z787,Z4835,Z787,Z787⟩,⟨Z1572,Z5441,Z1572,Z1572⟩,⟨Z2683,Z6970,Z2683,Z2683⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4239,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1046,Z4979,Z1046,Z1046⟩,⟨Z1909,(R Z5652 u127 127),Z1909,Z1909⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7592 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z340 7),Z4502,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1198,Z5214,Z1198,Z1198⟩,⟨Z2259,Z5817,Z2259,Z2259⟩,⟨Z3422,(R (R Z7851 u108 108) u116 116),Z3422,Z3422⟩⟩,⟨⟨(R u93 Z635 93),(R Z4731 u127 127),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1390,(R Z5352 u102 102),Z1390,Z1390⟩,⟨(R u57 Z2515 57),(R Z6775 u108 108),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3663⟩,⟨⟨Z808,(R Z4856 u102 102),Z808,Z808⟩,⟨Z1635,(R Z5462 u102 102),Z1635,Z1635⟩,⟨(R Z2767 u125 125),(R Z7192 u28 28),(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z3880⟩⟩,⟨⟨⟨Z163,Z4287,Z163,Z163⟩,⟨(R (R Z1098 u30 30) u54 54),Z4999,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1990 7),Z5687,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3059 121),(R (R Z7693 u28 28) u108 108),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z386,(R Z4543 u102 102),Z386,Z386⟩,⟨Z1224,Z5255,Z1224,Z1224⟩,⟨(R (R Z2345 u110 110) u125 125),Z5833,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3471⟩,⟨⟨Z705,(R Z4773 u102 102),Z705,Z705⟩,⟨(R u84 Z1435 84),(R (R Z5372 u102 102) u127 127),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6837 u116 116),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3754⟩,⟨⟨(R u65 Z854 65),Z4889,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1659,Z5495,Z1659,Z1659⟩,⟨Z2833,(R Z7274 u108 108),Z2833,Z2833⟩,Z4003⟩⟩,⟨⟨⟨Z270,(R Z4327 u102 102),Z270,Z270⟩,⟨Z1123,Z5034,Z1123,Z1123⟩,⟨Z2030,Z5703,Z2030,Z2030⟩,⟨Z3231,(R Z7753 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u106 (R u74 Z482 74) 106),Z4654,(R u106 (R u74 Z482 74) 106),(R u106 (R u74 Z482 74) 106)⟩,⟨(R u121 Z1276 121),Z5290,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2426 u43 43),Z5850,(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3531⟩,⟨⟨(R u71 Z745 71),Z4796,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R u93 Z1498 93) u125 125),Z5405,(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨Z2658,(R (R Z6879 u108 108) u116 116),Z2658,Z2658⟩,Z3795⟩,⟨⟨(R u84 Z905 84),Z4922,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1790 u43 43),Z5592,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2864,(R Z7444 u28 28),Z2864,Z2864⟩,Z4062⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4195,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z1007 84),Z4949,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1837,Z5632,Z1837,Z1837⟩,⟨Z2920,(R Z7530 u28 28),Z2920,Z2920⟩⟩,⟨⟨(R u71 Z328 71),Z4450,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1167 71),(R Z5055 u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2080 u102 102),(R Z5740 u102 102),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z3355,(R Z7827 u108 108),Z3355,Z3355⟩⟩,⟨⟨(R u74 Z575 74),Z4698,(R u74 Z575 74),(R u74 Z575 74)⟩,⟨(R Z1364 u28 28),Z5320,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2488,(R Z5871 u127 127),Z2488,Z2488⟩,Z3617⟩,⟨⟨Z796,Z4842,Z796,Z796⟩,⟨(R u93 Z1581 93),Z5448,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6992 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3841⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4251 u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1054 93),Z4985,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R (R Z1920 u69 69) u102 102),(R Z5658 u102 102),(R (R Z1920 u69 69) u102 102),(R (R Z1920 u69 69) u102 102)⟩,⟨(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125),(R Z7596 u28 28),(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4522 u102 102),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1207 u20 20),Z5218,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R Z2263 u42 42) u43 43),Z5821,(R (R Z2263 u42 42) u43 43),(R (R Z2263 u42 42) u43 43)⟩,Z3428⟩,⟨⟨(R Z647 u69 69),Z4739,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1421,Z5358,Z1421,Z1421⟩,⟨(R u121 Z2535 121),(R Z6789 u108 108),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3690⟩,⟨⟨(R u1 Z814 1),Z4877,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1641,Z5483,Z1641,Z1641⟩,⟨(R u126 Z2800 126),Z7220,(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3884⟩⟩,⟨⟨⟨Z185,Z4298,Z185,Z185⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5005 u102 102),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1996 7),Z5691,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7723 u108 108),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4622,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨Z1228,(R Z5261 u102 102),Z1228,Z1228⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z5837 u127 127),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3498⟩,⟨⟨(R u7 Z714 7),Z4779,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u84 Z1440 84),Z5393,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u98 Z2596 98),(R (R Z6846 u28 28) u116 116),(R u98 Z2596 98),(R u98 Z2596 98)⟩,Z3763⟩,⟨⟨Z869,(R Z4893 u127 127),Z869,Z869⟩,⟨(R u98 (R u65 Z1695 65) 98),Z5499,(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨Z2839,(R Z7285 u116 116),Z2839,Z2839⟩,Z4022⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4346,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1127,Z5039,Z1127,Z1127⟩,⟨Z2044,(R Z5707 u127 127),Z2044,Z2044⟩,⟨(R u126 Z3301 126),(R (R Z7761 u28 28) u116 116),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z496,Z4659,Z496,Z496⟩,⟨Z1288,Z5295,Z1288,Z1288⟩,⟨(R u107 Z2432 107),Z5854,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3548⟩,⟨⟨(R u71 Z751 71),(R Z4802 u102 102),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5410,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R Z2663 u116 116),Z6920,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3805⟩,⟨⟨(R Z940 u20 20),Z4929,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u107 Z1796 107),Z5596,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R Z2876 u127 127),(R (R Z7451 u28 28) u116 116),(R Z2876 u127 127),(R Z2876 u127 127)⟩,Z4075⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4210 u102 102),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z1017 84),Z4958,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u98 Z1845 98),Z5640,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R Z2927 u116 116),(R Z7563 u108 108),(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4466 u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1174 71),Z5200,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u107 Z2232 107),(R Z5745 u102 102),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3375,(R Z7832 u116 116),Z3375,Z3375⟩⟩,⟨⟨(R Z597 u108 108),Z4714,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1372,(R Z5326 u127 127),Z1372,Z1372⟩,⟨(R (R Z2501 u108 108) u110 110),(R Z6729 u116 116),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,Z3642⟩,⟨⟨Z800,Z4846,Z800,Z800⟩,⟨(R u93 Z1591 93),Z5452,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2749,(R (R Z6999 u28 28) u116 116),Z2749,Z2749⟩,Z3860⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4267,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u93 Z1067 93),Z4989,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z1928,(R (R Z5662 u102 102) u127 127),Z1928,Z1928⟩,⟨(R u57 Z3022 57),(R Z7625 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4527 u102 102),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1213 84),Z5239,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u46 Z2296 46),Z5825,(R u46 Z2296 46),(R u46 Z2296 46)⟩,Z3445⟩,⟨⟨(R (R Z673 u10 10) u30 30),Z4745,(R (R Z673 u10 10) u30 30),(R (R Z673 u10 10) u30 30)⟩,⟨Z1426,(R Z5362 u127 127),Z1426,Z1426⟩,⟨(R u121 Z2544 121),Z6811,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3699⟩,⟨⟨(R u1 Z827 1),Z4881,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1650,(R Z5487 u127 127),Z1650,Z1650⟩,⟨(R u126 Z2813 126),(R Z7248 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3982⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4306,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1106,(R Z5009 u102 102),Z1106,Z1106⟩,⟨(R u71 Z2012 71),Z5695,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z3119 u116 116) u122 122),(R Z7734 u28 28),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R u65 Z427 65),Z4635,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1244 57),(R Z5265 u102 102),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2401,Z5841,Z2401,Z2401⟩,Z3505⟩,⟨⟨(R u7 Z722 7),Z4784,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u93 Z1481 93),Z5397,(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨Z2619,(R Z6865 u108 108),Z2619,Z2619⟩,Z3776⟩,⟨⟨(R Z888 u20 20),(R Z4897 u127 127),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u106 (R u98 Z1740 98) 106),Z5503,(R u106 (R u98 Z1740 98) 106),(R u106 (R u98 Z1740 98) 106)⟩,⟨Z2848,(R Z7322 u28 28),Z2848,Z2848⟩,Z4030⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u69 69) u102 102),Z4362,(R (R (R Z298 u66 66) u69 69) u102 102),(R (R (R Z298 u66 66) u69 69) u102 102)⟩,⟨(R u7 Z1135 7),Z5043,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2053,(R Z5728 u102 102),Z2053,Z2053⟩,⟨(R u126 Z3305 126),(R (R Z7765 u28 28) u108 108),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u107 Z529 107),Z4667,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58),Z5301,(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58),(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58)⟩,⟨(R Z2451 u127 127),Z5858,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3566⟩,⟨⟨Z771,Z4808,Z771,Z771⟩,⟨(R u126 Z1542 126),(R Z5414 u127 127),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2668,(R Z6936 u28 28),Z2668,Z2668⟩,Z3821⟩,⟨⟨(R u84 Z945 84),Z4934,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u107 Z1805 107),(R Z5602 u102 102),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2885,(R Z7470 u108 108),Z2885,Z2885⟩,Z4095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4226,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R u84 Z1021 84) u116 116),Z4962,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1871,Z5644,Z1871,Z1871⟩,⟨(R u57 Z2939 57),(R Z7578 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z336 7),Z4490,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1186,Z5204,Z1186,Z1186⟩,⟨(R (R u107 (R Z2237 u105 105) 107) u108 108),(R (R Z5749 u102 102) u127 127),(R (R u107 (R Z2237 u105 105) 107) u108 108),(R (R u107 (R Z2237 u105 105) 107) u108 108)⟩,⟨Z3386,(R Z7845 u108 108),Z3386,Z3386⟩⟩,⟨⟨(R u93 Z628 93),Z4723,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1385,Z5345,Z1385,Z1385⟩,⟨(R (R Z2506 u108 108) u110 110),Z6757,(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,Z3649⟩,⟨⟨Z804,(R Z4852 u102 102),Z804,Z804⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5458 u102 102),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2758,Z7021,Z2758,Z2758⟩,Z3864⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4282,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1079,Z4995,Z1079,Z1079⟩,⟨(R u7 Z1981 7),Z5683,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3046 121),(R Z7641 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4534 u102 102),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u84 Z1220 84),Z5251,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2321 u61 61),Z5829,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3454⟩,⟨⟨(R u74 Z684 74),(R Z4750 u127 127),(R u74 Z684 74),(R u74 Z684 74)⟩,⟨Z1430,(R Z5368 u102 102),Z1430,Z1430⟩,⟨(R u121 Z2551 121),(R Z6825 u108 108),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3729⟩,⟨⟨(R u65 Z847 65),Z4885,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1655,Z5491,Z1655,Z1655⟩,⟨Z2826,(R (R Z7255 u28 28) u116 116),Z2826,Z2826⟩,Z3990⟩⟩,⟨⟨⟨Z247,Z4319,Z247,Z247⟩,⟨Z1113,Z5030,Z1113,Z1113⟩,⟨(R u71 Z2019 71),Z5699,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3201 126),(R Z7740 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u74 Z472 74),(R Z4647 u127 127),(R u74 Z472 74),(R u74 Z472 74)⟩,⟨(R u121 (R u93 Z1268 93) 121),Z5286,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨Z2415,(R Z5846 u127 127),Z2415,Z2415⟩,Z3524⟩,⟨⟨(R u71 Z736 71),Z4791,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u93 Z1490 93),Z5401,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2634,(R Z6872 u116 116),Z2634,Z2634⟩,Z3784⟩,⟨⟨Z897,Z4901,Z897,Z897⟩,⟨(R (R u98 (R Z1761 u66 66) 98) u102 102),(R Z5507 u127 127),(R (R u98 (R Z1761 u66 66) 98) u102 102),(R (R u98 (R Z1761 u66 66) 98) u102 102)⟩,⟨Z2855,(R Z7413 u28 28),Z2855,Z2855⟩,(R Z4046 u127 127)⟩⟩,⟨⟨⟨(R u7 Z310 7),Z4422,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1143 7),Z5047,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2064,(R Z5732 u102 102),Z2064,Z2064⟩,⟨Z3326,(R Z7780 u116 116),Z3326,Z3326⟩⟩,⟨⟨Z540,Z4679,Z540,Z540⟩,⟨(R u74 Z1326 74),Z5308,(R u74 Z1326 74),(R u74 Z1326 74)⟩,⟨(R u46 Z2458 46),(R Z5862 u127 127),(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3574⟩,⟨⟨Z779,Z4826,Z779,Z779⟩,⟨Z1560,Z5431,Z1560,Z1560⟩,⟨Z2674,(R Z6961 u28 28),Z2674,Z2674⟩,Z3826⟩,⟨⟨(R u84 Z952 84),Z4939,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1823,(R Z5606 u102 102),Z1823,Z1823⟩,⟨(R (R Z2900 u54 54) u64 64),(R (R Z7484 u108 108) u116 116),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,Z4107⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4119 u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z1001 84),Z4946,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1828,Z5628,Z1828,Z1828⟩,⟨Z2912,(R Z7520 u116 116),Z2912,Z2912⟩⟩,⟨⟨(R u71 Z321 71),Z4442,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1161 71),Z5052,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2077 u102 102),(R (R Z5737 u102 102) u127 127),(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨Z3351,(R Z7796 u116 116),Z3351,Z3351⟩⟩,⟨⟨Z564,Z4687,Z564,Z564⟩,⟨Z1358,Z5315,Z1358,Z1358⟩,⟨(R u46 Z2469 46),(R Z5868 u127 127),(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3614⟩,⟨⟨Z788,(R Z4837 u127 127),Z788,Z788⟩,⟨(R Z1574 u29 29),(R Z5443 u102 102),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R Z2689 u20 20),Z6975,(R Z2689 u20 20),(R Z2689 u20 20)⟩,Z3832⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z4243,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨(R Z1049 u29 29),(R Z4980 u102 102),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z1911,(R Z5655 u102 102),Z1911,Z1911⟩,⟨(R u121 Z2955 121),(R (R Z7593 u28 28) u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4503,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1202,Z5215,Z1202,Z1202⟩,⟨Z2260,Z5818,Z2260,Z2260⟩,Z3424⟩,⟨⟨Z638,Z4735,Z638,Z638⟩,⟨Z1391,Z5355,Z1391,Z1391⟩,⟨(R u57 Z2516 57),(R Z6777 u116 116),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3671⟩,⟨⟨Z809,(R Z4857 u102 102),Z809,Z809⟩,⟨Z1638,(R (R Z5463 u102 102) u127 127),Z1638,Z1638⟩,⟨(R Z2769 u125 125),(R Z7200 u116 116),(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z3881⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4290,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1099 u54 54),Z5000,(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u7 Z1992 7),Z5688,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7696 u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z387,(R Z4546 u102 102),Z387,Z387⟩,⟨(R u84 Z1225 84),Z5256,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R (R Z2346 u105 105) u110 110) u125 125),(R Z5834 u127 127),(R (R (R Z2346 u105 105) u110 110) u125 125),(R (R (R Z2346 u105 105) u110 110) u125 125)⟩,Z3472⟩,⟨⟨(R u7 Z707 7),Z4776,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u84 Z1437 84),Z5390,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R (R (R Z2585 u34 34) u54 54) u58 58),(R Z6841 u28 28),(R (R (R Z2585 u34 34) u54 54) u58 58),(R (R (R Z2585 u34 34) u54 54) u58 58)⟩,Z3756⟩,⟨⟨(R u65 Z856 65),Z4890,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u1 Z1672 1),Z5496,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2834,(R Z7276 u116 116),Z2834,Z2834⟩,(R Z4007 u102 102)⟩⟩,⟨⟨⟨Z271,Z4339,Z271,Z271⟩,⟨Z1124,Z5036,Z1124,Z1124⟩,⟨Z2038,(R Z5704 u127 127),Z2038,Z2038⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7755 u28 28) u108 108),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u106 (R u74 Z485 74) 106),Z4655,(R u106 (R u74 Z485 74) 106),(R u106 (R u74 Z485 74) 106)⟩,⟨(R u121 Z1277 121),(R Z5291 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 Z2428 107),(R Z5851 u127 127),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3534⟩,⟨⟨(R u71 Z746 71),Z4797,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5406,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R Z2660 u116 116),(R Z6880 u108 108),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3800⟩,⟨⟨(R Z915 u66 66),Z4924,(R Z915 u66 66),(R Z915 u66 66)⟩,⟨(R Z1791 u43 43),Z5593,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R Z2872 u127 127),(R Z7446 u28 28),(R Z2872 u127 127),(R Z2872 u127 127)⟩,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4203,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z1008 84),(R Z4951 u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1838,(R Z5637 u127 127),Z1838,Z1838⟩,⟨Z2924,(R Z7548 u108 108),Z2924,Z2924⟩⟩,⟨⟨(R u71 Z329 71),Z4458,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1169 71),(R Z5056 u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2081,(R Z5741 u102 102),Z2081,Z2081⟩,⟨Z3357,(R (R Z7828 u108 108) u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u74 Z583 74),Z4702,(R u74 Z583 74),(R u74 Z583 74)⟩,⟨(R Z1365 u28 28),Z5321,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2489,(R Z5872 u127 127),Z2489,Z2489⟩,Z3618⟩,⟨⟨Z797,Z4843,Z797,Z797⟩,⟨(R u93 Z1582 93),Z5449,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6995 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3854⟩⟩,⟨⟨⟨Z88,Z4255,Z88,Z88⟩,⟨Z1056,Z4986,Z1056,Z1056⟩,⟨(R (R Z1921 u69 69) u102 102),(R Z5659 u102 102),(R (R Z1921 u69 69) u102 102),(R (R Z1921 u69 69) u102 102)⟩,⟨Z3018,Z7604,Z3018,Z3018⟩⟩,⟨⟨Z360,(R Z4523 u102 102),Z360,Z360⟩,⟨(R u84 Z1209 84),Z5220,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R Z2264 u42 42) u43 43),(R Z5822 u127 127),(R (R Z2264 u42 42) u43 43),(R (R Z2264 u42 42) u43 43)⟩,Z3430⟩,⟨⟨Z652,(R Z4740 u102 102),Z652,Z652⟩,⟨(R u84 Z1422 84),Z5359,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u121 Z2538 121),(R Z6791 u116 116),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3691⟩,⟨⟨(R u1 Z817 1),Z4878,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1642,Z5484,Z1642,Z1642⟩,⟨(R u126 Z2803 126),(R Z7223 u108 108),(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3886⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4299,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1103,(R Z5006 u102 102),Z1103,Z1103⟩,⟨(R u7 Z1997 7),(R Z5692 u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z7728 u108 108) u116 116),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4623,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨Z1232,(R Z5262 u102 102),Z1232,Z1232⟩,⟨(R u62 (R u46 Z2362 46) 62),Z5838,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3500⟩,⟨⟨(R u7 Z716 7),Z4780,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1443,Z5394,Z1443,Z1443⟩,⟨(R u98 Z2605 98),(R Z6847 u28 28),(R u98 Z2605 98),(R u98 Z2605 98)⟩,Z3767⟩,⟨⟨Z873,Z4894,Z873,Z873⟩,⟨(R u65 Z1698 65),Z5500,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2840,Z7286,Z2840,Z2840⟩,Z4023⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u69 69) u102 102),Z4347,(R (R (R Z295 u66 66) u69 69) u102 102),(R (R (R Z295 u66 66) u69 69) u102 102)⟩,⟨Z1128,Z5040,Z1128,Z1128⟩,⟨Z2046,(R Z5725 u102 102),Z2046,Z2046⟩,⟨(R u126 Z3302 126),(R Z7762 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z514,Z4662,Z514,Z514⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5296,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u107 Z2434 107),Z5855,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3550⟩,⟨⟨Z758,Z4805,Z758,Z758⟩,⟨(R u126 (R u93 Z1536 93) 126),(R Z5411 u127 127),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R Z2664 u116 116),Z6926,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3806⟩,⟨⟨(R Z941 u20 20),Z4930,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1797,(R Z5597 u127 127),Z1797,Z1797⟩,⟨(R Z2877 u127 127),(R Z7452 u28 28),(R Z2877 u127 127),(R Z2877 u127 127)⟩,(R Z4078 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4211 u102 102),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R u84 Z1018 84) u116 116),Z4959,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u98 Z1848 98),Z5641,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2928,(R Z7566 u116 116),Z2928,Z2928⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4470 u102 102),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u71 Z1175 71),Z5201,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u107 Z2233 107),(R (R Z5746 u102 102) u127 127),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3382,(R Z7835 u116 116),Z3382,Z3382⟩⟩,⟨⟨Z599,Z4715,Z599,Z599⟩,⟨Z1373,Z5340,Z1373,Z1373⟩,⟨(R (R Z2502 u108 108) u110 110),Z6751,(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,Z3644⟩,⟨⟨Z801,Z4847,Z801,Z801⟩,⟨(R Z1604 u127 127),(R Z5453 u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2752,(R Z7000 u28 28),Z2752,Z2752⟩,Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4269 u102 102),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1072 u69 69),(R Z4990 u127 127),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u46 Z1933 46),Z5680,(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u57 Z3029 57),Z7626,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4529 u102 102),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u84 Z1215 84),Z5242,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u46 Z2297 46),Z5826,(R u46 Z2297 46),(R u46 Z2297 46)⟩,Z3446⟩,⟨⟨(R u74 Z679 74),Z4746,(R u74 Z679 74),(R u74 Z679 74)⟩,⟨Z1427,(R Z5365 u102 102),Z1427,Z1427⟩,⟨(R u121 Z2547 121),(R Z6814 u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3701⟩,⟨⟨(R u65 Z840 65),(R Z4882 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1652,Z5488,Z1652,Z1652⟩,⟨(R u126 Z2816 126),(R Z7250 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3983⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4307,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1108,(R Z5010 u102 102),Z1108,Z1108⟩,⟨(R u71 Z2013 71),Z5696,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z3120 u108 108) u122 122),(R Z7735 u28 28),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R u65 Z430 65),Z4637,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1250 57),(R Z5266 u102 102),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2404,(R Z5842 u127 127),Z2404,Z2404⟩,Z3506⟩,⟨⟨(R u7 Z723 7),Z4786,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u93 Z1484 93),Z5398,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2620,Z6866,Z2620,Z2620⟩,Z3778⟩,⟨⟨(R u84 Z891 84),Z4898,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u98 Z1741 98),Z5504,(R u98 Z1741 98),(R u98 Z1741 98)⟩,⟨Z2850,(R Z7356 u28 28),Z2850,Z2850⟩,Z4034⟩⟩,⟨⟨⟨(R u7 Z303 7),Z4363,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u7 Z1137 7),Z5044,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2055,(R Z5729 u102 102),Z2055,Z2055⟩,⟨(R u126 Z3306 126),(R (R Z7766 u28 28) u116 116),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z531,(R Z4670 u127 127),Z531,Z531⟩,⟨(R u74 Z1317 74),(R Z5302 u127 127),(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨Z2454,(R Z5859 u127 127),Z2454,Z2454⟩,Z3568⟩,⟨⟨Z772,Z4809,Z772,Z772⟩,⟨(R u126 Z1544 126),Z5415,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2669,(R Z6957 u116 116),Z2669,Z2669⟩,Z3823⟩,⟨⟨(R u84 Z947 84),Z4935,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u107 Z1808 107),(R Z5603 u102 102),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2888,(R Z7472 u116 116),Z2888,Z2888⟩,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4227,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R u84 Z1022 84) u116 116),Z4963,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1879,Z5645,Z1879,Z1879⟩,⟨(R u57 Z2941 57),(R Z7588 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4494,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1191,(R Z5207 u127 127),Z1191,Z1191⟩,⟨(R (R u107 (R Z2238 u105 105) 107) u108 108),(R Z5750 u102 102),(R (R u107 (R Z2238 u105 105) 107) u108 108),(R (R u107 (R Z2238 u105 105) 107) u108 108)⟩,⟨Z3388,Z7847,Z3388,Z3388⟩⟩,⟨⟨Z629,(R Z4726 u127 127),Z629,Z629⟩,⟨Z1386,Z5346,Z1386,Z1386⟩,⟨Z2507,(R Z6760 u108 108),Z2507,Z2507⟩,Z3651⟩,⟨⟨Z805,(R Z4853 u102 102),Z805,Z805⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5459 u102 102),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2761,(R Z7025 u116 116),Z2761,Z2761⟩,Z3866⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4283,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1082,Z4996,Z1082,Z1082⟩,⟨(R u7 Z1984 7),Z5684,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7669 u108 108),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4535 u102 102),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u84 Z1221 84),Z5252,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2336,Z5830,Z2336,Z2336⟩,Z3458⟩,⟨⟨(R u74 Z689 74),Z4768,(R u74 Z689 74),(R u74 Z689 74)⟩,⟨(R u84 Z1431 84),(R Z5369 u102 102),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2556,(R Z6827 u116 116),Z2556,Z2556⟩,Z3735⟩,⟨⟨(R u65 Z849 65),Z4886,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1656,Z5492,Z1656,Z1656⟩,⟨Z2827,(R Z7256 u28 28),Z2827,Z2827⟩,Z3997⟩⟩,⟨⟨⟨Z267,Z4322,Z267,Z267⟩,⟨Z1114,Z5031,Z1114,Z1114⟩,⟨(R u71 Z2021 71),Z5700,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3203 126),(R Z7749 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u106 (R u74 Z473 74) 106),Z4649,(R u106 (R u74 Z473 74) 106),(R u106 (R u74 Z473 74) 106)⟩,⟨(R u121 Z1270 121),Z5287,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2417,Z5847,Z2417,Z2417⟩,Z3527⟩,⟨⟨(R u71 Z739 71),Z4792,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R u93 Z1495 93) u125 125),(R Z5402 u127 127),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨Z2635,(R Z6874 u108 108),Z2635,Z2635⟩,Z3786⟩,⟨⟨Z899,(R Z4902 u127 127),Z899,Z899⟩,⟨Z1765,(R Z5587 u102 102),Z1765,Z1765⟩,⟨Z2857,(R Z7419 u108 108),Z2857,Z2857⟩,Z4055⟩⟩,⟨⟨⟨(R u7 Z314 7),(R Z4426 u102 102),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1146 7),Z5048,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2073,(R Z5733 u102 102),Z2073,Z2073⟩,⟨Z3333,Z7781,Z3333,Z3333⟩⟩,⟨⟨Z546,Z4681,Z546,Z546⟩,⟨(R u74 Z1328 74),(R Z5309 u127 127),(R u74 Z1328 74),(R u74 Z1328 74)⟩,⟨Z2459,Z5864,Z2459,Z2459⟩,Z3575⟩,⟨⟨Z780,(R Z4827 u102 102),Z780,Z780⟩,⟨Z1562,Z5435,Z1562,Z1562⟩,⟨Z2677,Z6964,Z2677,Z2677⟩,Z3827⟩,⟨⟨Z969,Z4940,Z969,Z969⟩,⟨Z1824,(R (R Z5607 u102 102) u127 127),Z1824,Z1824⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z7488 u116 116),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,Z4110⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4191,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z1002 84),Z4947,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1835,Z5629,Z1835,Z1835⟩,⟨Z2913,(R Z7524 u28 28),Z2913,Z2913⟩⟩,⟨⟨(R u71 Z322 71),Z4443,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1163 71),(R Z5053 u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2078 u102 102),(R Z5738 u102 102),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨Z3352,(R Z7823 u108 108),Z3352,Z3352⟩⟩,⟨⟨(R u74 Z573 74),(R Z4690 u127 127),(R u74 Z573 74),(R u74 Z573 74)⟩,⟨(R Z1362 u28 28),(R Z5316 u102 102),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2472,Z5869,Z2472,Z2472⟩,Z3615⟩,⟨⟨Z791,(R Z4838 u102 102),Z791,Z791⟩,⟨(R Z1579 u29 29),Z5446,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2719,(R Z6980 u116 116),Z2719,Z2719⟩,Z3833⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4246,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1051 93),Z4983,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1914,(R Z5656 u102 102),Z1914,Z1914⟩,⟨(R u121 Z2957 121),(R Z7594 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4506,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1203 u20 20),Z5216,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2261,Z5819,Z2261,Z2261⟩,Z3425⟩,⟨⟨(R u93 Z641 93),Z4736,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1392,Z5356,Z1392,Z1392⟩,⟨(R u57 Z2518 57),(R Z6783 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3677⟩,⟨⟨Z810,(R (R Z4858 u102 102) u127 127),Z810,Z810⟩,⟨Z1639,Z5481,Z1639,Z1639⟩,⟨(R Z2770 u125 125),(R Z7217 u28 28),(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z3882⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4291,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5001 u127 127),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1993 7),Z5689,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3071,(R Z7714 u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z398 1),(R Z4547 u102 102),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1226 84),(R Z5257 u127 127),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z5835,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3475⟩,⟨⟨(R u7 Z710 7),Z4777,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u84 Z1438 84),Z5391,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R (R Z2586 u34 34) u54 54) u58 58),(R Z6843 u28 28),(R (R (R Z2586 u34 34) u54 54) u58 58),(R (R (R Z2586 u34 34) u54 54) u58 58)⟩,Z3757⟩,⟨⟨Z859,Z4891,Z859,Z859⟩,⟨(R u98 (R u65 Z1689 65) 98),Z5497,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨Z2836,Z7277,Z2836,Z2836⟩,Z4017⟩⟩,⟨⟨⟨Z272,Z4342,Z272,Z272⟩,⟨Z1125,Z5037,Z1125,Z1125⟩,⟨Z2041,Z5705,Z2041,Z2041⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7758 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u74 (R Z487 u66 66) 74),Z4657,(R u74 (R Z487 u66 66) 74),(R u74 (R Z487 u66 66) 74)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5293,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2429,(R Z5852 u127 127),Z2429,Z2429⟩,Z3545⟩,⟨⟨(R u71 Z748 71),(R Z4798 u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z5407 u127 127),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R Z2661 u116 116),(R Z6881 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3801⟩,⟨⟨Z917,Z4925,Z917,Z917⟩,⟨(R u107 Z1793 107),Z5594,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R Z2873 u127 127),(R Z7448 u28 28),(R Z2873 u127 127),(R Z2873 u127 127)⟩,Z4069⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4206,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z1010 84),Z4954,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1839 u34 34),Z5638,(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨(R Z2925 u116 116),(R Z7553 u108 108),(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨(R u71 Z330 71),Z4462,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1171 71),Z5196,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2082 u102 102),(R (R Z5742 u102 102) u127 127),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨Z3359,(R Z7829 u108 108),Z3359,Z3359⟩⟩,⟨⟨(R u74 Z584 74),(R Z4706 u127 127),(R u74 Z584 74),(R u74 Z584 74)⟩,⟨(R Z1366 u28 28),Z5323,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2490,Z6724,Z2490,Z2490⟩,Z3619⟩,⟨⟨Z798,Z4844,Z798,Z798⟩,⟨Z1584,Z5450,Z1584,Z1584⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6996 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3858⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4263,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u93 Z1058 93),Z4987,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R (R Z1922 u69 69) u102 102),(R Z5660 u102 102),(R (R Z1922 u69 69) u102 102),(R (R Z1922 u69 69) u102 102)⟩,⟨(R u57 Z3019 57),(R Z7614 u108 108),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4525 u102 102),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1210,Z5235,Z1210,Z1210⟩,⟨(R (R Z2266 u42 42) u43 43),Z5823,(R (R Z2266 u42 42) u43 43),(R (R Z2266 u42 42) u43 43)⟩,Z3441⟩,⟨⟨Z654,Z4743,Z654,Z654⟩,⟨Z1423,Z5360,Z1423,Z1423⟩,⟨(R u121 Z2541 121),(R Z6802 u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3692⟩,⟨⟨(R u1 Z823 1),Z4879,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1643,Z5485,Z1643,Z1643⟩,⟨(R u126 Z2807 126),(R Z7225 u116 116),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3911⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4302,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1104,(R Z5007 u102 102),Z1104,Z1104⟩,⟨(R u71 Z2007 71),Z5693,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z7729 u108 108),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z4627,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨Z1235,(R Z5263 u102 102),Z1235,Z1235⟩,⟨(R u62 (R u46 Z2364 46) 62),Z5839,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3501⟩,⟨⟨(R u7 Z719 7),Z4782,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u93 Z1476 93),Z5395,(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨(R (R Z2608 u116 116) u122 122),Z6849,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,Z3774⟩,⟨⟨Z882,Z4895,Z882,Z882⟩,⟨(R u65 Z1701 65),Z5501,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2842,(R (R Z7288 u108 108) u116 116),Z2842,Z2842⟩,Z4026⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u102 102),Z4358,(R (R (R Z296 u66 66) u69 69) u102 102),(R (R (R Z296 u66 66) u69 69) u102 102)⟩,⟨Z1129,(R Z5041 u127 127),Z1129,Z1129⟩,⟨Z2047,(R Z5726 u102 102),Z2047,Z2047⟩,⟨(R u126 Z3303 126),(R (R Z7763 u28 28) u108 108),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z515 u43 43),Z4663,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),(R Z5297 u127 127),(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58)⟩,⟨(R u107 Z2438 107),(R Z5856 u127 127),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3563⟩,⟨⟨Z761,Z4806,Z761,Z761⟩,⟨(R u126 Z1539 126),Z5412,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2665,(R Z6930 u116 116),Z2665,Z2665⟩,Z3808⟩,⟨⟨(R Z942 u20 20),Z4932,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u107 Z1799 107),(R Z5600 u102 102),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2878,(R Z7459 u116 116),Z2878,Z2878⟩,(R Z4079 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4221,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R u84 Z1019 84) u116 116),Z4960,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u98 Z1857 98),(R Z5642 u127 127),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R Z2929 u116 116),(R Z7568 u28 28),(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩,⟨⟨Z334,Z4485,Z334,Z334⟩,⟨Z1182,Z5202,Z1182,Z1182⟩,⟨(R u107 Z2234 107),(R Z5747 u102 102),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3384,(R Z7839 u108 108),Z3384,Z3384⟩⟩,⟨⟨(R Z620 u29 29),(R Z4719 u127 127),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1374,(R Z5341 u102 102),Z1374,Z1374⟩,⟨(R (R Z2503 u108 108) u110 110),Z6753,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,Z3645⟩,⟨⟨Z802,(R Z4848 u127 127),Z802,Z802⟩,⟨Z1606,(R Z5456 u102 102),Z1606,Z1606⟩,⟨Z2755,Z7016,Z2755,Z2755⟩,Z3862⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4270 u102 102),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1076,(R Z4991 u102 102),Z1076,Z1076⟩,⟨(R u46 Z1939 46),Z5681,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u57 Z3031 57),(R (R Z7628 u108 108) u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4530 u102 102),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1217,(R Z5247 u102 102),Z1217,Z1217⟩,⟨(R u46 Z2304 46),(R Z5827 u127 127),(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3449⟩,⟨⟨Z680,Z4747,Z680,Z680⟩,⟨(R u84 Z1428 84),(R Z5366 u102 102),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u121 Z2548 121),(R Z6816 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3725⟩,⟨⟨(R u65 Z843 65),Z4883,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1653,Z5489,Z1653,Z1653⟩,⟨(R Z2821 u102 102),(R Z7252 u28 28),(R Z2821 u102 102),(R Z2821 u102 102)⟩,Z3985⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4310 u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1109,(R (R Z5011 u102 102) u127 127),Z1109,Z1109⟩,⟨(R u71 Z2016 71),(R Z5697 u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R Z3121 u108 108) u116 116) u122 122),(R (R Z7737 u28 28) u108 108),(R (R (R Z3121 u108 108) u116 116) u122 122),(R (R (R Z3121 u108 108) u116 116) u122 122)⟩⟩,⟨⟨(R u74 Z467 74),Z4643,(R u74 Z467 74),(R u74 Z467 74)⟩,⟨(R u57 Z1251 57),(R (R Z5267 u102 102) u127 127),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2409,Z5844,Z2409,Z2409⟩,Z3519⟩,⟨⟨(R u7 Z725 7),Z4787,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u93 Z1485 93),Z5399,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2623,(R Z6867 u116 116),Z2623,Z2623⟩,Z3780⟩,⟨⟨(R u84 Z892 84),Z4899,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u106 (R u98 Z1746 98) 106),(R Z5505 u127 127),(R u106 (R u98 Z1746 98) 106),(R u106 (R u98 Z1746 98) 106)⟩,⟨Z2852,(R (R Z7358 u28 28) u108 108),Z2852,Z2852⟩,Z4038⟩⟩,⟨⟨⟨(R u7 Z308 7),(R Z4367 u127 127),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1139 7),Z5045,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2061,(R Z5730 u102 102),Z2061,Z2061⟩,⟨(R Z3315 u127 127),(R (R Z7768 u28 28) u116 116),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u107 Z535 107),(R Z4671 u127 127),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u74 Z1322 74),Z5305,(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨(R u46 Z2455 46),Z5860,(R u46 Z2455 46),(R u46 Z2455 46)⟩,Z3570⟩,⟨⟨Z774,Z4811,Z774,Z774⟩,⟨(R u126 Z1546 126),(R Z5416 u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2671,Z6958,Z2671,Z2671⟩,Z3824⟩,⟨⟨(R u84 Z948 84),(R Z4936 u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1814,(R Z5604 u102 102),Z1814,Z1814⟩,⟨Z2897,(R Z7477 u116 116),Z2897,Z2897⟩,Z4102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4231,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1023,Z4964,Z1023,Z1023⟩,⟨Z1893,Z5648,Z1893,Z1893⟩,⟨(R u57 Z2945 57),(R Z7590 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4498,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1196,Z5210,Z1196,Z1196⟩,⟨(R (R u107 (R Z2239 u105 105) 107) u108 108),(R (R Z5751 u102 102) u127 127),(R (R u107 (R Z2239 u105 105) 107) u108 108),(R (R u107 (R Z2239 u105 105) 107) u108 108)⟩,⟨Z3390,(R Z7848 u116 116),Z3390,Z3390⟩⟩,⟨⟨(R u93 Z631 93),(R Z4727 u127 127),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1388,Z5348,Z1388,Z1388⟩,⟨(R u57 Z2509 57),(R Z6762 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3656⟩,⟨⟨Z806,(R Z4854 u102 102),Z806,Z806⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5460 u102 102),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2764,(R (R Z7032 u108 108) u116 116),Z2764,Z2764⟩,Z3868⟩⟩,⟨⟨⟨Z141,Z4285,Z141,Z141⟩,⟨Z1088,Z4997,Z1088,Z1088⟩,⟨(R u7 Z1986 7),Z5685,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z3048 121),(R Z7688 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4539 u102 102),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1222,Z5253,Z1222,Z1222⟩,⟨(R (R (R Z2342 u105 105) u110 110) u125 125),(R Z5831 u127 127),(R (R (R Z2342 u105 105) u110 110) u125 125),(R (R (R Z2342 u105 105) u110 110) u125 125)⟩,Z3469⟩,⟨⟨(R u74 Z690 74),Z4771,(R u74 Z690 74),(R u74 Z690 74)⟩,⟨Z1432,(R Z5370 u102 102),Z1432,Z1432⟩,⟨Z2560,Z6832,Z2560,Z2560⟩,Z3750⟩,⟨⟨(R u65 Z851 65),Z4887,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1657,(R Z5493 u127 127),Z1657,Z1657⟩,⟨Z2830,Z7258,Z2830,Z2830⟩,Z4001⟩⟩,⟨⟨⟨Z268,Z4323,Z268,Z268⟩,⟨Z1119,Z5032,Z1119,Z1119⟩,⟨(R u71 Z2022 71),(R Z5701 u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3208 126),(R (R Z7750 u28 28) u108 108),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u106 (R u74 Z476 74) 106),Z4650,(R u106 (R u74 Z476 74) 106),(R u106 (R u74 Z476 74) 106)⟩,⟨(R u121 Z1271 121),Z5288,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2423 u43 43),Z5848,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3528⟩,⟨⟨(R u71 Z740 71),Z4793,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R u93 Z1496 93) u125 125),Z5403,(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨Z2651,(R Z6876 u116 116),Z2651,Z2651⟩,Z3789⟩,⟨⟨(R u84 Z901 84),(R Z4903 u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1787 u43 43),Z5590,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2858,(R Z7421 u116 116),Z2858,Z2858⟩,Z4058⟩⟩,⟨⟨⟨(R u7 Z317 7),(R Z4427 u102 102),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1148 7),Z5049,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2074,(R Z5734 u102 102),Z2074,Z2074⟩,⟨Z3335,(R Z7789 u116 116),Z3335,Z3335⟩⟩,⟨⟨Z551,Z4682,Z551,Z551⟩,⟨(R Z1336 u122 122),Z5310,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2461,(R Z5865 u127 127),Z2461,Z2461⟩,Z3579⟩,⟨⟨Z782,Z4831,Z782,Z782⟩,⟨Z1563,Z5437,Z1563,Z1563⟩,⟨Z2678,Z6965,Z2678,Z2678⟩,Z3828⟩,⟨⟨(R u84 Z997 84),(R Z4941 u102 102),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1825,Z5625,Z1825,Z1825⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z7491 u28 28),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩,Z4111⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4194,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z1004 84),Z4948,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1836,Z5630,Z1836,Z1836⟩,⟨Z2914,(R (R Z7527 u28 28) u108 108),Z2914,Z2914⟩⟩,⟨⟨(R u71 Z327 71),Z4447,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1165 71),Z5054,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2079 u102 102),(R Z5739 u102 102),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨Z3353,(R Z7825 u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u74 Z574 74),(R Z4691 u127 127),(R u74 Z574 74),(R u74 Z574 74)⟩,⟨(R Z1363 u28 28),Z5319,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2479 u64 64),(R Z5870 u127 127),(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3616⟩,⟨⟨Z794,Z4841,Z794,Z794⟩,⟨(R u93 Z1580 93),Z5447,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2735,(R Z6990 u116 116),Z2735,Z2735⟩,Z3837⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4247,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1053,Z4984,Z1053,Z1053⟩,⟨(R (R Z1919 u69 69) u102 102),(R Z5657 u102 102),(R (R Z1919 u69 69) u102 102),(R (R Z1919 u69 69) u102 102)⟩,⟨(R u121 Z2962 121),(R (R Z7595 u28 28) u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4510 u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1205 u20 20),Z5217,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2262,Z5820,Z2262,Z2262⟩,Z3427⟩,⟨⟨(R u93 Z644 93),Z4738,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1393,Z5357,Z1393,Z1393⟩,⟨Z2530,Z6786,Z2530,Z2530⟩,Z3689⟩,⟨⟨Z811,Z4876,Z811,Z811⟩,⟨Z1640,Z5482,Z1640,Z1640⟩,⟨(R Z2771 u125 125),Z7218,(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3883⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4294,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5004 u102 102),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1995 7),Z5690,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z7716 u116 116),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4551 u102 102) u127 127),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u84 Z1227 84),(R Z5260 u102 102),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z5836 u127 127),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,Z3489⟩,⟨⟨(R u7 Z713 7),Z4778,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1439,Z5392,Z1439,Z1439⟩,⟨Z2593,(R (R Z6844 u28 28) u108 108),Z2593,Z2593⟩,Z3762⟩,⟨⟨Z864,Z4892,Z864,Z864⟩,⟨(R u98 (R u65 Z1692 65) 98),(R Z5498 u127 127),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨Z2838,(R Z7281 u116 116),Z2838,Z2838⟩,Z4018⟩⟩,⟨⟨⟨Z287,Z4343,Z287,Z287⟩,⟨Z1126,Z5038,Z1126,Z1126⟩,⟨Z2042,(R Z5706 u127 127),Z2042,Z2042⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z7759 u28 28) u108 108),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z493,Z4658,Z493,Z493⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5294,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2431,Z5853,Z2431,Z2431⟩,Z3546⟩,⟨⟨(R u71 Z749 71),Z4801,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5409,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R Z2662 u116 116),(R Z6883 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3803⟩,⟨⟨(R Z938 u20 20),(R Z4926 u102 102),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1794,Z5595,Z1794,Z1794⟩,⟨(R Z2875 u127 127),(R (R Z7449 u28 28) u108 108),(R Z2875 u127 127),(R Z2875 u127 127)⟩,Z4071⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4207,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z1013 84),(R Z4955 u102 102),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z1844 u34 34),Z5639,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨(R Z2926 u116 116),(R (R Z7562 u108 108) u116 116),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u71 Z331 71),Z4463,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1172 71),(R Z5197 u102 102),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2105 u42 42) u43 43),(R Z5744 u102 102),(R (R Z2105 u42 42) u43 43),(R (R Z2105 u42 42) u43 43)⟩,⟨Z3373,(R Z7830 u116 116),Z3373,Z3373⟩⟩,⟨⟨(R u74 Z586 74),Z4711,(R u74 Z586 74),(R u74 Z586 74)⟩,⟨Z1370,Z5324,Z1370,Z1370⟩,⟨Z2500,(R Z6727 u108 108),Z2500,Z2500⟩,Z3620⟩,⟨⟨Z799,Z4845,Z799,Z799⟩,⟨(R u93 Z1590 93),Z5451,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z6997 u28 28) u108 108),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3859⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4266,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u93 Z1064 93),Z4988,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u46 Z1926 46),(R Z5661 u102 102),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u57 Z3020 57),(R Z7616 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4526 u102 102),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1212,(R Z5236 u102 102),Z1212,Z1212⟩,⟨Z2295,Z5824,Z2295,Z2295⟩,Z3443⟩,⟨⟨(R u46 Z667 46),Z4744,(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R u84 Z1425 84),Z5361,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u121 Z2542 121),(R Z6808 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3696⟩,⟨⟨(R u1 Z825 1),Z4880,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1644,Z5486,Z1644,Z1644⟩,⟨(R u126 Z2809 126),(R Z7244 u108 108),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3974⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4303,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨Z1105,(R Z5008 u102 102),Z1105,Z1105⟩,⟨(R u71 Z2010 71),Z5694,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R Z3118 u108 108) u116 116) u122 122),(R Z7732 u116 116),(R (R (R Z3118 u108 108) u116 116) u122 122),(R (R (R Z3118 u108 108) u116 116) u122 122)⟩⟩,⟨⟨(R u65 Z424 65),Z4631,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1239 57),(R Z5264 u102 102),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z5840,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3503⟩,⟨⟨(R u7 Z720 7),(R Z4783 u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u93 Z1478 93),(R Z5396 u127 127),(R u93 Z1478 93),(R u93 Z1478 93)⟩,⟨Z2613,Z6864,Z2613,Z2613⟩,Z3775⟩,⟨⟨(R Z887 u20 20),Z4896,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u65 Z1704 65),(R Z5502 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2843,(R Z7292 u116 116),Z2843,Z2843⟩,Z4027⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u102 102),Z4359,(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,⟨(R u7 Z1132 7),Z5042,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2052,(R Z5727 u102 102),Z2052,Z2052⟩,⟨(R u126 Z3304 126),(R (R (R Z7764 u28 28) u108 108) u116 116),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R Z519 u43 43),Z4666,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R (R Z1312 u10 10) u28 28) u58 58),Z5300,(R (R (R Z1312 u10 10) u28 28) u58 58),(R (R (R Z1312 u10 10) u28 28) u58 58)⟩,⟨(R u107 Z2440 107),Z5857,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3564⟩,⟨⟨Z770,Z4807,Z770,Z770⟩,⟨(R u126 Z1541 126),Z5413,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2667,Z6931,Z2667,Z2667⟩,Z3809⟩,⟨⟨(R u84 Z944 84),Z4933,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u107 Z1802 107),(R Z5601 u102 102),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2884,Z7469,Z2884,Z2884⟩,Z4093⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4223,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R u84 Z1020 84) u116 116),Z4961,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R (R Z1869 u108 108) u116 116),Z5643,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R Z2930 u116 116),Z7577,(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨(R u7 Z335 7),Z4486,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1184,Z5203,Z1184,Z1184⟩,⟨(R (R u107 (R Z2236 u105 105) 107) u108 108),(R Z5748 u102 102),(R (R u107 (R Z2236 u105 105) 107) u108 108),(R (R u107 (R Z2236 u105 105) 107) u108 108)⟩,⟨Z3385,(R (R Z7844 u108 108) u116 116),Z3385,Z3385⟩⟩,⟨⟨Z621,Z4722,Z621,Z621⟩,⟨Z1379,Z5344,Z1379,Z1379⟩,⟨(R Z2504 u110 110),(R Z6754 u28 28),(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3647⟩,⟨⟨Z803,(R Z4851 u102 102),Z803,Z803⟩,⟨Z1614,(R Z5457 u102 102),Z1614,Z1614⟩,⟨Z2757,(R Z7020 u116 116),Z2757,Z2757⟩,Z3863⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4271 u102 102),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1077,Z4994,Z1077,Z1077⟩,⟨(R (R Z1947 u34 34) u54 54),Z5682,(R (R Z1947 u34 34) u54 54),(R (R Z1947 u34 34) u54 54)⟩,⟨(R u57 Z3033 57),(R Z7632 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4531 u102 102),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u84 Z1219 84),Z5250,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2310,Z5828,Z2310,Z2310⟩,Z3452⟩,⟨⟨(R u74 Z683 74),Z4749,(R u74 Z683 74),(R u74 Z683 74)⟩,⟨(R u84 Z1429 84),(R Z5367 u102 102),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u121 Z2550 121),Z6822,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3727⟩,⟨⟨(R u65 Z845 65),Z4884,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1654,Z5490,Z1654,Z1654⟩,⟨Z2825,(R (R Z7253 u28 28) u108 108),Z2825,Z2825⟩,Z3987⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4311 u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1112,Z5029,Z1112,Z1112⟩,⟨(R u71 Z2018 71),Z5698,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R Z3123 u108 108) u116 116) u122 122),(R (R Z7739 u28 28) u116 116),(R (R (R Z3123 u108 108) u116 116) u122 122),(R (R (R Z3123 u108 108) u116 116) u122 122)⟩⟩,⟨⟨(R u106 (R u74 Z470 74) 106),(R Z4646 u127 127),(R u106 (R u74 Z470 74) 106),(R u106 (R u74 Z470 74) 106)⟩,⟨(R u121 Z1265 121),Z5285,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2411,Z5845,Z2411,Z2411⟩,Z3521⟩,⟨⟨(R u71 Z733 71),(R Z4788 u102 102),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u93 Z1487 93),Z5400,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2632,Z6868,Z2632,Z2632⟩,Z3783⟩,⟨⟨(R u84 Z894 84),(R Z4900 u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u106 (R u98 Z1752 98) 106),Z5506,(R u106 (R u98 Z1752 98) 106),(R u106 (R u98 Z1752 98) 106)⟩,⟨Z2854,(R (R Z7360 u28 28) u116 116),Z2854,Z2854⟩,Z4042⟩⟩,⟨⟨⟨(R u7 Z309 7),Z4421,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1141 7),(R Z5046 u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2062,(R (R Z5731 u102 102) u127 127),Z2062,Z2062⟩,⟨Z3318,(R Z7778 u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u107 Z538 107),Z4674,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1325,(R Z5306 u127 127),Z1325,Z1325⟩,⟨(R u46 Z2456 46),(R Z5861 u127 127),(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3572⟩,⟨⟨Z777,(R Z4812 u127 127),Z777,Z777⟩,⟨Z1553,(R Z5417 u127 127),Z1553,Z1553⟩,⟨Z2672,Z6959,Z2672,Z2672⟩,Z3825⟩,⟨⟨(R u84 Z950 84),Z4937,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1818,(R Z5605 u102 102),Z1818,Z1818⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z7479 u108 108),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,Z4103⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4234,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1044 u29 29),(R Z4965 u127 127),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1894,Z5650,Z1894,Z1894⟩,⟨(R u57 Z2946 57),(R Z7591 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z339 7),Z4501,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1197,(R Z5211 u102 102),Z1197,Z1197⟩,⟨(R u107 (R Z2241 u105 105) 107),(R (R Z5752 u102 102) u127 127),(R u107 (R Z2241 u105 105) 107),(R u107 (R Z2241 u105 105) 107)⟩,⟨Z3397,(R (R Z7849 u108 108) u116 116),Z3397,Z3397⟩⟩,⟨⟨Z632,(R Z4730 u127 127),Z632,Z632⟩,⟨Z1389,Z5349,Z1389,Z1389⟩,⟨(R u57 Z2512 57),Z6772,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3658⟩,⟨⟨Z807,(R Z4855 u102 102),Z807,Z807⟩,⟨Z1633,(R Z5461 u102 102),Z1633,Z1633⟩,⟨(R Z2766 u125 125),(R Z7036 u116 116),(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3875⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4286,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1097 u30 30),Z4998,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u7 Z1987 7),(R Z5686 u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7692 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4542 u102 102),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1223,Z5254,Z1223,Z1223⟩,⟨(R (R (R Z2344 u105 105) u110 110) u125 125),Z5832,(R (R (R Z2344 u105 105) u110 110) u125 125),(R (R (R Z2344 u105 105) u110 110) u125 125)⟩,Z3470⟩,⟨⟨(R Z702 u110 110),Z4772,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u84 Z1434 84),(R Z5371 u102 102),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R (R Z2581 u34 34) u54 54) u58 58),(R Z6835 u108 108),(R (R (R Z2581 u34 34) u54 54) u58 58),(R (R (R Z2581 u34 34) u54 54) u58 58)⟩,Z3753⟩,⟨⟨(R u65 Z853 65),(R Z4888 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1658,Z5494,Z1658,Z1658⟩,⟨Z2832,Z7264,Z2832,Z2832⟩,Z4002⟩⟩,⟨⟨⟨Z269,(R Z4326 u102 102),Z269,Z269⟩,⟨Z1121,Z5033,Z1121,Z1121⟩,⟨(R u71 Z2023 71),Z5702,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R (R Z7752 u28 28) u116 116),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u106 (R u74 Z479 74) 106),Z4651,(R u106 (R u74 Z479 74) 106),(R u106 (R u74 Z479 74) 106)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5289,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2425,(R Z5849 u127 127),Z2425,Z2425⟩,Z3530⟩,⟨⟨(R u71 Z742 71),Z4794,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R u93 Z1497 93) u125 125),Z5404,(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨Z2656,(R Z6878 u108 108),Z2656,Z2656⟩,Z3793⟩,⟨⟨(R u84 Z903 84),Z4921,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1788,Z5591,Z1788,Z1788⟩,⟨Z2863,(R Z7434 u28 28),Z2863,Z2863⟩,Z4059⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4439,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1149 7),(R Z5050 u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2075,(R Z5735 u102 102),Z2075,Z2075⟩,⟨Z3339,Z7790,Z3339,Z3339⟩⟩,⟨⟨Z553,Z4683,Z553,Z553⟩,⟨Z1341,(R Z5311 u127 127),Z1341,Z1341⟩,⟨Z2463,Z5866,Z2463,Z2463⟩,Z3611⟩,⟨⟨Z783,Z4832,Z783,Z783⟩,⟨Z1571,Z5439,Z1571,Z1571⟩,⟨Z2680,(R Z6969 u116 116),Z2680,Z2680⟩,Z3829⟩,⟨⟨(R u84 Z998 84),Z4944,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1826,Z5626,Z1826,Z1826⟩,⟨Z2907,(R Z7508 u108 108),Z2907,Z2907⟩,Z4114⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33848 ok33848)
