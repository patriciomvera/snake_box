import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s19955 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 131948911755288) (lf 90117) (lf 90117)) (node (lf 12416589991) (lf 1035927976699150390) (lf 12416589991) (lf 12416589991)) (node (lf 7449731143) (lf 891809489148756016) (lf 7449731143) (lf 7449731143)) (lf 3211529)) (node (node (lf 11610988677) (lf 94563771711516) (lf 11610988677) (lf 11610988677)) (node (lf 16174686383) (lf 1117018059967332438) (lf 16174686383) (lf 16174686383)) (lf 69825498701911) (lf 3195211)) (node (node (lf 46732801155093) (lf 125351037239324) (lf 46732801155093) (lf 46732801155093)) (node (lf 1116998273120780468) (lf 8781442887394336833544) (lf 1116998273120780468) (lf 1116998273120780468)) (lf 66527500755045) (lf 3416479)) (node (node (lf 14966579351) (lf 8633895980591412068404) (lf 14966579351) (lf 14966579351)) (node (lf 8338874188302428700867) (lf 720657310145576980) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 16175186096) (lf 1053941278180196404))) (node (node (node (lf 1335435) (lf 98961818288152) (lf 1335435) (lf 1335435)) (node (lf 15772000427) (lf 105558888316992) (lf 15772000427) (lf 15772000427)) (node (lf 131955422773392) (lf 891817186803892286) (lf 131955422773392) (lf 131955422773392)) (lf 3277079)) (node (node (lf 1302667) (lf 1035926877187244060) (lf 1302667) (lf 1302667)) (node (lf 1482931) (lf 9372026978707803340900) (lf 1482931) (lf 1482931)) (lf 1859683) (lf 3473755)) (node (node (lf 819742003734659206) (lf 1144042956669141020) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1564735) (lf 8191246156226359771144) (lf 1564735) (lf 1564735)) (lf 13355938164155175485482) (lf 136347495104523)) (node (node (lf 2617548835) (lf 1035926877187506228) (lf 2617548835) (lf 2617548835)) (node (lf 1035941177349128326) (lf 828750302432985110) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 135255098540210) (lf 1116998268757737483))) (node (node (node (lf 11074084997) (lf 1026926274868150296) (lf 11074084997) (lf 11074084997)) (node (lf 96768634470540) (lf 9150611986836148224064) (lf 96768634470540) (lf 96768634470540)) (node (lf 103367511432038939215151174) (lf 114356189331536) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3211559)) (node (node (lf 3288473609) (lf 105558888153116) (lf 3288473609) (lf 3288473609)) (node (lf 1499191) (lf 5682272789415183171592) (lf 1499191) (lf 1499191)) (lf 57731139018789) (lf 3506533)) (node (node (lf 1269787) (lf 7084369473998944649260) (lf 1269787) (lf 1269787)) (node (lf 140200686117023) (lf 7010429357724455305228) (lf 140200686117023) (lf 140200686117023)) (lf 61030076833839) (lf 126450682527755)) (node (node (lf 10773348927599370608674) (lf 1116991671688183860) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 7046995977) (lf 7305793443383040573466) (lf 7046995977) (lf 7046995977)) (lf 17114783927) (lf 136348770959450))) (node (node (node (lf 1630343) (lf 139646433148952) (lf 1630343) (lf 1630343)) (node (lf 16040468655) (lf 1080989262411497556) (lf 16040468655) (lf 16040468655)) (lf 53332287332377) (lf 3408183)) (node (node (lf 1543675923) (lf 136347495596060) (lf 1543675923) (lf 1543675923)) (node (lf 135801968320663) (lf 6272631650169745866760) (lf 135801968320663) (lf 135801968320663)) (lf 61029808136231) (lf 3441009)) (node (node (lf 4228128799) (lf 1116987273641623596) (lf 4228128799) (lf 4228128799)) (node (lf 106115691323553) (lf 765688909446594572) (lf 106115691323553) (lf 106115691323553)) (lf 9372026984762366017742) (lf 94564040146955)) (node (node (lf 125905692565637) (lf 8855491096656953032756) (lf 125905692565637) (lf 125905692565637)) (node (lf 13624713357) (lf 936836690403262496) (lf 13624713357) (lf 13624713357)) (lf 1720444884563509310) (lf 1117019160754192486)))) (node (node (node (node (lf 286731) (lf 819749693805658136) (lf 286731) (lf 286731)) (node (lf 12416491657) (lf 1116992771199811638) (lf 12416491657) (lf 12416491657)) (node (lf 14966989007) (lf 936856486981271620) (lf 14966989007) (lf 14966989007)) (lf 3178765)) (node (node (lf 647185) (lf 1035922479140667420) (lf 647185) (lf 647185)) (node (lf 16174686381) (lf 1117024657037197398) (lf 16174686381) (lf 16174686381)) (lf 69825364418639) (lf 3391829)) (node (node (lf 98966046916740) (lf 136347495694364) (lf 98966046916740) (lf 98966046916740)) (node (lf 12013887643) (lf 101164197281800) (lf 12013887643) (lf 12013887643)) (lf 8121032807) (lf 3441023)) (node (node (lf 35736342732825) (lf 864790090273521716) (lf 35736342732825) (lf 35736342732825)) (node (lf 6778691653) (lf 7674593213570546450452) (lf 6778691653) (lf 6778691653)) (lf 974947) (lf 100061195714567))) (node (node (node (lf 7158066364012550996100) (lf 1035926877187244056) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3288703019) (lf 1116998268757901376) (lf 3288703019) (lf 3288703019)) (node (lf 5704933395) (lf 7674737355146901635140) (lf 5704933395) (lf 5704933395)) (lf 3490073)) (node (node (lf 1433735) (lf 1144013269854748700) (lf 1433735) (lf 1433735)) (node (lf 12282388643) (lf 9150666053121420951658) (lf 12282388643) (lf 12282388643)) (lf 6778806307) (lf 3342687)) (node (node (lf 819742003734659206) (lf 6715425585324827770924) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 69823216672799) (lf 936823495189987336) (lf 69823216672799) (lf 69823216672799)) (lf 130857656139978) (lf 98965106622492)) (node (node (lf 6644097059) (lf 1144013269855010868) (lf 6644097059) (lf 6644097059)) (node (lf 4765294601) (lf 8191102048734865047574) (lf 4765294601) (lf 4765294601)) (lf 8121147479) (lf 136347495596043))) (node (node (node (lf 13221601413) (lf 1144019866924613656) (lf 13221601413) (lf 13221601413)) (node (lf 3288719403) (lf 9150666030031676768320) (lf 3288719403) (lf 3288719403)) (lf 53332287348821) (lf 3326247)) (node (node (lf 5436219409) (lf 1035933474257109020) (lf 5436219409) (lf 5436219409)) (node (lf 11437260579116744491030) (lf 7305586267904576503816) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 15369781444) (lf 3342697)) (node (node (lf 86871821664394) (lf 864785692092792876) (lf 86871821664394) (lf 86871821664394)) (node (lf 17114325167) (lf 7674512144379207122956) (lf 17114325167) (lf 17114325167)) (lf 132507192090831) (lf 131948911755275)) (node (node (lf 11611185315) (lf 1053941275965521972) (lf 11611185315) (lf 11611185315)) (node (lf 7047159817) (lf 747685504979615776) (lf 7047159817) (lf 7047159817)) (lf 206716307161192) (lf 136347495694347))) (node (node (node (lf 1138699) (lf 125351037239320) (lf 1138699) (lf 1138699)) (node (lf 12819226791) (lf 1080990361923141716) (lf 12819226791) (lf 12819226791)) (lf 8120967257) (lf 3309887)) (node (node (lf 10403094675) (lf 125351037157404) (lf 10403094675) (lf 10403094675)) (node (lf 9076626847213796245654) (lf 6272640657369000624136) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 108203214782563297027211302) (lf 3391859)) (node (node (lf 6375596059) (lf 1080958476085805100) (lf 6375596059) (lf 6375596059)) (node (lf 106115624272032) (lf 7453376395475658784780) (lf 106115624272032) (lf 106115624272032)) (lf 9372026984762097385646) (lf 819754091852234763)) (node (node (lf 56628540203047) (lf 9372026952319524274228) (lf 56628540203047) (lf 56628540203047)) (node (lf 1712269) (lf 7453277329477995986980) (lf 1712269) (lf 1712269)) (lf 140204243271902) (lf 1117024658312331376)))) (node (node (node (node (lf 77978150488493595035746308) (lf 94564442800152) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 101166211170440) (lf 8486529194683838267446) (lf 101166211170440) (lf 101166211170440)) (node (lf 16040714443) (lf 108864000032838) (lf 16040714443) (lf 16040714443)) (lf 3211535)) (node (node (lf 647199) (lf 1144008871808172060) (lf 647199) (lf 647199)) (node (lf 12953460881) (lf 1080989262411497568) (lf 12953460881) (lf 12953460881)) (lf 17047478430) (lf 3539285)) (node (node (lf 1237015) (lf 1117018059967332380) (lf 1237015) (lf 1237015)) (node (lf 11946770586) (lf 8191210127429340741640) (lf 11946770586) (lf 11946770586)) (lf 8121098345) (lf 94567328481304)) (node (node (lf 87046201075363972919787536) (lf 8486367063997741006900) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1630279) (lf 882786896731209748) (lf 1630279) (lf 1630279)) (lf 679987) (lf 1026920777309929483))) (node (node (node (lf 2483101701) (lf 1144013269854748696) (lf 2483101701) (lf 2483101701)) (node (lf 26941055082509) (lf 1116998268757917760) (lf 26941055082509) (lf 26941055082509)) (node (lf 1531272257522516036) (lf 936856481612562500) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3244315)) (node (node (lf 1695919) (lf 100061598367772) (lf 1695919) (lf 1695919)) (node (lf 1482805) (lf 6272523563778688778248) (lf 1482805) (lf 1482805)) (lf 15772459235) (lf 3473761)) (node (node (lf 18143619768329) (lf 810742496966901804) (lf 18143619768329) (lf 18143619768329)) (node (lf 11732696719070564040734) (lf 5534689831825006821388) (lf 11732696719070564040734) (lf 11732696719070564040734)) (lf 1071985919098699946) (lf 105557411463179)) (node (node (lf 15235113123) (lf 1053941275965440052) (lf 15235113123) (lf 15235113123)) (node (lf 7047159879) (lf 7305793441184017317910) (lf 7047159879) (lf 7047159879)) (lf 8523800631) (lf 126450683002891))) (node (node (node (lf 1105927) (lf 126450682986520) (lf 1105927) (lf 1105927)) (node (lf 3154468903) (lf 128649974693972) (lf 3154468903) (lf 3154468903)) (lf 6510288983) (lf 3391789)) (node (node (lf 10805715081) (lf 1144019866924613660) (lf 10805715081) (lf 10805715081)) (node (lf 11437512784544503480342) (lf 675614717875765256) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 15369535652) (lf 3506539)) (node (node (lf 15944730714125) (lf 8412580083304722071596) (lf 15944730714125) (lf 15944730714125)) (node (lf 9371810785588483047582) (lf 8781316788803793485836) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 140203907735759) (lf 139646432673803)) (node (node (lf 125906229436579) (lf 8486529193584326639668) (lf 125906229436579) (lf 125906229436579)) (node (lf 12175328513094792527882) (lf 101165807894560) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 16712122552) (lf 1080989262411497483))) (node (node (node (lf 614411) (lf 1080989262411497496) (lf 614411) (lf 614411)) (node (lf 62126769446957) (lf 1144042956669141076) (lf 62126769446957) (lf 62126769446957)) (lf 52232909840411) (lf 3522881)) (node (node (lf 12013723795) (lf 136347495612444) (lf 12013723795) (lf 12013723795)) (node (lf 12416639157) (lf 747672310840082440) (lf 12416639157) (lf 12416639157)) (lf 135805726941351) (lf 3375481)) (node (node (lf 10805829787) (lf 8855473077860397006892) (lf 10805829787) (lf 10805829787)) (node (lf 5033746499) (lf 828744804740546580) (lf 5033746499) (lf 5033746499)) (lf 62129856913457) (lf 98961684070411)) (node (node (lf 88859811120685952352403462) (lf 9150449851752004452406) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5436465227) (lf 891803992664358950) (lf 5436465227) (lf 5436465227)) (lf 3195139) (lf 98959536390168)))) (node (node (node (node (lf 1335429) (lf 1144008871808172056) (lf 1335429) (lf 1335429)) (node (lf 10994466657705893576714) (lf 8855473083357955145782) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1712209) (lf 12348883032) (lf 1712209) (lf 1712209)) (lf 3326223)) (node (node (lf 1187975) (lf 98961818288156) (lf 1187975) (lf 1187975)) (node (lf 1466419) (lf 8855473108646722584676) (lf 1466419) (lf 1466419)) (lf 53332689952801) (lf 3490135)) (node (node (lf 84022336846697872777953286) (lf 1117019159478976540) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 532509) (lf 882780300735184904) (lf 532509) (lf 532509)) (lf 1630363545429098570) (lf 9060483096)) (node (node (lf 105563922088080) (lf 9371810779537410097204) (lf 105563922088080) (lf 105563922088080)) (node (lf 113263053914246) (lf 936830092259754004) (lf 113263053914246) (lf 113263053914246)) (lf 2023603) (lf 105562176667712))) (node (node (node (lf 4630683653) (lf 1035927976698888216) (lf 4630683653) (lf 4630683653)) (node (lf 97318390292621) (lf 1116998268757999680) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232775721031) (lf 999907975236354118) (lf 52232775721031) (lf 52232775721031)) (lf 3277089)) (node (node (lf 2214731789) (lf 1080963973643681820) (lf 2214731789) (lf 2214731789)) (node (lf 101716973625493) (lf 828743704423596040) (lf 101716973625493) (lf 101716973625493)) (lf 15504007363) (lf 3375461)) (node (node (lf 48930482233353) (lf 8633886968994110799916) (lf 48930482233353) (lf 48930482233353)) (node (lf 17114341567) (lf 6124985642184786214924) (lf 17114341567) (lf 17114341567)) (lf 69826572574823) (lf 6442680327)) (node (node (lf 55528894341157) (lf 98962489688116) (lf 55528894341157) (lf 55528894341157)) (node (lf 7047094341) (lf 999881586957287446) (lf 7047094341) (lf 7047094341)) (lf 17114800375) (lf 139646433148939))) (node (node (node (lf 581639) (lf 139646433132568) (lf 581639) (lf 581639)) (node (lf 7449600047) (lf 128649974775892) (lf 7449600047) (lf 7449600047)) (lf 5973401625) (lf 3309873)) (node (node (lf 14027071633) (lf 125351037141020) (lf 14027071633) (lf 14027071633)) (node (lf 135802102669463) (lf 7305604282303086018568) (lf 135802102669463) (lf 135802102669463)) (lf 57731273252903) (lf 3309935)) (node (node (lf 10477894764999764770828) (lf 9150449846254446313516) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 4362477601) (lf 720652912099065868) (lf 4362477601) (lf 4362477601)) (lf 131407411994799) (lf 864785695783780396)) (node (node (lf 12148056197) (lf 8634112153373526245428) (lf 12148056197) (lf 12148056197)) (node (lf 1053955576127045770) (lf 7305793446681575456800) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 2089087) (lf 1053968765970890854))) (node (node (node (lf 1663115) (lf 810742494416699420) (lf 1663115) (lf 1663115)) (node (lf 11216124835161333678096) (lf 125351037239382) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 12765570287405265141786) (lf 3260743)) (node (node (lf 7748434236364146507923) (lf 128649974726684) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953526453) (lf 828755799051681800) (lf 12953526453) (lf 12953526453)) (lf 1071983720075411622) (lf 3473785)) (node (node (lf 10671579287) (lf 819754093999734836) (lf 10671579287) (lf 10671579287)) (node (lf 15235326147) (lf 828750302298767380) (lf 15235326147) (lf 15235326147)) (lf 1657386792662138928) (lf 1026919677798285323)) (node (node (lf 8486322024707295297670) (lf 1053942375477051446) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5302214727) (lf 101166478983210) (lf 5302214727) (lf 5302214727)) (lf 3482023) (lf 5771591704))))) (node (node (node (node (node (lf 155653) (lf 136347495137304) (lf 155653) (lf 155653)) (node (lf 12416508041) (lf 1053942375477067830) (lf 12416508041) (lf 12416508041)) (node (lf 7449862223) (lf 891809490222497840) (lf 7449862223) (lf 7449862223)) (lf 3227913)) (node (node (lf 774698310208405636) (lf 94564040146972) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 132504104607919) (lf 1144039658134208598) (lf 132504104607919) (lf 132504104607919)) (lf 69825498701903) (lf 3244363)) (node (node (lf 46732801187861) (lf 126450683084828) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819259563) (lf 891813890416492552) (lf 12819259563) (lf 12819259563)) (lf 7047274597) (lf 3359103)) (node (node (lf 14966841503) (lf 8855256909476329340980) (lf 14966841503) (lf 14966841503)) (node (lf 1613893) (lf 720657311219318804) (lf 1613893) (lf 1613893)) (lf 132507124760752) (lf 1080962874132037643))) (node (node (node (lf 1597579) (lf 98962086723608) (lf 1597579) (lf 1597579)) (node (lf 8633859947400709554314) (lf 105559559405632) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1728595) (lf 936853183077679166) (lf 1728595) (lf 1728595)) (lf 3293463)) (node (node (lf 1433739) (lf 1053941275965161500) (lf 1433739) (lf 1433739)) (node (lf 12148170915) (lf 9150639029324633423974) (lf 12148170915) (lf 12148170915)) (lf 6913040483) (lf 3490139)) (node (node (lf 86871553228934) (lf 1117024657037197340) (lf 86871553228934) (lf 86871553228934)) (node (lf 69823350956087) (lf 891787499989942280) (lf 69823350956087) (lf 69823350956087)) (lf 131407411962059) (lf 94560953008139)) (node (node (lf 2885984291) (lf 1053941275965423668) (lf 2885984291) (lf 2885984291)) (node (lf 5436399685) (lf 7305631311597431685142) (lf 5436399685) (lf 5436399685)) (lf 2023543) (lf 1144019866924613639))) (node (node (node (lf 13221568645) (lf 1035933474257109016) (lf 13221568645) (lf 13221568645)) (node (lf 95119165653132) (lf 9371972915721065496640) (lf 95119165653132) (lf 95119165653132)) (node (lf 103367511432038939215151126) (lf 122052770775128) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3227943)) (node (node (lf 5435957257) (lf 105559156588572) (lf 5435957257) (lf 5435957257)) (node (lf 34638307680279) (lf 6124994647185017716744) (lf 34638307680279) (lf 34638307680279)) (lf 1603338648727339076) (lf 3359079)) (node (node (lf 10404098780955983101962) (lf 819749695819005996) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12819292335) (lf 7231790286609372577804) (lf 12819292335) (lf 12819292335)) (lf 110620845065368920025317422) (lf 128649974218759)) (node (node (lf 10773348923200854310916) (lf 1144013269855060020) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 7047159889) (lf 7305649331493499338784) (lf 7047159889) (lf 7047159889)) (lf 16577781943) (lf 139646433181707))) (node (node (node (lf 1122313) (lf 6443188248) (lf 1122313) (lf 1122313)) (node (lf 11745452199) (lf 1117018059967332436) (lf 11745452199) (lf 11745452199)) (lf 8120901717) (lf 3424567)) (node (node (lf 1812111379) (lf 139646433132572) (lf 1812111379) (lf 1812111379)) (node (lf 7010591510958326464662) (lf 7305649318299359805448) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 108203214782563847118798918) (lf 3457393)) (node (node (lf 6375612447) (lf 1144008871808499756) (lf 6375612447) (lf 6375612447)) (node (lf 106115288670369) (lf 101164465717260) (lf 106115288670369) (lf 106115288670369)) (lf 9372026984762366017710) (lf 1035922479140667403)) (node (node (lf 8412526040113556504708) (lf 9150639001836842729524) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1663117) (lf 999887084515426336) (lf 1663117) (lf 1663117)) (lf 140204310388959) (lf 1144040757645852683)))) (node (node (node (node (lf 548875) (lf 864785690750451736) (lf 548875) (lf 548875)) (node (lf 12416589961) (lf 1026920777310273590) (lf 12416589961) (lf 12416589961)) (node (lf 16040730831) (lf 107764488405060) (lf 16040730831) (lf 16040730831)) (lf 3195149)) (node (node (lf 253963) (lf 1053936877918584860) (lf 253963) (lf 253963)) (node (lf 106114751766673) (lf 1080989262411497562) (lf 106114751766673) (lf 106114751766673)) (lf 105785658223678075989245982) (lf 3424597)) (node (node (lf 10000416900) (lf 139646433230876) (lf 10000416900) (lf 10000416900)) (node (lf 12752142506) (lf 999900281473581064) (lf 12752142506) (lf 12752142506)) (lf 66528037642341) (lf 3473791)) (node (node (lf 53328528777241) (lf 864790090541957172) (lf 53328528777241) (lf 53328528777241)) (node (lf 15369543875) (lf 7674638249566820237332) (lf 15369543875) (lf 15369543875)) (lf 974899) (lf 100061195714571))) (node (node (node (lf 1089541) (lf 1053941275965161496) (lf 1089541) (lf 1089541)) (node (lf 26941055131661) (lf 1026926274868330560) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107619411) (lf 891820484265033796) (lf 6107619411) (lf 6107619411)) (lf 3522841)) (node (node (lf 1695879) (lf 864791188308672540) (lf 1695879) (lf 1695879)) (node (lf 12282388627) (lf 9372063010803357253738) (lf 12282388627) (lf 12282388627)) (lf 7181492323) (lf 3375457)) (node (node (lf 18143619768341) (lf 7084360466799689891884) (lf 18143619768341) (lf 18143619768341)) (node (lf 11732417495893667069982) (lf 936823496263729160) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 130857656139946) (lf 98959536390155)) (node (node (lf 11208532131) (lf 98962087002164) (lf 11208532131) (lf 11208532131)) (node (lf 5973352519) (lf 792716003695263766) (lf 5973352519) (lf 5973352519)) (lf 8121147447) (lf 9060483158))) (node (node (node (lf 11074183301) (lf 5772050456) (lf 11074183301) (lf 11074183301)) (node (lf 3288719399) (lf 9372062987713613070400) (lf 3288719399) (lf 3288719399)) (lf 5973401685) (lf 3162411)) (node (node (lf 9731940489) (lf 1053947873035026460) (lf 9731940489) (lf 9731940489)) (node (lf 11437512784544503578662) (lf 7453160220494521352200) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 15369781412) (lf 3391851)) (node (node (lf 18143888236565) (lf 864785692227010604) (lf 18143888236565) (lf 18143888236565)) (node (lf 17114325151) (lf 666609716570521612) (lf 17114325151) (lf 17114325151)) (lf 132507192090799) (lf 131950724382748)) (node (node (lf 12148056227) (lf 1080962874132398132) (lf 12148056227) (lf 12148056227)) (node (lf 12101532535098593296392) (lf 7305676353091263610912) (lf 12101532535098593296392) (lf 12101532535098593296392)) (lf 206716307161176) (lf 136348770959456))) (node (node (node (lf 106507) (lf 126450683084824) (lf 106507) (lf 106507)) (node (lf 16040452263) (lf 1117019159478976596) (lf 16040452263) (lf 16040452263)) (lf 6510288921) (lf 3350935)) (node (node (lf 12013707411) (lf 126450683002908) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651826838) (lf 828753600028393480) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 131407143526599) (lf 3424627)) (node (node (lf 4228112407) (lf 1116987273641639980) (lf 4228112407) (lf 4228112407)) (node (lf 106115624206496) (lf 891789699013197836) (lf 106115624206496) (lf 106115624206496)) (lf 9372022478413690945710) (lf 864790093561856052)) (node (node (lf 10846928735012479320070) (lf 864791189650931766) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1613965) (lf 101166076461092) (lf 1613965) (lf 1613965)) (lf 140204243271870) (lf 1144046255204073483)))) (node (node (node (node (lf 1106053) (lf 1026915279751708696) (lf 1106053) (lf 1106053)) (node (lf 101166882275464) (lf 8634103147273783115830) (lf 101166882275464) (lf 101166882275464)) (node (lf 14966972615) (lf 114361558040656) (lf 14966972615) (lf 14966972615)) (lf 3244303)) (node (node (lf 647215) (lf 819754091852234780) (lf 647215) (lf 647215)) (node (lf 16174817457) (lf 1117018059967332448) (lf 16174817457) (lf 16174817457)) (lf 139652943691934) (lf 3359063)) (node (node (lf 47830433718291) (lf 1144039658134208540) (lf 47830433718291) (lf 47830433718291)) (node (lf 104465551409306) (lf 7305793433487435923464) (lf 104465551409306) (lf 104465551409306)) (lf 13282196226605860044900) (lf 98965375057944)) (node (node (lf 105563922088080) (lf 8633941016587685855284) (lf 105563922088080) (lf 105563922088080)) (node (lf 5839118407) (lf 7674737328758622568468) (lf 5839118407) (lf 5839118407)) (lf 1666396739890462770) (lf 1026920779927552054))) (node (node (node (lf 4630585349) (lf 864791188308672536) (lf 4630585349) (lf 4630585349)) (node (lf 3288702989) (lf 1116998268757950528) (lf 3288702989) (lf 3288702989)) (node (lf 1531272257522515988) (lf 107759119564868) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3277083)) (node (node (lf 7600842271574581133446) (lf 100062001020956) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3557187605) (lf 7453115184498247565320) (lf 3557187605) (lf 3557187605)) (lf 15369789635) (lf 3490145)) (node (node (lf 48930482233367) (lf 810742497369554988) (lf 48930482233367) (lf 48930482233367)) (node (lf 12953575607) (lf 5682263784414951669772) (lf 12953575607) (lf 12953575607)) (lf 1957999) (lf 105562444922908)) (node (node (lf 1351717) (lf 1080962874132316212) (lf 1351717) (lf 1351717)) (node (lf 5973270537) (lf 891795195497594902) (lf 5973270537) (lf 5973270537)) (lf 7986798679) (lf 126453166162006))) (node (node (node (lf 73735) (lf 128649974677528) (lf 73735) (lf 73735)) (node (lf 7449468971) (lf 131948912230484) (lf 7449468971) (lf 7449468971)) (lf 66526963769431) (lf 3178801)) (node (node (lf 11879456905) (lf 5772050460) (lf 11879456905) (lf 11879456905)) (node (lf 105015777091751) (lf 8781325793804024987656) (lf 105015777091751) (lf 105015777091751)) (lf 1892455) (lf 3539307)) (node (node (lf 1946378261) (lf 8486367059599694495788) (lf 1946378261) (lf 1946378261)) (node (lf 1581121) (lf 7305604284502109274124) (lf 1581121) (lf 1581121)) (lf 140203907735727) (lf 810742494416699399)) (node (node (lf 12148121765) (lf 8855464075059188760628) (lf 12148121765) (lf 12148121765)) (node (lf 99740291233317385788735498) (lf 7305766425083811184672) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 16712122552) (lf 1117018061242564708))) (node (node (node (lf 1155211) (lf 1144039658134208536) (lf 1155211) (lf 1155211)) (node (lf 62125695672337) (lf 1144046255204073556) (lf 62125695672337) (lf 62125695672337)) (lf 1558297154224275530) (lf 3547567)) (node (node (lf 14161207443) (lf 6443188252) (lf 14161207443) (lf 14161207443)) (node (lf 12953526455) (lf 8191102041038283653128) (lf 12953526455) (lf 12953526455)) (lf 131407143297191) (lf 3408249)) (node (node (lf 10805829783) (lf 9150666019036560490540) (lf 10805829783) (lf 10805829783)) (node (lf 13356277955) (lf 675621313871790100) (lf 13356277955) (lf 13356277955)) (lf 62129856716849) (lf 98962086723595)) (node (node (lf 12282355879) (lf 100061330178102) (lf 12282355879) (lf 12282355879)) (node (lf 5436465223) (lf 999890383050309670) (lf 5436465223) (lf 5436465223)) (lf 3227907) (lf 100059182235672)))) (node (node (node (node (lf 1597573) (lf 819754091852234776) (lf 1597573) (lf 1597573)) (node (lf 90068884478223274941366282) (lf 9371981917422762115126) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7584096337) (lf 1071978769453793374) (lf 7584096337) (lf 7584096337)) (lf 3227925)) (node (node (lf 1302673) (lf 98962086723612) (lf 1302673) (lf 1302673)) (node (lf 3691421747) (lf 9150621013826612281444) (lf 3691421747) (lf 3691421747)) (lf 1585320401457315920) (lf 3359067)) (node (node (lf 84023517438318590189256710) (lf 1144040757645852700) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 434221) (lf 7453376393276635529224) (lf 434221) (lf 434221)) (lf 1630363545429098538) (lf 125353654517784)) (node (node (lf 105563922088080) (lf 98962086985780) (lf 105563922088080) (lf 105563922088080)) (node (lf 1035941177349128326) (lf 936830093333495828) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 1859795) (lf 1035933474257109003))) (node (node (node (lf 4630814725) (lf 1053942375476805656) (lf 4630814725) (lf 4630814725)) (node (lf 97318390243469) (lf 1144019866924875840) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232775720983) (lf 108858631192646) (lf 52232775720983) (lf 52232775720983)) (lf 3195173)) (node (node (lf 3288473613) (lf 1116992771199516700) (lf 3288473613) (lf 3288473613)) (node (lf 101167217918116) (lf 7305577260705321746440) (lf 101167217918116) (lf 101167217918116)) (lf 15504007331) (lf 3391845)) (node (node (lf 10330573015638421454868) (lf 8855247897879028072492) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 106115691372703) (lf 6272559594774731063308) (lf 106115691372703) (lf 106115691372703)) (lf 69826572574799) (lf 6442680331)) (node (node (lf 55528357404677) (lf 1026919677798596660) (lf 55528357404677) (lf 55528357404677)) (node (lf 5436383241) (lf 82470352125974) (lf 5436383241) (lf 5436383241)) (lf 16712130791) (lf 125351037190155))) (node (node (node (lf 1122439) (lf 6040502296) (lf 1122439) (lf 1122439)) (node (lf 11879702699) (lf 131948912312404) (lf 11879702699) (lf 11879702699)) (lf 66526426882073) (lf 3326257)) (node (node (lf 14027202705) (lf 126450682986524) (lf 14027202705) (lf 14027202705)) (node (lf 105015642841255) (lf 828750301493461000) (lf 105015642841255) (lf 105015642841255)) (lf 61029808365639) (lf 3342703)) (node (node (lf 1302559) (lf 94563772039212) (lf 1302559) (lf 1302559)) (node (lf 1441187619047604256) (lf 7453223273088327909388) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 140203773485263) (lf 94563637493771)) (node (node (lf 15369412773) (lf 8855473082258443518004) (lf 15369412773) (lf 15369412773)) (node (lf 14027415749) (lf 882793493800976416) (lf 14027415749) (lf 14027415749)) (lf 69826438225983) (lf 1080990361923141643))) (node (node (node (lf 9887580933094851559428) (lf 819749693805658140) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11879702701) (lf 136347495694422) (lf 11879702701) (lf 11879702701)) (lf 1826911) (lf 3293511)) (node (node (lf 1220629) (lf 131948912263196) (lf 1220629) (lf 1220629)) (node (lf 136902151184565) (lf 7305676339897124077576) (lf 136902151184565) (lf 136902151184565)) (lf 1108012517094375590) (lf 3506553)) (node (node (lf 12819095707) (lf 819754094670823476) (lf 12819095707) (lf 12819095707)) (node (lf 13624729795) (lf 7010483405318030360596) (lf 13624729795) (lf 13624729795)) (lf 1657386792259289136) (lf 1035926877187244043)) (node (node (lf 11879637157) (lf 1080963973643927606) (lf 11879637157) (lf 11879637157)) (node (lf 6375989323) (lf 101166479114282) (lf 6375989323) (lf 6375989323)) (lf 3514795) (lf 125351036682264))))) (node (node (node (node (node (lf 286725) (lf 139646432673816) (lf 286725) (lf 286725)) (node (lf 12416589989) (lf 1080963973643943990) (lf 12416589989) (lf 12416589989)) (node (lf 14027448523) (lf 104465953521726) (lf 14027448523) (lf 14027448523)) (lf 3260681)) (node (node (lf 139275) (lf 94564442800156) (lf 139275) (lf 139275)) (node (lf 12953460909) (lf 1053968763756265558) (lf 12953460909) (lf 12953460909)) (lf 69825498701855) (lf 3342667)) (node (node (lf 46732801122309) (lf 128649974775836) (lf 46732801122309) (lf 46732801122309)) (node (lf 12819259547) (lf 909828288926007304) (lf 12819259547) (lf 12819259547)) (lf 66528037642343) (lf 3383707)) (node (node (lf 1318945) (lf 9371765743541136310324) (lf 1318945) (lf 1318945)) (node (lf 6778560579) (lf 8781370836397368541204) (lf 6778560579) (lf 6778560579)) (lf 132507124760752) (lf 1116991671687872523))) (node (node (node (lf 1335443) (lf 98962489376792) (lf 1335443) (lf 1335443)) (node (lf 1417261) (lf 1026926274868314176) (lf 1417261) (lf 1417261)) (node (lf 5839167571) (lf 8781587032269226901566) (lf 5839167571) (lf 5839167571)) (lf 3408153)) (node (node (lf 1695883) (lf 1080962874132037660) (lf 1695883) (lf 1695883)) (node (lf 12148170899) (lf 9150666050922397696102) (lf 12148170899) (lf 12148170899)) (lf 7181475939) (lf 3211615)) (node (node (lf 100065692762246) (lf 1144046255204073500) (lf 100065692762246) (lf 100065692762246)) (node (lf 69823350956079) (lf 8781541966586139164680) (lf 69823350956079) (lf 69823350956079)) (lf 131407411962027) (lf 94567328481308)) (node (node (lf 2886000675) (lf 1080962874132299828) (lf 2886000675) (lf 2886000675)) (node (lf 5973270597) (lf 720658409657204758) (lf 5973270597) (lf 5973270597)) (lf 8523817079) (lf 125351037141003))) (node (node (node (lf 10000375941) (lf 1053947873035026456) (lf 10000375941) (lf 10000375941)) (node (lf 96768634421388) (lf 9150620994035402981440) (lf 96768634421388) (lf 96768634421388)) (lf 103367511405016791359471638) (lf 3260711)) (node (node (lf 3288604689) (lf 105559559241756) (lf 3288604689) (lf 3288604689)) (node (lf 30239992635415) (lf 6272568599774962565128) (lf 30239992635415) (lf 30239992635415)) (lf 1603338648727339044) (lf 3424615)) (node (node (lf 10404368998033136959498) (lf 8412535047308448284716) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12819292319) (lf 7305577262904345001996) (lf 12819292319) (lf 12819292319)) (lf 132507192090855) (lf 128649974218763)) (node (node (lf 10773348927598900822020) (lf 1026919677798645812) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 5973352457) (lf 738678305724858400) (lf 5973352457) (lf 5973352457)) (lf 2039929) (lf 126452897726560))) (node (node (node (lf 9739988966106397196292) (lf 126450683035672) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12819226795) (lf 1144039658134208596) (lf 12819226795) (lf 12819226795)) (lf 5973385241) (lf 3162431)) (node (node (lf 1812127763) (lf 6040502300) (lf 1812127763) (lf 1812127763)) (node (lf 9076653869361651925158) (lf 8191093033839028895752) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 108203214782563847118798886) (lf 3482023)) (node (node (lf 2080595991) (lf 1026915279752052780) (lf 2080595991) (lf 2080595991)) (node (lf 869299194036617376) (lf 101164465848332) (lf 869299194036617376) (lf 869299194036617376)) (lf 8855513644349823500462) (lf 1116987274916986924)) (node (node (lf 1368103) (lf 9371999930721760002100) (lf 1368103) (lf 1368103)) (node (lf 1712325) (lf 87967910264864) (lf 1712325) (lf 1712325)) (lf 140204310388927) (lf 1117021359777448042)))) (node (node (node (node (lf 286739) (lf 94563637493784) (lf 286739) (lf 286739)) (node (lf 101166882275492) (lf 1080963973644025910) (lf 101166882275492) (lf 101166882275492)) (node (lf 13893198023) (lf 936857586492899398) (lf 13893198023) (lf 13893198023)) (lf 3244301)) (node (node (lf 385035) (lf 1080958476085461020) (lf 385035) (lf 385035)) (node (lf 132504104607917) (lf 1117018059967332442) (lf 132504104607917) (lf 132504104607917)) (lf 17047478478) (lf 3473749)) (node (node (lf 12080816274) (lf 1035953265466703900) (lf 12080816274) (lf 12080816274)) (node (lf 12752142490) (lf 101164197412872) (lf 12752142490) (lf 12752142490)) (lf 7584161893) (lf 3506559)) (node (node (lf 53330676293661) (lf 864790090944610356) (lf 53330676293661) (lf 53330676293661)) (node (lf 15369543813) (lf 101165002588180) (lf 15369543813) (lf 15369543813)) (lf 811091) (lf 100064618528822))) (node (node (node (lf 872488965) (lf 1080962874132037656) (lf 872488965) (lf 872488965)) (node (lf 24741897609229) (lf 1035933474257289280) (lf 24741897609229) (lf 24741897609229)) (node (lf 5839151123) (lf 891820485338775620) (lf 5839151123) (lf 5839151123)) (lf 3162395)) (node (node (lf 1433759) (lf 100061195714588) (lf 1433759) (lf 1433759)) (node (lf 1466531) (lf 9372063014101892137072) (lf 1466531) (lf 1466531)) (lf 7181459491) (lf 3408225)) (node (node (lf 13745439023113) (lf 810742496564248620) (lf 13745439023113) (lf 13745439023113)) (node (lf 11732696719620923834398) (lf 999873890375893000) (lf 11732696719620923834398) (lf 11732696719620923834398)) (lf 130857655943338) (lf 98965375057948)) (node (node (lf 11476967587) (lf 98962489655348) (lf 11476967587) (lf 11476967587)) (node (lf 7047094343) (lf 101165136805910) (lf 7047094343) (lf 7047094343)) (lf 8523800679) (lf 125351037157387))) (node (node (node (lf 13221666949) (lf 6443139096) (lf 13221666949) (lf 13221666949)) (node (lf 4228259887) (lf 6443155540) (lf 4228259887) (lf 4228259887)) (lf 66526426882133) (lf 3195179)) (node (node (lf 10805715085) (lf 1080969471201902620) (lf 10805715085) (lf 10805715085)) (node (lf 11437512784544503578646) (lf 675614716802023432) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 125909249589412) (lf 3441003)) (node (node (lf 18143888236557) (lf 864785692495446060) (lf 18143888236557) (lf 18143888236557)) (node (lf 140200551833775) (lf 8191020978444014092300) (lf 140200551833775) (lf 140200551833775)) (lf 140203907735783) (lf 136348770959388)) (node (node (lf 15369281699) (lf 1116991671688233012) (lf 15369281699) (lf 15369281699)) (node (lf 1663051) (lf 7305703374689027883040) (lf 1663051) (lf 1663051)) (lf 206716307046488) (lf 1035953265466703883))) (node (node (node (lf 221195) (lf 128649974775832) (lf 221195) (lf 221195)) (node (lf 16040583343) (lf 1144040757645852756) (lf 16040583343) (lf 16040583343)) (lf 66526963769369) (lf 3408193)) (node (node (lf 14161191059) (lf 128649974693916) (lf 14161191059) (lf 14161191059)) (node (lf 9076653868811560468630) (lf 7305658325498614562824) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 131407143526567) (lf 3506547)) (node (node (lf 6375596055) (lf 8486529189186280128556) (lf 6375596055) (lf 6375596055)) (node (lf 106115221553312) (lf 909804097522712588) (lf 106115221553312) (lf 106115221553312)) (lf 1974385) (lf 864790088797028363)) (node (node (lf 10847144907794593103878) (lf 864791189785149494) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 114362766885004) (lf 90166933520420) (lf 114362766885004) (lf 114362766885004)) (lf 140204243140798) (lf 1144050654123114616)))) (node (node (node (node (lf 1138821) (lf 1080958476085461016) (lf 1138821) (lf 1138821)) (node (lf 101166882259080) (lf 8855464076158700388406) (lf 101166882259080) (lf 101166882259080)) (node (lf 16040714439) (lf 114361558171728) (lf 16040714439) (lf 16040714439)) (lf 3260687)) (node (node (lf 81605370723245044590002182) (lf 864790088797028380) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16174686353) (lf 1117021358502264928) (lf 16174686353) (lf 16174686353)) (lf 139652943691934) (lf 3408215)) (node (node (lf 30238650343447) (lf 1053968763756265500) (lf 30238650343447) (lf 30238650343447)) (node (lf 532533) (lf 7674728314962298044424) (lf 532533) (lf 532533)) (lf 1925227) (lf 100064618266648)) (node (node (lf 10805821584) (lf 8855301945472603127860) (lf 10805821584) (lf 10805821584)) (node (lf 6912925767) (lf 891794095985967124) (lf 6912925767) (lf 6912925767)) (lf 2023651) (lf 1035927976698888203))) (node (node (node (lf 1409392645) (lf 100061195714584) (lf 1409392645) (lf 1409392645)) (node (lf 11068262641749675245580) (lf 1026926274868412480) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 12544182333624451366932) (lf 936857580050448454) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3326235)) (node (node (lf 1187857) (lf 1035927976698888220) (lf 1187857) (lf 1187857)) (node (lf 3557072917) (lf 630578720528236552) (lf 3557072917) (lf 3557072917)) (lf 15369789603) (lf 3514795)) (node (node (lf 48929945346057) (lf 8412526040109193527340) (lf 48929945346057) (lf 48929945346057)) (node (lf 12953575599) (lf 5903624713299868942348) (lf 12953575599) (lf 12953575599)) (lf 62129856929895) (lf 6040027143)) (node (node (lf 55528357404707) (lf 1116991671688151092) (lf 55528357404707) (lf 55528357404707)) (node (lf 7047012361) (lf 8191246163922941165590) (lf 7047012361) (lf 7047012361)) (lf 7986798647) (lf 136348502523990))) (node (node (node (lf 188423) (lf 131948912214040) (lf 188423) (lf 188423)) (node (lf 4228243495) (lf 136347495612500) (lf 4228243495) (lf 4228243495)) (lf 53332287348761) (lf 3211569)) (node (node (lf 14026940553) (lf 6040485916) (lf 14026940553) (lf 14026940553)) (node (lf 105015777091735) (lf 5903651732698609958920) (lf 105015777091735) (lf 105015777091735)) (lf 61029942616135) (lf 3244399)) (node (node (lf 18143888187405) (lf 8633941012189639344172) (lf 18143888187405) (lf 18143888187405)) (node (lf 4362592305) (lf 693631314334793740) (lf 4362592305) (lf 4362592305)) (lf 140203773485287) (lf 810742494416699403)) (node (node (lf 11611185285) (lf 9150611980239078457396) (lf 11611185285) (lf 11611185285)) (node (lf 15772278987) (lf 7674701306558673305632) (lf 15772278987) (lf 15772278987)) (lf 16712122552) (lf 1144039658134208523))) (node (node (node (lf 1269899) (lf 1080990361923141656) (lf 1269899) (lf 1269899)) (node (lf 11215908654132681342992) (lf 128649974726742) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 1558297154224275482) (lf 3211591)) (node (node (lf 12013756563) (lf 125351037190172) (lf 12013756563) (lf 12013756563)) (node (lf 136902151184567) (lf 8781397851398063046664) (lf 136902151184567) (lf 136902151184567)) (lf 1108016365720846534) (lf 3424633)) (node (node (lf 12819112095) (lf 7084369478396991160372) (lf 12819112095) (lf 12819112095)) (node (lf 13624713411) (lf 7305604288900155785236) (lf 13624713411) (lf 13624713411)) (lf 62129454063665) (lf 98965375369268)) (node (node (lf 15503581351) (lf 1026920777310175286) (lf 15503581351) (lf 15503581351)) (node (lf 6376005711) (lf 91266445148198) (lf 6376005711) (lf 6376005711)) (lf 3318163) (lf 105557411463192)))) (node (node (node (node (lf 1204359) (lf 864790088797028376) (lf 1204359) (lf 1204359)) (node (lf 10994736874783047434250) (lf 9150666024534118629430) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 16174948559) (lf 130854232637544) (lf 16174948559) (lf 16174948559)) (lf 3162391)) (node (node (lf 1433745) (lf 98962489376796) (lf 1433745) (lf 1433745)) (node (lf 3691405331) (lf 9150639028225121796196) (lf 3691405331) (lf 3691405331)) (lf 1585320401457315872) (lf 3391835)) (node (node (lf 84023517546408279781031942) (lf 1080992560946429980) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 434205) (lf 7674737322161552801800) (lf 434205) (lf 434205)) (lf 1630363545428901930) (lf 126453166161944)) (node (node (lf 12886220944) (lf 98962489638964) (lf 12886220944) (lf 12886220944)) (node (lf 126457193447558) (lf 8781587009179482718228) (lf 126457193447558) (lf 126457193447558)) (lf 1859763) (lf 1035933476740448320))) (node (node (node (lf 9463472261) (lf 105558753935384) (lf 9463472261) (lf 9463472261)) (node (lf 792728653582860428) (lf 8486529200181396406336) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 48934106488855) (lf 1071965570348023878) (lf 48934106488855) (lf 48934106488855)) (lf 3227941)) (node (node (lf 5435957261) (lf 1144014369366392860) (lf 5435957261) (lf 5435957261)) (node (lf 101167217918100) (lf 7674512142180183867400) (lf 101167217918100) (lf 101167217918100)) (lf 15772442819) (lf 3424613)) (node (node (lf 10330573011789929414664) (lf 9150395803058917769260) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 140200686117047) (lf 6493920523659648335884) (lf 140200686117047) (lf 140200686117047)) (lf 69826572574767) (lf 9328918556)) (node (node (lf 55528894275589) (lf 1053941275965472820) (lf 55528894275589) (lf 55528894275589)) (node (lf 7047159877) (lf 7305631313796454940698) (lf 7047159877) (lf 7047159877)) (lf 16712130743) (lf 126450683035659))) (node (node (node (lf 1237127) (lf 6443155480) (lf 1237127) (lf 1237127)) (node (lf 11879702695) (lf 136347495694420) (lf 11879702695) (lf 11879702695)) (lf 6510288981) (lf 3391797)) (node (node (lf 7674638256168252833928) (lf 128649974677532) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 105015642742935) (lf 720650713075810312) (lf 105015642742935) (lf 105015642742935)) (lf 61029808365607) (lf 3375473)) (node (node (lf 2214846491) (lf 1026915279752036396) (lf 2214846491) (lf 2214846491)) (node (lf 106115691389105) (lf 7453232280287582666764) (lf 106115691389105) (lf 106115691389105)) (lf 140203773485231) (lf 94563771711499)) (node (node (lf 15369281669) (lf 9150620987438333214772) (lf 15369281669) (lf 15369281669)) (node (lf 1712331) (lf 7674737335355692335136) (lf 1712331) (lf 1712331)) (lf 1720444884563640414) (lf 1080990363735162982))) (node (node (node (lf 9887652990688889487364) (lf 864785690750451740) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 132503030849709) (lf 1053967664244621398) (lf 132503030849709) (lf 132503030849709)) (lf 53332690034775) (lf 3342663)) (node (node (lf 29139004497941) (lf 136347495645212) (lf 29139004497941) (lf 29139004497941)) (node (lf 16711622837) (lf 7453250292487068925960) (lf 16711622837) (lf 16711622837)) (lf 1108016365720617126) (lf 3187075)) (node (node (lf 14966579355) (lf 8412535051706494795828) (lf 14966579355) (lf 14966579355)) (node (lf 14161600707) (lf 7305631310497920057364) (lf 14161600707) (lf 14161600707)) (lf 132507191877809) (lf 1035926879670681652)) (node (node (lf 12416508069) (lf 1116992771199762486) (lf 12416508069) (lf 12416508069)) (node (lf 7449731147) (lf 909820590197129258) (lf 7449731147) (lf 7449731147)) (lf 3383707) (lf 126450682527768))))) (node (node (node (node (node (lf 155659) (lf 810742494416699416) (lf 155659) (lf 155659)) (node (lf 11879620745) (lf 1116992771199778870) (lf 11879620745) (lf 11879620745)) (node (lf 14027448519) (lf 891820490707484740) (lf 14027448519) (lf 14027448519)) (lf 3293449)) (node (node (lf 385041) (lf 1026915279751708700) (lf 385041) (lf 385041)) (node (lf 11879686289) (lf 1080990361923141718) (lf 11879686289) (lf 11879686289)) (lf 69825364451415) (lf 3375445)) (node (node (lf 83418980840616371454885892) (lf 131948912312348) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12819194011) (lf 936849886690279432) (lf 12819194011) (lf 12819194011)) (lf 7584161895) (lf 3408255)) (node (node (lf 18143888220177) (lf 864790090139303988) (lf 18143888220177) (lf 18143888220177)) (node (lf 55531042021443) (lf 7674584206371291693076) (lf 55531042021443) (lf 55531042021443)) (lf 16174940336) (lf 1116991672963498036))) (node (node (node (lf 1597587) (lf 1026919677798285336) (lf 1597587) (lf 1597587)) (node (lf 26941055131685) (lf 1053947873035190336) (lf 26941055131685) (lf 26941055131685)) (node (lf 6107603027) (lf 999903577189843006) (lf 6107603027) (lf 6107603027)) (lf 3473689)) (node (node (lf 1302663) (lf 1116991671687872540) (lf 1302663) (lf 1302663)) (node (lf 1499315) (lf 9372063008604333998182) (lf 1499315) (lf 1499315)) (lf 6778806339) (lf 3318163)) (node (node (lf 100066162565254) (lf 1144050653250650140) (lf 100066162565254) (lf 100066162565254)) (node (lf 69823216672815) (lf 909801897425715208) (lf 69823216672815) (lf 69823216672815)) (lf 131407411765419) (lf 98959536390151)) (node (node (lf 3422871587) (lf 1116991671688134708) (lf 3422871587) (lf 3422871587)) (node (lf 7047012421) (lf 8191075027137100775446) (lf 7047012421) (lf 7047012421)) (lf 8121147495) (lf 126450682986507))) (node (node (node (lf 11074117765) (lf 1116998268757737496) (lf 11074117765) (lf 11074117765)) (node (lf 1433647) (lf 9150639008433912496192) (lf 1433647) (lf 1433647)) (lf 103367511432038939215052822) (lf 3309863)) (node (node (lf 5436088337) (lf 1026926274868150300) (lf 5436088337) (lf 5436088337)) (node (lf 34638307581975) (lf 828744803935240200) (lf 34638307581975) (lf 34638307581975)) (lf 125909316706469) (lf 3457383)) (node (node (lf 10671579283) (lf 9371765739143089799212) (lf 10671579283) (lf 10671579283)) (node (lf 17114325175) (lf 7453151215494289850380) (lf 17114325175) (lf 17114325175)) (lf 140203907735787) (lf 131948911755271)) (node (node (lf 10773348927599370608644) (lf 1035926877187604532) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 7047094281) (lf 7305658338692754096160) (lf 7047094281) (lf 7047094281)) (lf 1693419988264484952) (lf 126450683084811))) (node (node (node (lf 79174032212100) (lf 139646433181720) (lf 79174032212100) (lf 79174032212100)) (node (lf 16040452267) (lf 1053968763756265556) (lf 16040452267) (lf 16040452267)) (lf 66526426865689) (lf 3244351)) (node (node (lf 10134659219) (lf 6443155484) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925142) (lf 8781388844198808289288) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 108203214755541699262988326) (lf 3359091)) (node (node (lf 4228112411) (lf 1035922479141011500) (lf 4228112411) (lf 4228112411)) (node (lf 106115624272048) (lf 7305793435686459179020) (lf 106115624272048) (lf 106115624272048)) (lf 9372026984762365821102) (lf 1144008871808172043)) (node (node (lf 30239724199971) (lf 9150666023434607001652) (lf 30239724199971) (lf 30239724199971)) (node (lf 14027366541) (lf 7453250307880231714852) (lf 14027366541) (lf 14027366541)) (lf 140203773386943) (lf 1144042956669141003)))) (node (node (node (node (lf 548899) (lf 94563771711512) (lf 548899) (lf 548899)) (node (lf 96768164659336) (lf 1116992771199860790) (lf 96768164659336) (lf 96768164659336)) (node (lf 14966972619) (lf 999907981276201030) (lf 14966972619) (lf 14966972619)) (lf 3162383)) (node (node (lf 647179) (lf 1116987273641295900) (lf 647179) (lf 647179)) (node (lf 132503030833297) (lf 1117024657037197402) (lf 132503030833297) (lf 132503030833297)) (lf 14966964382) (lf 3490133)) (node (node (lf 12080816260) (lf 1080989262411497500) (lf 12080816260) (lf 12080816260)) (node (lf 12752076954) (lf 1071957875511640072) (lf 12752076954) (lf 12752076954)) (lf 8121032805) (lf 9328361496)) (node (node (lf 53330676293657) (lf 8412580087702768582708) (lf 53330676293657) (lf 53330676293657)) (node (lf 125357547602052) (lf 7674701299961603538964) (lf 125357547602052) (lf 125357547602052)) (lf 811059) (lf 100061329932299))) (node (node (node (lf 1409359877) (lf 1116991671687872536) (lf 1409359877) (lf 1409359877)) (node (lf 3288703013) (lf 1080969471202082880) (lf 3288703013) (lf 3288703013)) (node (lf 14161559698) (lf 936856480538820676) (lf 14161559698) (lf 14161559698)) (lf 3195163)) (node (node (lf 1695903) (lf 100061329932316) (lf 1695903) (lf 1695903)) (node (lf 1466515) (lf 5460866824533992112136) (lf 1466515) (lf 1466515)) (lf 15504023779) (lf 3440993)) (node (node (lf 48929945346069) (lf 810742496698466348) (lf 48929945346069) (lf 48929945346069)) (node (lf 96114251527134608588390430) (lf 74773770731528) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 129207784521898) (lf 105562176487452)) (node (node (lf 11476983971) (lf 1026919677798563892) (lf 11476983971) (lf 11476983971)) (node (lf 5436399625) (lf 7674701301061115166742) (lf 5436399625) (lf 5436399625)) (lf 8523800663) (lf 125353654517846))) (node (node (node (lf 13221798021) (lf 125351037141016) (lf 13221798021) (lf 13221798021)) (node (lf 7449485359) (lf 126450683002964) (lf 7449485359) (lf 7449485359)) (lf 48934106603545) (lf 3244331)) (node (node (lf 11879456909) (lf 1116998268757737500) (lf 11879456909) (lf 11879456909)) (node (lf 11437512780695877238806) (lf 8191029983444245594120) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 125909249589412) (lf 3457387)) (node (node (lf 2214830107) (lf 864785692898099244) (lf 2214830107) (lf 2214830107)) (node (lf 140200551833759) (lf 666609717644263436) (lf 140200551833759) (lf 140200551833759)) (lf 132507192058031) (lf 139646432673799)) (node (node (lf 125905692565667) (lf 1144013269855109172) (lf 125905692565667) (lf 125905692565667)) (node (lf 12175256455500754599946) (lf 891813892027105312) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 2040054) (lf 1035953267949748324))) (node (node (node (lf 352267) (lf 139646433230872) (lf 352267) (lf 352267)) (node (lf 1450033) (lf 1080992560946430036) (lf 1450033) (lf 1450033)) (lf 8120901657) (lf 3506497)) (node (node (lf 10403111059) (lf 131948912230428) (lf 10403111059) (lf 10403111059)) (node (lf 106115288719541) (lf 7453232278088559411208) (lf 106115288719541) (lf 106115288719541)) (lf 135805726941383) (lf 3252619)) (node (node (lf 6375858207) (lf 8855464070661142249516) (lf 6375858207) (lf 6375858207)) (node (lf 5033730115) (lf 76972793987084) (lf 5033730115) (lf 5033730115)) (lf 62129856913489) (lf 864790093830291508)) (node (node (lf 10847144912193109417990) (lf 8412580088802280210486) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1695823) (lf 891803991590617126) (lf 1695823) (lf 1695823)) (lf 140203706269886) (lf 94560953008152)))) (node (node (node (node (lf 1204357) (lf 1116987273641295896) (lf 1204357) (lf 1204357)) (node (lf 1400875) (lf 9371972910223507357750) (lf 1400875) (lf 1400875)) (node (lf 16040845519) (lf 122058139484248) (lf 16040845519) (lf 16040845519)) (lf 3293455)) (node (node (lf 1187979) (lf 98961684070428) (lf 1187979) (lf 1187979)) (node (lf 132504104607889) (lf 1117024657037197408) (lf 132504104607889) (lf 132504104607889)) (lf 139652943691934) (lf 3424599)) (node (node (lf 47832447000599) (lf 1080990361923141660) (lf 47832447000599) (lf 47832447000599)) (node (lf 532525) (lf 882780299661443080) (lf 532525) (lf 532525)) (lf 61030076604459) (lf 9060401176)) (node (node (lf 12886220958) (lf 9150449850652492824628) (lf 12886220958) (lf 12886220958)) (node (lf 98531217821735768159698950) (lf 891794097059708948) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 2023635) (lf 1035927979182309430))) (node (node (node (lf 2483134469) (lf 1026920777309929496) (lf 2483134469) (lf 2483134469)) (node (lf 97318390292645) (lf 1053947873035288640) (lf 97318390292645) (lf 97318390292645)) (node (lf 1531272257522401300) (lf 936857581124190278) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3522845)) (node (node (lf 1140957193) (lf 1053942375476805660) (lf 1140957193) (lf 1140957193)) (node (lf 1387137825643986964) (lf 8781280757807751200776) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 15772475619) (lf 3539297)) (node (node (lf 18143619751945) (lf 8486313016404165951532) (lf 18143619751945) (lf 18143619751945)) (node (lf 12953575583) (lf 6051198665889813790732) (lf 12953575583) (lf 12953575583)) (lf 69826572574827) (lf 6040027147)) (node (node (lf 55528894275619) (lf 1144013269855027252) (lf 55528894275619) (lf 55528894275619)) (node (lf 5973352517) (lf 891795196571336726) (lf 5973352517) (lf 5973352517)) (lf 7986667575) (lf 136348770959446))) (node (node (node (lf 319495) (lf 136347495596056) (lf 319495) (lf 319495)) (node (lf 7449468967) (lf 136347495645268) (lf 7449468967) (lf 7449468967)) (lf 8120901719) (lf 3244337)) (node (node (lf 11879587985) (lf 6443139100) (lf 11879587985) (lf 11879587985)) (node (lf 101717107859607) (lf 6125012661583527231496) (lf 101717107859607) (lf 101717107859607)) (lf 61029942616103) (lf 3285391)) (node (node (lf 2214830101) (lf 8855301941074556616748) (lf 2214830101) (lf 2214830101)) (node (lf 35738356162593) (lf 7305631306099873546252) (lf 35738356162593) (lf 35738356162593)) (lf 131407411994831) (lf 819749699509993516)) (node (node (lf 15369347237) (lf 9371972909123995729972) (lf 15369347237) (lf 15369347237)) (node (lf 15772246211) (lf 855771897110446112) (lf 15772246211) (lf 15772246211)) (lf 2039992) (lf 1053968763756265483))) (node (node (node (lf 1400971) (lf 1117024657037197336) (lf 1400971) (lf 1400971)) (node (lf 11216124826914795126800) (lf 136347495645270) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 1558295504352788506) (lf 3227975)) (node (node (lf 14161240211) (lf 126450683035676) (lf 14161240211) (lf 14161240211)) (node (lf 16711622839) (lf 6494019600652427411464) (lf 16711622839) (lf 16711622839)) (lf 1108016365720846502) (lf 3449251)) (node (node (lf 14966595743) (lf 819754093865517108) (lf 14966595743) (lf 14966595743)) (node (lf 14161584323) (lf 693635712381304852) (lf 14161584323) (lf 14161584323)) (lf 1657386792662138960) (lf 98965375418420)) (node (node (lf 15503646887) (lf 1035927976699134006) (lf 15503646887) (lf 15503646887)) (node (lf 7449747535) (lf 1071947978162110502) (lf 7449747535) (lf 7449747535)) (lf 3449251) (lf 5637373976)))) (node (node (node (node (lf 1204363) (lf 98961684070424) (lf 1204363) (lf 1204363)) (node (lf 11745468587) (lf 9372026953419035902006) (lf 11745468587) (lf 11745468587)) (node (lf 16174948497) (lf 891817185730150462) (lf 16174948497) (lf 16174948497)) (lf 3227927)) (node (node (lf 1695889) (lf 1026919677798285340) (lf 1695889) (lf 1695889)) (node (lf 12282405043) (lf 9150666049822886068324) (lf 12282405043) (lf 12282405043)) (lf 1585320401054597152) (lf 3440987)) (node (node (lf 100615985488019) (lf 1117021358502264860) (lf 100615985488019) (lf 100615985488019)) (node (lf 368669) (lf 891787498916200456) (lf 368669) (lf 368669)) (lf 1630361895557480490) (lf 136348502523928)) (node (node (lf 1335331) (lf 1026919677798547508) (lf 1335331) (lf 1335331)) (node (lf 126457663250566) (lf 81370840498196) (lf 126457663250566) (lf 126457663250566)) (lf 1728691) (lf 1116998268757737479))) (node (node (node (lf 10000343173) (lf 105558888153112) (lf 10000343173) (lf 10000343173)) (node (lf 96768634470564) (lf 8855464081656258527296) (lf 96768634470564) (lf 96768634470564)) (node (lf 52232641372183) (lf 111057654448202) (lf 52232641372183) (lf 52232641372183)) (lf 3162407)) (node (node (lf 2214731785) (lf 105558753935388) (lf 2214731785) (lf 2214731785)) (node (lf 99517749035156) (lf 666607517547266056) (lf 99517749035156) (lf 99517749035156)) (lf 1876069) (lf 3457381)) (node (node (lf 10330573015638421438472) (lf 9371756731943835041836) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 140200686117039) (lf 828743704692031500) (lf 140200686117039) (lf 140200686117039)) (lf 69826438324327) (lf 125351036682251)) (node (node (lf 10773132750418740527108) (lf 1080962874132348980) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 5973254153) (lf 720660608680460314) (lf 5973254153) (lf 5973254153)) (lf 17114783975) (lf 136347495645195))) (node (node (node (lf 1368199) (lf 126450683002904) (lf 1368199) (lf 1368199)) (node (lf 12819243183) (lf 1053967664244621396) (lf 12819243183) (lf 12819243183)) (lf 66526963769429) (lf 3359031)) (node (node (lf 1204243) (lf 131948912214044) (lf 1204243) (lf 1204243)) (node (lf 135802505322647) (lf 8191075019440519381000) (lf 135802505322647) (lf 135802505322647)) (lf 56631493189671) (lf 3408241)) (node (node (lf 2214846487) (lf 1080958476085788716) (lf 2214846487) (lf 2214846487)) (node (lf 106115691389089) (lf 747674510937079820) (lf 106115691389089) (lf 106115691389089)) (lf 140203773452463) (lf 94567328825388)) (node (node (lf 125906229502117) (lf 9371981916323250487348) (lf 125906229502117) (lf 125906229502117)) (node (lf 14027415693) (lf 891800694129475616) (lf 14027415693) (lf 14027415693)) (lf 1720444884563640382) (lf 1117019159478976523))) (node (node (node (lf 11611021453) (lf 94563637493788) (lf 11611021453) (lf 11611021453)) (node (lf 12953460911) (lf 1080989262411497558) (lf 12953460911) (lf 12953460911)) (lf 69825498701915) (lf 3457353)) (node (node (lf 46731190542357) (lf 139646433181724) (lf 46731190542357) (lf 46731190542357)) (node (lf 16711688377) (lf 7305703361494888349704) (lf 16711688377) (lf 16711688377)) (lf 62129454243941) (lf 3219847)) (node (node (lf 12819095703) (lf 8486322028001467220020) (lf 12819095703) (lf 12819095703)) (node (lf 15235342531) (lf 7674566191972782178324) (lf 15235342531) (lf 15235342531)) (lf 16175186128) (lf 1053941277911760948)) (node (node (lf 11208532105) (lf 1026920777310191670) (lf 11208532105) (lf 11208532105)) (node (lf 6375989319) (lf 101166881636400) (lf 6375989319) (lf 6375989319)) (lf 3178761) (lf 128649974218776))))))
set_option maxRecDepth 524288 in
private def p19955 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd4237fc02501e20af40f146fd8d32164a0a1c0e502ba050c30446f78c060192377cd0700c90de606c819486ef0de41bb85a08c5b1acc24d41438c5a050a175c64119ca0872171c2e30b320baa376c057199907be02b81ee8dd700fc6374647849a191a373c3fb19b91b960308d148db7057c68246d982be336a016c06b00591b5e1e28b2280cb014c032414380da050a0f5c05703d5086e037821a828b01b40a243d180e20f421cbc059072d07c602b81f0823b015408e411b80aa046a08cc05502310f3e03883ce80f701ac03d421d80de08721e9c07107a51b166258c488d7b1bdc37546b58dee1b1234bc6f70d2d19ce37b86bc8ca31c0432840118dde004231ec6ef0c79186e377861a8c1f1bf430746718ce619c231bc6730c6d18ae339862a8d671ad435946a38d6a1a8a34cc6b50d311a3e35a868e8d9f1b9436746c78dca1b1a33fc6e50cfd1afe37286be8be71c142f946c38e0a1b0a335c66b0db51b2633586c88d5319ac35446a78d4e1b6231cc6d70c7117c637f85f08c771bfc31d45938dda164a2f9c6e70b2500462f980108be317c40084ccb80ae332a674c15d19d1327e03b8c9e993301dc64c4c6180c23182690c0d918d9316e02f8c5a83f3017c0fc422380ee088a094c05d0251020e0398082824701740914c4f80ea313a0a4c07502910e76030839c873f01841cf4d1f8b76173a63cc37b18f131c60218c70988f017c623412180ba0482674c06d01c6052c0a14cd981ce049602e81248c9b0304674412780ba049a033ccd90c9900f601e805b00cd0e6e00e802707350e8603083a09a3b03642104d1b8c3e199a68cc5470bdd19a635386688d0b19ac342462d8dfa18b268bc027002e0e3a631c04318c51856133856a83db015c0f640958c2a025268ac0db080e02ca689c0db1a2310240594d0f850202ca33ac62f0ce907be0f78094999709446654d0d81b6342a340c6ff0d01342e03b825b01650a3e14780b2998f0254663811a87b301e41ec4d0980be0974059407d858e0032016c02d00f9341e301864e8c33186404a43318bb60cc2682c0530262046a307c60f0129333666681ec8dd31c0437485929a03014c6804d038c06195a680c03100c9336e09880bf0496003266ac0530c89191e1ab8278801b014c63e86a70c8e07ac006800519a931f602986070c46336a0f7cc7d03dd33fe02e8181024519f6335867c8c23184404a4cfd885611f423a421980de086211dc47f1981011e03980cf0476011a67dccf91056268c07f88a299f333e407e810111b933e642981030ffd33de2138467197d17ee2fd868e9927324c24e4cf58b4a1722679c7070d3b1c0434e46f58dee1bd230bc617012933c634c86b50e191a26380868899df16bc24085e0996f140462f46e3819a1b8a381c7050e0632da670c40b0165032e0658ce08c971bf432546438dde190a301c6ef0c0533a602b8ce899db015404a8cc7023933ae3268cd904ed33a601780648c171bfc30546538ca609da673cc530d713346262859319a21ae2023c0470105339637f864c98fb31f43214cdf80ae337a671c0bb046209da670c073007a020a48dc5371235184e30980948cef1bbc33b4cdf834a07b266ec371087e0e5a66dc0650006046266cc6ff0ca9335e03c84050165196632c80948c3f1bbc30f4cc78c3e31f637786128cb3185463e81188beb17d432c46e380e61b8a30ec6fd0c3919160328095198e17fa319c6d70c6518fe37e863e8c5f1bfc317412181ce0482310c6210dae191266ac11900ca334e30e86fd0bfd334638286e6999f17d432346cb8e021b2a666c647012a17d430b4ccb834a07aa664c2750ca702543298cc78dfa183a371c045010517e62fc86e280cf032c0334cc583b6322262cc5a518b1330e2a685ea998311a420d8511192d32fe2198cbd8d1e172c2fdc5fb0df517f62fe87029977062c24e4cb98b4e14242e34cb78b4a178232ec7010cb917f62fe86f10b9532d62d98395088132ce14f82bc995332a424e4cb18b4a172a657c49d084a1abc345c68b086532b62d885e08cbf1c1432f4cab893632a634487010d59329e22883951879329608b82cc8dd71bac2c9468b8dee1a2a34dc5b90bd518a62fd86288cc71c1434d45f78bee198c1664ca38d0e1a4e382869299430c3418782ad04450a0e14b82830165327e0d88267044532762db84551937045c2214c9984c6088a64bc5c7192b126c649c6f50dee1aba648c44b191f10942184c8d861a0c4403b81ad04ca088a645c3390619322617c82ba990f321c59483ad163d321e5918b2b07622c72642c2770c7e1bf43294c838136027c2474c818826060424746658dfa199263fc09f015e0652591c3c307562c8a1ccc061073119e633c8c7d8dae188263dc2a1057531e6030840d073131de2bf858704c231d620b80b2885f03b42174c7382ee123a2eac5bb0ba931c60688c6f80b6019a0cec0e70215065e0ce809b032d31b6204842098d709842b44c6983b61342633c407092301841b9839a891b1244057848c98cb016c203839a98c7016c06a806698c3101c1cc4c5f8b92131462ec6f30d771c0435d4c5b89e6311a62cc5c918af177c62ac6f118a71c143814c518b52116c2e54c4f81ee0522626c5ab0b95312e18c831f12ad312646683171119311e0d7826303f1311623e842b08e5) (ReplayFast.packedGroup 6 0x1845f1805b163d2fce0d08de897c7016c1d683af07562cba5dcc5bf1be12ed60b28da697530bdc6f94ba78946130a596c28d06d92c4615082bc95bf16f417a85d08f33040421b478d80c2016c59683af1871174e68085ff03d2183a054c0a90ba6173a38ac71508b211ac3d547158e32114438b45d38156029c6fa40a98ba60bfc02f8adf17e601745dc878d0f32174c05480a70132066c5f1813105ee1c541638c2706a22c2e2dc85ce95bf1e3456f879900ba01841d98bb495bf1e343cc813508a21c623ccc06100ba016c5968acf087a2c823c6c5d300b61eac5858ba7165a1e343cc8717014e026402d818f03362b7a3c6c05d00b62b3c17a87170f1a04cc588835f15bd2e9e2e982ff0f561e645d48717014e026402e818f03362e9a5d4c7990f56029c04c819b0e2e063c09a8be29617017402f805b17e62bcc5d481350e2d174e02d85d31616174c0308c170766303a2e9c0ab014e174c6fac5b909292b1e5848133158d2de60958ac696e32de4098813716e12de65bc812d17412c4602e805b159e0b1c588462d8c5a1c326f9c5bd0ba137c6030805f0a9a13f26f7c33906d537b62dc85d09aeb12bc27d4cb59b9635d237ec5b30dfa32d26f5c425196a126c34986aa865705841954de984961bb26f3c2a7061905e60bc81229bcb06846f1c25703d9378620a83a09bbf027c04e85e70ad50cc62e085ea828b11c40a2411d82de096419840e582ca039408e4ddd80aa05b430b484f9bba213c3fd810111b1213e07e8103109d3776413889f01fe267a6edc6f30d76130a6ecc54d1baf16fc2f44dd58b4e171a6e9c3891ba312942614dcf8b820cf42f64dcd8b4a171a6e5c45d0a1a37261c48d829b8f0bfc2e84dc588fe11ca698c07900ee34c26e1c36704de15e26e0c07900ee16542974cc38b7e330a6dfc5931b7b1a3c2184dbb8526161a3afc1170ebd36e60eb823c9b6f01cc03b828d048136d625284c49b6711846d8c427086532962db8ca49b5f10942278432994716dc08b844f01fe110c65184329b5b01e403b8d3c8bef17dc384447588fe11d26d5c5470b0536a60a88b58836316840d883109b4f03943f14da584aa05bc30941bf834206fa6d1c5ad0bbd368606b8d9f82ea02ca6cec0d702ee02ca6cdc415073d3666013810a92db28f418b896c9b2f0c5c51f4973862e25ca381c7030de1365621384749b2731742e44d91998e02cc03a83109b1f357c28d4d8d8af2359e2fc86f899e71bcc34484328b172d2c09a8b3085a333cc23a40cd81b203345a442c98592162c1684cd1844e0862663c07704ca02ca657c0e101ca2cca569cad30a2e2b2a3f1c055198d1f7e11581a504311f6e02780288faf170c2d047a7813e02742f3856685170a2c03f824080cf092413a806704311e6e0bc80ef02510dee206837a8f2b146c190877b842e0c2a3b1c333054e0c2a3a0c449195d1b4e25184c48d47109422484328c6f128c66842fb890233bc24e81df8d661c32087c2ff0bad0436087801702190566035806d0d461f8c3d387df0e82077c36986cf0c6e1c2c18c831f063a1e6c3b1877b05f60a8415e80fb02b206141b4836d06420ccc14687951ace1f6c2d887d70f9b14dc2ef41df8e821e9c3ef8319063e0c746b3879b0ec61dec3eb82fb0542358415d81df0f99359e3a087a70fbe0c6418f831d0f361d8c3bd82fb1ace0a8411082bd066e0c446c5c0e902913626132835086f70dec1d046738ce61b326c3c47f0939361615083109b071a2435d84c30b1a10c26c0c48708f135fe0ef82be8f630a8415f47a780e21ec4379869d00da1e9a6bec2930b011ec635187e30b4a172c22b87b09af708841884cbf889a32fa6bcc5370a3935de25885289aeb1ab424d4d73896a00a2345c06d00e23544213868b0d3d35c6149836c9adf1bcc2e54d6d831e127a3e3c4b5096600a2351c6a30f8d35a6038806f0a390a3e13e828e9ab7154c05947bd8a221722368c2210a551a8e03680711ab61b4435187a78f7a35443d34d5b9ad21f5c6ad807100de147429985eb06721e6c18c87409ad708841854d698e8235a418c879a9ad30ce43a08d67863e0c743b1877b04420a841854d65851a160a6b1c1ad04453586038806f1aa5357e37a86cc9abb0a141b34d5b8f6216e43ef84530b4601b43de8d5999fa1a7c6abc6f50b95355619c85ea9aa7129428f4d51884e11da33dc0570cf619dc6678613001207b26a7c073019a02ca6a6c0d90331352e0bb80d91a2119e602a843f0dce19e408e432b849a0d5c1954d49896e14a2691c24d06ae185c334832a8c3705ac16381188437089c0d1821a820f186c31e80111a46041a6a3c175033535162be842089d713ac27785a086ff134c1cf437d86fe0df42d04d43853e0aea6a0c37318c134fe25884c89a7b151c2964d3b86a20a9c1884d39866e02ca69bc25f0306344a63ac18318e934d60698c6e9a6715a42b38d31896e14ba697c549016534b601383989a570ddc1c74d298496135c2b8854298eb09b463a4d2788260e7a692c4b10a5d348e1c381c49a2b0dcc209839896d32da426c8b6c9a0f0dcc1cc4c858496135c2b88c8503d9341621f811c99d709b42b44cdd82fe049a66dc5e7092d333620a849098970104637412182fe0482624c4a318bd2c8e1368705882a02ca10dc24919d6086a380c5e704da)) (q (ReplayFast.packedGroup 6 0x1bcc2e64ca3984e2f1a621c4af1885261618e890e8e5f26143974c9f8b5a14e42ee4c99863a238a648c31d1225321e18e8920987f30fc5374c438b7613d2466c31d062a233261fc53914cd309e18e831511a1308629b853f14d1307e08181011009303e2138dc4893310c422083a30935124e2498498980f040c08087f4980711fc6f94c01809e0e3a5f8c3471bcd2f362128bcc97bf32f421b4bdd815a066a536c53514d91c0e38185ca97b30e542714bd3871232425e7c28504892f3608185a9197d2f2e452831913292f1e4548319133107861c681e1099d2f0e37a8cf4978314e46d14bb782e202ca5d9c89d063226325d8c31d11ad2e8e18e88f09327264c5cbc31d062a22fa4c9c8970632261a397c8a30632264a394c72f0e512dbe0c787f096d7099c2c045fd8bde17b42df85fc96cf16e42f64b57831a29225aac28704891cbe18e83150e5d261618a831d11951dae2d285ab13091ca639483190ed51bfe07386fe8173140405c4b538b5a381a593c0571b4919e60b686788dd7035437545638b52158a578cdf9180d05160b48144837f00c40df4ad184be368255ac42519452a6e2158d808c8f031432346e780b21b9a13bc17d04ed24f60be814882f303bc0bc47df89fe1b4a380c323195902de0c18700805b02dc01647ab82fa313a3c6c525193d1d1610585848e47105c13380b28e3f1664185471984de0daa38ac31d0e291c5e18e87448e2b0c6c39146f78cde17ee2fd8c508ddf166464546d7854e0b92337c1011b5d19362df8d548c470cf4198461b8b3a13ea305c4b1099518262cf82e88c0f0a8418645fd8822099c29385648ac7113421284448ac30c7418f893c806b00d46d48bbe8977143428385111535124e2498c86846f0c4411b8c8c8933124c59586d7165d124e6fd8b96872712ec0144363835e326213bc40f0925079e0d581f883531584058856282ab088411f41078c76190201cc039020d04be227845508b62972070c04318dd02e62d384a31bb6172202ecc430b9100be2708de280270174009802f01720ecc1da8bba8173017402d8acd07622b42055c427086102a62fe85dc80a3188c334832a806b05540a58b54805f06a401a812d0026382c0178035035204b4054871e805f004c01787ab015600d2017cdf7002600d41d981a9025a0ed41d7805f00a2173437d86b31bf22fd41ed83e7187e2dbc1fc8371005e127a01ac1a9006a004c0978c26806b004c01a80b907261c5a05cc03500b606a47008add00be2bc4009805101722cbc1d38b1707b60f9c5938ab506e200ba05cc05b15ba2ca424c8718814f1acc337403580b606a40958e0115b900be01a806b01c2057c70a80b90c1a182430f80110c1e079c08c401380c21c540098b530e2a01840098c11078e0f94606401380261c54030802f014e30041e48c028287180403240a7802606a438a827701c204b4053806100be2e5c0a183c917e219342ff861d0c360d8c6104143825a029c0a1836386be353213bc06100ba2eda0ccc31704ed050e060806100be01745d98bef183e092c6fa407b840a132a017c363014e02640cc40138e2a06a40308143179e004c5e6802f00c21e345ef402f80c200bc5ab80b70c0e182c306807a8c1701845ab80b701f6303c37b460780c22d5c05b805d1746017c5e380fb181e00bc0a8860717a605ac27e460780c20c1c5e58607045a08145e1460780be01845e381a504a202dc3778218802706a4030805d02862e8c070805f178e03ec38a8c0f0c9a092c2ff864b0c3a186c5e9860b00262d5c0a883070fbe2f2a009c1a90e2a050c030860b01f6303c02f8bc70c9a181c2fa824b018202640098083044a0c6413a478d878e0f045ee83e717b1182e03080fb181e017c5e3864d0c02182c060802f0f1a2f745b38bd907822f7a5b3c06107ce01ec5ab478d80c20f1c5ef41439bee1c540d4802f014e018400e83e907ca05240a8814307821e343068e1516d51e3609b80bf0def00bc37b414380c201745b38bb11782050c70a449989321e3270ac155017201ea38ac05b00c21c5458f4e139ace15da708c2c70db1383e25784c89c1b1be42e64e0b887e1c5a704c1a103d5381e29c84e29c0b17ec2e64e038b52172a700c0a7013206525dbcbb307922eda001c0c10496183c3f185ff000601926ffc3af1731301e6038c2b079230b2603c3bf180d37e61d483b5076630ca3d5c43f0f5537de030805b1bf21b5c6ff8df7163937fe1d883b3165537e66ff8df91bed37fe030805b190e2cba6fec1a50dd937ee1d98df9876a0ebc6204cdf84a2337a6fbc061172d37d60b5807c9be71c0c67a4df18c7619523e2cb1f162e0e9c59740ab875e0ed46f880ab0f8937c61ca87aa980f0f0461d41a9980e06a25cbcb97078a0f1c61d4b97986a0f2461b4abb8d1210da0d4c1a900b6018455d8b9707922e520d4c1a9076a0ecc5cf41a980b61c5455f41a78352069c2f94da78b8e310e2f986f0984f10f438b4c0b895e132a603c01d0026042a27ec25500f902ae05580990766310462184210156029c5dc849489f313f42ca84f896a72d4c1e083a918212d4e60383b5181505465a98bbd02a22d5a5a9c15502962d4a3dac5cd0bf632423c6c7b5078a02ac053848f0f19303e030805d174604b45be4be38b4a17723dac0a917c611a422887b497c7) (q (ReplayFast.packedGroup 6 0x1e41ba4f1183060c32787cc7909f12dce12d82610a550dd61ba80288b3f167c5c08abf02622dca786c28d0489167e2cf8acd026e2e922cfc12b025a2b721c0c59f0b3a0e0277ac09b1de93a2e136856a976b10fc5da492b9d1624ac52b48638b86218c2d04f0b81e6168275dc3ad078e2c0a62bc4cb0b3a0aea431c2a910c5219e04e809f0ad5218e155802890bb169462b40a98b4a02a2001c0570005216e42d8863090e2172430c45d1d7503b6433847d10c103ae07580ed0b41066e04f80af03353c2615582e49e0f075c1214bc397862f8a69cc5e50b410cd619a8d3892c32584226896108ce20fa22bc46308ae256a4b5c46308ae2942425c46308ae11bc425496188ae288240bc96112d6113c40b4a1f8b4a16ac50f4f0586023062781c09d01360d421c0c3811d293c061b9839c8a33129428c4eff8a062a9264dc48719353bf617c8d709df7045c5d64e9f868e330a35bce9f0d6d3be677682ba9def0e246c94c9b8856326a5ecc53517b11b061c4850d0d810b462d7848708560b442ee4ef5813e125a779c3490aa617aa745c4270856295225cc3491d160c2a1c9c4b907253bc62d781170e0233c667884428e0716943814e0d9c1a1312777c2f30d31355e6778d570e1135662298d589ddb072c0ec80289dd73bac62f4e659cca26a2775c1b319113ba61a8826d04d213e2773c2f118f53b9618a897c9dc7323415f4ee181f61a8a6ecc54d1bb2160469b857e9dbf198c6ca4e0d8d7e38326b7c5ab1add31762e38c5d1b693b763798ed38d761a246da8ed308653b6e2db829b0b253b661fe8ed78d060f3a65ac45d19693b5617f85d49da703ec0d982be9da30c5c4b74e9f862a3a7a35bc6b713293b3e2d785b112f13b3601e820e90b711fc240885a92af129428d41b1836239ca35bc31b12ad18ae31586b6996b106c65a4ecb8d36105c5b34e43881e123a382c0610e09390672183151c81390e721898e9d93204c08b89649d8f11f424e4a7b8b5229ea62bcc570b9535662d48d589d8b02c41338ec3891e17ba760c5bf0bd53afe29b8e829d7b112c232885c9d771144235884a9d7310ac23e8c9c9d6f14dc6fa4eb58b3217426c4c3111b120c32138c2710af13ace29b85b10bb93a3619c8e8c9d63085c28d4db3820236ca74cc1a30022193c10c44cd895e1332239c4731d3211da64acc950b953abe29b85768faf12bc3eb4475884e11d2756c1dd09a1363e6c785c89c6f38bc71b89869c0b12ac29f851a886b381421a4eab853616ac1654ea99d4e273422e89a69d4f11a4231899c94f712ac29a8e4894bb3a54185412f94ba11742348857025e295252eca5d08c629ea52eca4d08ae297253dc44b14f5286e2d285ab0b4e286a40cc31b10313a9620784111c713a660a08e989d4712ac29a851a9d43114441049b79d42270c23e89b69d43120423f89aa9d3f24ec18b89949d3b14444f04e9b861a0c3c03b8e949d3311ec3774e9780ea01dc1874c73882e31ca74ac2ad055e00a2749c5ab0b5227b2746c30f061a01dc2cc8e8c8ddf1bbc7444e9186720da2747c25b04453a3619c8ca1061e3a2e13385ea8f1b0c2c3c685a09d130ce42f64e8783fa1742709ce131b991e56255853f0f2a368a742c5c303ee12bc27b4e839b1a33d23bdc2a70ef53a0627d84f71cff10541cc4e7d883614447098cf49cf7085c728c2a7068e0c2a34fc4410d2e1a7a2fec5fd1ca139e648f8319148d39de72e89399272228a51ec3151479393602280cf010529065208319122124de72689369ceb0c7c4544e7386220c3413282229ce30f0c1de83b1185139be2ce830a9927324c2e54e6d8ac2229a735c4b5039a132a734c2a706860c2a733c2ff05260832732c31b12c5398e15385bd0b41398618d89429cbf0d441854dd1854e0c4a6c9cd931ba138de18b892c9b7b0e24360cdd31b7a1b0253bc4271257109453b487d92560c5418e887c9c5b0c74716492b925638da72ec31b063a222a72dc31b1109396618d88829adf0a6c3748d6e9c5707dc7154e5784460c2a72ac0ff106134ee0a48d3b061d394e496831f112d394619c871e9c4f389c3604e4f89021772726c31f1141392e18f889e9c930e5428484570b961be436384e2996f128c2d38cb69c8f0a6c2da85f29ae71344265838d1ae51a66149836689331acc34c868f0b5e109424084989c8b0c5444f4e4386362542720c317126938fe348862b027d38f629985809a1f0a546874e3b8a1e374a71cc5b90bd121f618d887c9c6f21e418b88949c47169c7114e35883214cc2c14e338636223a495c319125538c618d887e9c5f0c5418d89489c5b0c6c4434e2b8b861b5a49cc31f127124ae18f892a9c530a2470d4e278d1e10da712c3151191388e28085c89c430d1c70fc5c10bd9387614485869c37075c11f4d3b829234ea70cc59906211c7e38f85ec9c2f0a9c1a2830a9c2b02041204e0b8e560c643b64da1862a1cc24cbcda1132d381e234846f10d1380605783508fff06343ff4d578b4a355a6fdc2f305c537e620d849e9bef0a6c15b4df58b620c8c2ef4de78b5617226f1c4871359017625585a700b9376e450831913212f0e5e187089b5314146ea4da58b2210ca2fec3390bf9368618e8315119d36062858578932f229c18c89969aab23345e54d4d863a237a65fc3331bcd32f66e486f2995b) (ReplayFast.packedGroup 6 0x1fb628187d28f971fb405280a10f96125459084810f6d16f66f685d1014a028c0108dc10b7a15ac0fc8aed964a135c5764f438fc2028400f8ba90f2e1c740948ac9022e1eca7a0c20f007a091277bc50f1ded08e611c825f062205ec0594f3f80ee01e46924f3d83a608fa79cc41119d53cde0688c4a8fe7206c41a81030fe53c7618d880c856b0ad42c74f1984421d8a070c0e112153c4e0d0824b03d93c460d6822c9dd7238408088a690df0c544f8485b8aa616020f9c28103e6084a076c85b01da21ba765c5c305d9363e25585350a0a363a756c2f90d31399e0bb81710ddd1a6e19c8ecb16ce399c34d4e8385fe3572733cf131d21396e1378f249c7f155427a4e3983ae132a6cec4171b39370e2aa8e389acf05f47884d578b7e155427b4bd98a0e2f6251dca3b1a012f8e23f8be2992f16a423e8c9699e310942d78cef090211246784d038a6e146a662c221061e0c2c07a893c989315146a44c0580ee099c78c4bad8352159420b85ec9703101c1cf4b7d85e607dc1064b779d5a17b25bac59108892d965b28b44829b2d2c5bb814d17012d965be814d16e92b1e6b3857a83731f4c3b281b90f0d159e136856682732b1c09c813117592d4e5908471163528ee681827491a3068c1138066909304ac59f483f92061ff40c788c8900b2094410848110611fe609381250136005c637400b80161cf600786ec8e77120439d818f031a1fe239dc83f0316230239cc739147621240c588d08e731ce4485818910dd1ce60c7818d1009194620183f70935177602a8057059d14ee29d84830bb9181e344866e8b1f169c62441e784d6079a274c4531aad0d9607f8436859b38fc21b42cb81a2065211acc59046a3a0a139c33b06c907962fc84c316a60e8c2bb40e1918a2d9437c86f10d8e17e462980e11daa0bfc48185ad04e6240425182cb03ca241c27f8539178208d42bc41e59daa240c1498e670b02079429984e9072a239a165cb650de609cc4808ed512061aec0d987df120e0a4c79e427385fe17442cc8595198a0b2c26540e19212038448088c516ca1bc462985a504e6177c19086f30d960b3479b42cb85962272166c4a10b3a12c41858eb112090b2e0eb8e5a84e714cc6be89071b8614dc305890481c3231448485a516ca1bc462986f90bf21cf44838739110a0c6c44e82f901c2177c6c0823586423c72070c9090b4a038439e8907110a0c6c44e858f05f22d94378865f18a61be42fc86f30d3a194435d873b0a6614dc29d853d0a72241448184b71a9214ac10b8c7b036613142c684a90c0e1784602833311660b2c166816d0dda09cc2bd80bd0469301617c8c048c0f0f3419085db0c0e050423c88f28b1f163c14c8eea8e73231439e890701c224245b286f118a61be42fc86f30d760a1439c8f390a6e3c9239cc2250b4a231439d8739036613146da84a1120a088436887630a6622cc2bb8be30bbe36040b783271e653ce60aa89049e2f0be478b473d852624242d28b650de2314c37986cb0b0e160429985df06421cf4442831b113a0be41b3473d86ea03640ca8171061e085c11089571209038648485a516ca1bc462986f30d961cf400980e1120214042858903120e0a4c2c385810a6615142a785df120a0c844ab82171e75038648485d91e72241c6e180e09e73141448184af1e6f132c6e1c1d703b62fae79f888496cb3cdc4428dc316ca241c5f5890919ea3d142858903181624025f5ced505fe174448185990b2a3224265889d120206e427f8bea96cb17646e180e112020a4c79b8b650a06143c4818ed512112d964428cf512120bfc79a821501962d92070c2931816161c2c084cb09a2102c258856b10ce09ac070820e9b873cdc4428f391206370c4838f411212388c7a14f41852606cc4428f3d1e85370e79c890303663cdc44285391e8a242417f8f41120213fc3ef8ce70d760c8436f8dc29e8b141467a4f399e6e221479c8f4392023d060ed8f3f8636227279dc30f06d605c478c4f399daa3ce279bc2851e6e240479d81b31e7a3ce679c89089e7b1cf40098ed505fe240c1b3836d064205d467389070b0e16041368f1899cf2f0467387de9e770a1411f8f3b1e6a242279dcf3712023ce62878cf49e6f0a140eb823f1e6a242467a84cb095e14244814f359daa0bfc56f8c47041932ce1778cb29a870bbc6a14f3381920fd46644f25894a1afc3678f2509890dd6146836a845b013c1ba422b842e08b41154d1181aa016c0c18d109a0b05b46824f31896214aa797c5470b013cb62a3852a9e5712dc36845f78b5e17dc67741e983d21392794c3cd0a5111062128440983714e460d4c9388be324a6b3cd670b913c9e14c85f299e733cc2e34f2592ae06cc791c217047d3c862a38d769e3f0a342c04f1d84de0d9a78dc6d1044239ba2e9c0570ba5196602a86589a4705846914f1981b2338278bc1d318f512e62f5826709723c5618780f50291356e2a88d5a9e270d9c6cec2611b393ab61a0833f01652ffe04e809f0acd2bc605680af0acd1f1657887c485cf0b9c0fe82ec97f70e347564bf98b8607dc7404be98b3a165417346018c5e18025f3c4f10b4112d62e184fa839f12d40e784ca96f3267405589b896cb2fac5b2822d17f52ae65b88adb16f22ae25adc07500ee0c42115cb5b17d208ac5f34b6397f22ffc1158b6286eb)))) (q (q (ReplayFast.packedGroup 6 0x2d041ab824d017e1c6c59b8a3b044e2cec62d8ac5876a2d12561cd01166d2b061008b3e956f15c413c43f187e23352392cd07168507c603080150166331c123826904be2cec59c8b3d034a07c40f680c10c9219ac1e38d291692145c3928b468fb313cc6f043f180621f6212cc24d04b22cf45a880db081634221e8c3f106de0f42559c203167d2ac66388b4f16860ef45a5462187820e841b98b4283e3005426c84d7168a2c8c5a840e5848e097412f8b391682069416381f10c4203920c8c7e90321285e0af816116620b745a0485981e23c2a3f6c35d016d1fa609881288fcb092466847e1968a1f761da8b4e8fb7060c66d47d9967e07f459b47d38a9e2cda069c05b01a602ca044c08901220fcc1f883f507ee2d145a38b4d16a201e41bd8d9d01a22cf23e7c24b04a22cf46868b3a8f97162c5a2437786ee1f6a3e0c05f1a02019459b802b035600cc014837716851ede59f82d716611ece1d68b4e8f5f1dbc066412982522cc2399c3ff0e662d323cec24d16811e5e59e879384162cfa3bec4d903d91dbe1d783a3155e31c45a1476585ae2cfa3afc3a716851d661698b3e8eaf01bc6fe474b87b62d0a399c3f907e62d1c5a480791a211a9e2b884d70606194e037806d16760c1c59943038496015c37686170ca6067c0d286a7044a2cec2a183070a2a0c0c7394725881a01846638b3b034a32141138b3707b62d0c1e08aaf0a9f082459f417798f22d12068c177082601845a780150a9e352c0598b4901a20f1c557454f89e62ce412584d304ce153c59d806f034a1bb46908b490e3b0fc42c5cc79168d01f6598858b00f91c6e0fe8b3e82b7056c0934711805e2d12387c70f162e0ebc617470f87460ea459446a585123cf209acbd115b604d45d04681989a285a33bc52510b1186e30d867710fe040443c467781fa03fc496461b901a1fbc08188068ba313cc6cd40218042090a0c0c18102fa03e22dec31102f60c2a2ddc7fd11b604044504525983e395445444fb8b3a149418844f583660552109c3b9186905360fb82128213109422684328047109c07f8432802b13ec27a802300e6007c00a80750dce1c4c39681090eee11b401ac035029914c60ed8c0a89f70c7427d831506361ccc6db872489f7008c288831d0e9513d605080970329008600a80210512078a0a8c47d1569008e011815089ab0a242c04023814a008c1cc41518dce0542115c28900e601dc12041b99a6614b20a8c1b902a21e1c18e874c82a308ac050809703260542115c07700ea38646e34151802a007c084807300ea08ac1da81508457005400f81090e1e1cb411583150e6508ae050801f15be0bfc0948b70837310e40dc84d50456302c0fd84f484573a5c0dc80a309aa08ac050835109f6081429844fb8372135427d80a3004207e46f687e115d61364581422b8372135427d807700ea3a5c19c822a89f701cc03b8f0704161b9c27d45318ebe132a27dc07700ea0c4475a85ba89ab135427d415182a22d9227dc5310dce174458584fa8a633a5c0dc86e709f60ce43b7853106361d6227dc4fb1d2e028c050807700ea0d44115c311045616646e387e089f706e429886e709f616ee3c3831b0ec913d603b807509ea0c42115c0a303723cfc052856b004207e457684d9045513ee25785bb09f63a1c605453180e601dc6dc41b9812e005463781b889eb166430d44d5812e005463742db966e13045a141b985b606e426a8ba90fd913565d487e088730a9c5ad42db837216f405180a1087213d411584d90fc23a5c6e383508457028c052807700ea08ac2b5875705b508ae051802103f201e4577807500ee08ac57a84d50fb21d5c29844f5814600840fc807900ee13d433b8aef04562bd426a87cf0fb234f428687dc8cef028400f84d90f9e1e5c33b812900f201dc28687dd1b5a1c743ec811715a62b1233bc4d90f6513d627a84d90fc213646f682ff05fa1e7418a877c89eb007c05080a3004207e427a8129158513d6051802103f2176427a871b15e513d603a8ad702ca01e4577837107f210fc238848b0d4a1a041e744398b322d6a16dc07900ee14ba115cae90a2e2bd20dcc07700ea386403b807503721d5c27a41b9845606e405280a300f201dc69941b980ee01d43ab867708723a5c11585bd0142005401084fb16b60b6c7748db70dce3b540dc81e30f6e10fc5724439887219de1158710887310e4050801f024510e626985bd00f201d45608acf159611c41ff8371079e1a0c33b839708722b322e8c3150f0d08f62e181f709f61674172422b8ba208ac6f687e500f201dc57c8b05047a145c587423d845637b411e87d28dcf01dc03a8d8484572c2c11546758dce19d40a2475f8b3a2d6a115c5d10fa61f94115823d8a9a14343f4422b80e601dc27c81fd040208f43b2822b0ebe145c5588ae104622bda3afcab7160208c4573422b80f201cc03b8ab304562bf22e8c5bf096e38fa2dec07900ee01d458d8afb15b216f42e88d311d2e1f9428b87cb164a179c5a987c08e37179c74b4711814a028424b45d18b7617442dd807715f601cc3af820103fa1c6c57f823d15c6089c388475f80ea01dc27d87578b3a0c4238dc0a1003e0bdc0948ac900ee2bec039820103fa2bfc11e8ae3044e1d7c3ab45bd9e861fb428185bd0142007c17b871b02521e4c56481170f5d) (ReplayFast.packedGroup 6 0x19f416e82df167a05740178aaf001e00141cb81170c890b7e04a8b31043a2ce459f8167168a10040b2808700da015430b8ccf09c208146f28b3685bb059c5a28401012a2cc40b2808700da087459c84e103dd0a0e0b38b45012a2cc406f801d003e071405a80c301662d242048405169a19e45a3421d843a2d3a13cc167168a0254598806d02ca037c0438ced046f10f45a5421d82ce2d1459f82030c0107c612f8265167a2cec56b8756830f2acc59c41699682331c59d41679a5a101c5a4809f002e31bc0adcaaf028b0f1c5a740f195822ce2006c0d7166a04c400640ef858e07aa04ac02702b62d440788765012a056c5a8826b167203bc1338b3b19960b0411b40ef812a056c5a8826b1672015c0778b3304ce2cec0d28261167a2b5c0a280b100da021c01386410c863394309821d07f2145431940f1812a056c5a8826b1672099c59d8261167a2b5c1368b41016203bc59980f301e2134c275879d1689056e04a815b167a096c12e8b3b1672059c320816909a6337a0b4c1670c8202540ad8b3d04ba2ce412d8b3b034a1c4404a80b10735059e04a815b167a096c59d825d167206940588087004e339410e85150a2e18ca0adc167168a056c59c80950162009c0fa83a082cf056c59c8167155e014c0778b33012a09a45a08ad7028a02740368087038a100430b85f502d20d4c1ab8193166905a656b8ab7169d059e04a815b167209a41318b3b16822ac459a835715ae23440ff8b3682bb2b5c2708bf30fa5056e013837115ae05140778b3300da021c04a80b1004e07141cc8b4509c207bc1608126828b0254058809d01de2ccc00e801f012205a40ae8167169a2cd45a08c7515622d4455787e1038a07c45a74095804e056c04a83991689025604a8b51003e00740e2815b016602d42b58b4105ba2ce40778b33010e13842008186812b03bc07980f10f66025427d85a0812b02540ad85e50ad215b40e280ef01e215ac5a087b30fb22d1c00f801d016602d4599808701be0b7c1a8835305062cf413c86550c5e05141e945e581de03c407987b30fb22d1c26984eb0bca2d123ecc52706211ece04a815b0ad62d0407980f1004e3a2c26984eb168a1794319c3d9168d179600f801d038a056c05980b50ad62d0416e8b3901de2ccc04383f9030f061c0ae87af1669061e03681ef0582337204ac01f003a07140ad80b3016a15ac5a082dd1672015c0778b3300da03cc078808701be009c2f285e70b422d340b48187168e0fec04a41878a460f6204ac0950c6605120adc15b05ba03bc061873d1692101c5a281870f4f1f7455741879666030c5a48405168e10245a68471080e2d4427c8ab1166a2ce40618b49080e2d1427088f7030e21920adc56b16821e9c59f82d502b51e9e00b87b3081a10145a28b49013e1e9a3d9c0ef166601b404383ef05ba2ce402b80950c66027c06f8017168e05145a6841308122d145a487a7875e31bc557479d82ce021c01381a50eae337c1fc8641168e33941ec851504391d966f08b448e7b007400f81c5016a030c059840b16911a1639e83968ad703bc19080f106190dc61fb8401169231845a242dd8eca08de0e28126810f007c123801d038a08dc16e8b51004a021c2b581f90aae02cc5a78371168a0eb45a480d50c030ed4557456b810e2b0459e824d15990dc6043837105ba2d421b8c0270fb10b7616e8086846f021c11b8b5105bb093c5644295828a2d1a11bc237081610545a482578f662d12128c2ab01de0b741864237803e091c00e81c50166021c0138017004a3a5411b825103f215942b58295068e1e7459e425189da2f9a11bc027003e007400b8e95010e091c06f8025038a03cc07b8b3107b22ccc5a3823709a613cc5a2830d0cea336c5a6423783f22fc42b54087810e091c06f8027002e007400f8025038a2ce412b8255049609445a88b41167a2cec3e78b4915862b4405980d3166a2abc74a830716660dc41118237051e2cdc3d38565169a1a140798b3107b204c45a38d010c020512342c4eb0c6b0ebc5a24371967209545a08ac304ae2d441b883d38fb62d321b8cb3904a22cec12b8b510a4e2d1c28a825516820c1c599809301be009c23881450c6a1a141e983711cfe2d12561cb3904ae2d4420a8b45003a144c3e7c25716a2071420587ce865f17a42ca852884b30fdc20083fd16922d145a380790dc9018e2ec8b3502be0b0405a8097167a0714031813101ba2cfc1698b4104b20d5c19786670c0607f4561479395622cd420a8acb09a60e841b987929597092c06281a103da333c5658b4d07ea3774567c0710b152b2e68a879396861c961dc8b4e8d93098467041c5959e0712324c3bb0e49071655781c5168a02bc04d8399018f006c63740c38186031c56941c5838a144e3d98b4885b713645a741c5838a2cf45678793155d0716057809b08422b3c557854f0ada2b3c5578c63169e0b6c5658b39166e0684137820d159e2abc5588b35018a092c5a7809b168600ec1d38b4518de006c63284d303da190432486430c761b2432b81c50a26191c13c82b10b8a2d041a9834506012b661e0874b8e962d1a56bc0c501822b4e59a8ab1155d2b2e5678aca956f093c55b4acf969e02bc1e08b43076a341c5a24acd8eb22d021bfc37f16891f2e20083fd0f952b2e5598aae95932b0459e4a3b955e)) (q (ReplayFast.packedGroup 6 0x2cec094875709a60f04072412981a204745a28061080e07145a78015016609b409440d1823a2d140ad80d1168e2d4408e8b45080e0714030815d0252331c59d8517003a2ce40d2806304960bac66f415d81a22d1c038811d168a101c03e806100c6007459c824b15ae07140ae875701a605a20aec11d168a056e2698b8081a701f4031801d1672092c56b800b038a034c0f741299682101c0e2816f02c22d3459a8d271a42330c24a40d1823a05da03ec11d168a01f45a883fd0b1501f603e80d1169901f6031801d1672092c56b8057155e025403e8b41023a2d1403081c507ea100c1fd8b4916a22d1c1368cd681a302545988091023a2d140318ad700ae34545a187251692003c0688d9a822b0b0400581c5022a04a2069c2c701a5007600e805f81e22d2200ec01d04c62cec1358b5100c62b5c02b8aaf169e15c438d8b370436145c56c401d803a04745a2401d81e22d2402f81c5080e0074059411d80ae1e9a078c05702b5018e59e8063169d021e3f48b3480c703c40318015038a135c26c8b51168a0984382406380ae2abc03180611589018e0318b51002a015c0e28167023a2ce427c815d1a1602cc59d808704be01bc66f8b410c86015c55783c1168634543e58b271699047608e81871689047602b8aaf04ba00540e2811c830f015c300416780ae2abc0ae8ac500ae1884557415d802a015c55781c501620ed45a2811d8dca0472031c01500ae2abc0e28063023b0f1c5a4405b86e60ee45a140578f2e153c5a7815d16a2005402d8057169203540e2811d080e02cc59b8187169e15c41238ad715622cd426b81a103da321432182270cae2cec3238265168105765a7801500b6015c5a480d5038a047420380b315ae2ac459a826704da2cec5a083570a9e234459b411d968a015c5a48b4f18c61d7a02bc187001607140698b4f00ae0eb45a2405795622cd40af824b00ae2d3c2ba8ad7159e1c7430b85f50c8e2d0459f86a704122d443c98b3681ef05b404a8b3081eb2cf43ac8b4101ea01d46e840f581ea285c1608ad700160a9c19586670cd2180c63e87c105c22cc207ac1310f6d01f6598816b00f903966338b4281bf12c426740d382462cc2061c0131809021e5578ac5010e2aba04ac00b038a048a043c0c316920f046a08b4280c7036c364400f8026003a017c4fd1671003e00e81c5001e0984689401d802a2d3a007cb35155e2cf400783ef038a02cc00e8b39005e021c03183ef038a1252043caaf026228ec5a7402f87de071466d401d838a38445a085e707de1252007c26b04da2ce47088b408017009c0b38b45001e2ccc07a80f700160fbc20083ff07f22d445a68b4707b2148c2d085e304ed002e0058b4d003a02c40e2848e803b00740b38256803b002c5a6802f02ce2d1404a8b31003a007c0e28b491a96102459a80b302be03545578131046e059c5a280951662021c06f87e300e20ea43a5402f803a007c0e280b5018602cc2048b488017002c10e8b388017034c59a80e5167a059c5a2802f16a2138404a8b31010e2cfc00580bf02b9002e0b6843f0015034e0178b5101ca2cf40b38b45012a2cc406f80d304be2d04163811d1a363412069c0e5167a035c0b38b45005e2d442708095166207140698283058e2d0459f835d032500be0728b3d012a2cc40b68167168a10fc04380df038a098439e802f19da07c41638b3516820d8406b8192805f009c01741f181ca2cf4130873d012a2cc40b68167168a10fc04380df0fc604c4424815d84162aba072cad701a70254598816d02ce2d1421f808700ab0b6c005402f80de01c459d8b4708220a52005c67b00160e5a007c167168a02545988055010e01b40b2821d1672034c59e815d15ae134c0078b4d087e0ffc30c867d0d09003e0078b5101ca2d042f3801f01a62cf4017801d038a07c477a80b281cb034c59e821d1672025459882c701c9034e0078b51043a2ce404a8b3102ca01b40b38b45010e037c00e801f038a098439e81f10166034c06b80db155e2cd45a4813107e62cfc5da8659169a0b0416387ed168107c60078b5102ce07c45a2415d801e2d440b38b4502ba07c6205851282bb05040138017003a007c0f88167168a025459881c5001e2d4459e802f02ba087459c82c716821f6c5a6843f003e00740598ad702ca021c036805504b6186435486110c5e037c01382790bb2122c2388b47052b149c1ec427990ce149c14a425b812a2cc410e8b3902ba0b1c5a08b3d005e003c5a8814102ce2d140138017003a007c0e283ef07fe0fe40598b4d168e377c29381f19d2a0c420aecb3d005e087459c8167168a0254598801d003e07140728b4102ba0fbc1f987330166033455786d91669057659e8ad704f103960178ad7043a2ce413c8167168a0254598801d003e07141f783f301662d2406a80cd155e384459a402f95ae003c5a8821d167202545988167168a009c0e280b104da2d04163827907fe0fe45a68b4707b2157424b400f843a2ce404a8b3102ca059c5a2808709c21004007802f167a2b5c16e82c703e22d02017c00f02ce2d1410e8b3909c20254598825b167608dc072400f82ce2d1410e8b3909c2025459880df003a007c0e2800f016a030c0598b49081210145a68675168d003e0b38b450802087459c84e1012a2cc40b2806d00aa021c30b8619199e) (q (ReplayFast.packedGroup 6 0x325c4de41878612385474a41319e3e04c403041718a9a188a0b6c939030e0dd44d889c90efe228c0b6847b0902279437785ef0e3e05c4602806082db24e40c3803306ea06144d8816d1392127435786f51c06278c17a898110562ad44d14187936205b44e4832111460ce44f2848119de1c343598cbb105505de6e48cac82db11444e4416b9b1a17220b4c1f71bf50036205800c82cf116c77d416181fe17ec084415f8946140c271402f805e30d20aec2851c35045608a8c470615056e0ad8aa50a7e2aa20adc5370a722a8a0a2caa7155a14d455541398816351209ac4ab0a7e1392098c40b0d3235c406c800c8253218475e884d08b2293208ec2f10219046608b82ce822b09a40fc40f78d3a1ab40ab849c81eb06cc65b40f18672035e06b8e8881df0a441b640e5884a16a467940dd81fa040445f40d786d20d9c6ce85ea81a70c7c18c894e80330064012810a81a3013469540cd8b76033407f81031051033642880fd134102d62df85ec81331854745830a812f1ce40cb8bd0812b12ec04a850f0a122a6204ac4bb153e12fc25d8efe8123142c62c4089978a13045ed40878442090a03ec5470bd50196140885a80c715147954061851a161a02fc54b1a5d016e6a1804b1965015e2e6813b0c521bea02ac0fb1afd014e0e98ee680a3014407f81011149014646f80fd1349013e0be8e4280670a341b3402f8e1e0eec58f402b827204d200ec2210a5d003e0eb8c0a801b09b46cf400b835215a4208852e800704bc5c6400180022ce45608057155e2cf400187e08003000400e80990f9e017a001c001049a2d041248b3b049e2d441258b390eb2316a000c01d0132000400180890199000e0008057001a007406e8003168e002c0bb4003812a2cc402b83fd07f6000a006c00d0002024404a8b31003a02d404e8057155e071406d80d704b22d2459a8b5107ea003c0988b4d16722cfc3f684fd168100360008091012a2cc400e80b500ae2abc160802b1672003400082c100562ce40178419003a026402b808901b900be04a8b31003a015c5578b49019a036c59a86d9167900ae160800b168a024404a8b31003a02d402b8aaf0e362cdc0078b49019a036c59a813101ee31f407a8caf0bea2d3c01585d116a100ae00e800f1692036c59e80cd166a15c432383071681003e0058b4507ea0fdc5a68b5109e6349a005c0951662007402b83f308020ffc5a480cd00072d440078b4c800301f4017800100062ce4329801d016a015c1f88aae8007015c5578003166e068400e80b50002002c2ff863f03d600cc325802b167a1f9459d81ed012a2cc432983070ba60594599403380062cdc0d0800b0bfe18fc0f58001003a02d402b8aaf00a60454329860e8017000c59b8057155e00c404a8b31003a02d404f806300c9000e04a8b31003a026402b8aaf0016000c0988b35019a0eec5a18033199e013c037807116763c445a3404f80ae2abc00e8095166204c459a80cd07762d0c05a8ddd169a345431a4033803a02545988057155e000c0988b35019a0eec5a1804f0066035c59e8001016a07b40f584d3022a045c02a8b4f168a1a9c02d8de116a100ce02b8aaf07762d0c00e8099012e002c0cf8029075e0dcc5a240038002194c001802f803a0254598815f166a03340b68b4d00ae2abc1dd8b430ede34545a2400380562cf404a8b31003a02d404f8057155e014c30986450006190c00281ed072a0dfa015c0010ca60254598801d01ae2cd40af80db169202d404f8057155e014c322803300c1000604a8b31003a02d402b8aaf168205ac0008b3d01ae2cd4098802f1592000600e80b500ae2abc029809516622d040b580010c1e17fc028809f010e2d0c0158b39058e07bc06984d3075e12445a2402b80a202545988b4102d6015c5578053003a02d4000860f0bfe021c5a180d1005600c459b81ab003a026404b8057155e002c01483730fc10346028809516622d040b58057155e014c00e80b50002002c0e286450fd22cd407880cc810f015c5578033010d00060288b41012a2cc400e8099001601bc038800100122cec5a380d1166e06b41168b43010e17fc31f80ef0e362ce2043c01d016a015c557800b038a0eec03280cd010d03460388b4700a22d0400e80d1166a1ebc0bb40d180ae2abc0368b33000e0254598816b003a02d400581c502620d5c68085ff0c0a24f4332861d0c722d3436d819109020cb2028c09516622d040b5801d016a026402b8aaf00160b040688b3901ca01bc038800716762d1c0d78051168608b459b80f1019a2cd409880f78232334c6804051803a015c5578051167a036c1dd8b4880a3039400382c1012a2cc40b5801d00ae2abc39280cd166a04c4028811881cb0b0402b8aaf028a034e00e80b500ae2abc0298b49019a036c59a8d231679034604a8b31168205ac00e80b500ae2abc27e807d812a2cc400e809f00ae2abc031c131166a03341dd80619686341c31a4055803a02d402a401d823a2d1400e8061082603dc5a6406180c22d2408e8b4500ae1924557401d80c22d2402b8aaf003a0eec5a1401d823a2d141b9811d168a0e640308b4900fa04745a28063003a2ce456b8415081a2d445a3857300e20e7426980d306062d02030c07d023a2d140308063003a2ce41258057155e2b5c0e2840701a22d3c00a80b304ce) (ReplayFast.packedGroup 6 0xbb21bfc54700fa34642cc859506fe0c32248c5470afd122e5d685ea88e309bc0aa428784f60a1c059420d8bda31cc2f54043842208340218d3488b3006415f42cf8f560524157878c8027004c16742eb80260baa078c01301e1072600981c8887f004c34d400d802600320c3c013030d04c60098130887b004c687439380260e4a02fc01300bd10360098cd686ef004c1bb4239802608e2203c01310c5101600987c68807004c5bb4401802629721fdc0131ab50fe60098f3a8703004c1c0433580260cd21fbc0131dd90fce0098e9487e3004c74d43e1802635ca1efc0131b210f4e0098d4e8767004c69b432f802631da059c013016500a6009802881af170406b414f8a8e0cbc1ee857e81ef11f407b8db10e821a1c0a78ede81ef054c07b8d9481af004c19e80d6875317e472d8578865f004c2a3857f1e5e36b419785291a6e165403e43a7802617041988d370bd10e8e1108e6f00390e8607d87b087371554795439780263be21bfc04f0a510dc62aa8dd686d32164091436182162c421abc4ab17b1015e22d805684e314d4138416b8a0a169c29a816a814f029c1ad4351884a369a19fc5350aed0cae7168e4b12690c26446831d127503c619c8e9701e10c1607f8108860724cc22f892c85eb23cc473848712150bae03a8bb6852b26dc14a89b884270e9c10942d1986630ec1d18c40844f172437986cb02d6089c28d428f8b4e363a05bc87d051e0b4425b80b717960b7e2a384d485a30a3c43e82210da23cb42aa82f4851f21f4110872d0e520b4400e828f0b7a0abc16f828902aa0f5c0e442df90fa088416886d1060600745e5800b05d60b7c44f428f90fa0b443688303051e08841a88f1506150c0e2ac854b05eb02dc5e542d1851e21f4110859d096e0c2c2de80b706a22f2c136827d0a5a0b6c1ef8582851f21f4110872d0e520a9c70b830b06860a3c0aa8087019e02cc17084b7016e2f2c02f82d10a590b8600e84110da10a3e43e8221054e0c2c1a18e170e520bd400e86d1082236441478bcb00160b840eb889e851f21f43968729051e0c0a17ac1b310fa0884153830b0642328c25884b7113e22842d682f50a5a14cc2ef87070d761b4c2808ba9132d0bd625b8523175222844cb80b7179621f4110872d0e5214b479886d1113e16742de80f505a305541ea828e816f228443e82210e5a1ca42b682d1016e1674258830b0b7a227c17a8997060a14cc29c852d19460d242c781b302aa021c06783d501650c164cb887d0b4e05ac2c7826f09e90bd62b688a105a202dc43e82210b3a16f418588a10e520bd429985390a5a328c75283491b220a1c181c07f05b50bd643e82210b3a0c2c19084b1113e16f425088a10e5a0bd42bc826f02aa06cc67386d319461ae472886c3112616d427188a1072a226217ac32110fa088439486df0dba1aec62987df1b4606cc651815506920a1c0598ea50ab614b2168c87d09fe0c0a05bc89510fa007436884110a6622841108bcb0e5a1ca416f889f016e15e436f86e10d761bd43ef81b302aa021c5b98c6b019e02cc1a585bd1c460c3c1688996816f21f41378155036632dc05b42eb912a21f47958555194614cc17082a7112637d438486f50b6212dc175850b016d0bae44a85c9016f02dc4cb42e190fa3cac2aa8ca30a6612dc110830b05c20c84048899685bf21f40eb808707c2037a05bc87d05c20c6418a82df11261b44299801d08220884396872905a20c3c05b826d05d6370c796834b11422f2c05985b507ae0bd2181c21d113d0bd618c831511360a6443e872d0e523a5403f81e1010e264c44f81b3084e13fc31b42eb86320c5444d8893079a328c6fa87070d3a2274622889885a30c6418a889b055e0504182893d16ce328c168889885c30b7c36882211af60c2c2de826d06a216e462785a085bf088473182a71c2e313c6bd42dd863a274a16dc22104810b3e03b8722858f026c0578420852b378c4e7428386720c2a13ccc4d18aa37d213bcda91abe3a8a135c095183109a60288801020620b20adc31d110105160ad814484cb088479842638b32167427b426188a210ac23e86fc84bf128c1c48dbe84b7096c23584651339096e750882484b32ef456a83b3177d095e22f8db0849f102c210424d8aaa3522124c90b08be238a123c1d7051213442c383e7048908de292867711c603f44d441c983920754014422d845a3bac07f80fd134d08b642b8803020620ba10ec4b11c7105b60b68a37120a0624436421b952e2d5c49140d99d2e3282006c0d9001904d62d6813483e3112c24c41ab8b5e393a0d4c1ab198504e605681a881b7036c09c41ef896e355a0e2c28d047d06be1a484b8835b16a472441ab977237620d4c33f1d89067e00b86fe8327092c3be41918b2e1822017c02f0e1e0ecc1d583a5162900be0178191077e0edc58e419198520f14589402f805e30aa0b6c16d0316063c465416d8ffe2112011c72f139226c4228816d13c206444f2802313c627244d884810b5e3302011c82b136206444f285af137a064c17a898119361a5445189a30d12008a0c9c5d5136227240c889e5090212340b689e113b206a460d4191939226c44de847d085606444f1877f0f021a6c17a89811056115464e869711461abc65d40d785e6035a02bc11700ad06460b689e1139226c42298e9d0836))))) (q (q (q (ReplayFast.packedGroup 6 0x63618f8928823b0c6c3f740f3863621ea00ac015031a171404a80f3004a14442848a19023a38e4634859d070621d46bf846f189a03ec3798abb14d1063600a80f3023a00940c0c6a503a60a246238f40829b16a42d58a00823b03cc08e8bfb03b639ac17584cb054a166c2ca82bf01d206c2079c14d002a143c288850901e62a644ed8a6903ae38e423184d109420e0c0128a19053616ac5348dbf084a2a1a079c01501e6091c0a6c0150a12047e128893681e7142428784d881e317ac0be82ce81ab3aec58383b51819010618d8946806716942ef4015802a003c00a803303b6302c00a4033806614441274033802a003c00a853110fa005470783e51b750056012850f0a22010400a8a7f14c228540198a3f189a1bcc3448ed1062a274c0e984e507421a8a019c0330a22143c00a8a6114fe16fc07882f901e500560198015035100ce01280330a1e14440208aa114fe298450a80d5023e28fc1918703090e2a2a08fcf1701e7274c37b887081ab00cc287851112de365c019850f0a22298453f88710dee12ec4e940338b8a04bc01940418a1e381a019c50f023a0094019804113ea0cec08f814c8083143c06a804115050356287811d00660354079811f189a1bec0f88a3481e7047c51540d5804a27fc41b8c510df607c4505403381e6035465886f30df61a24359803281ab3c5c06a40f39e2e03ca019c061083200cc0218375030a127c53c8869060a240208fc2790a66135208ec50f055212ec287832a81e72a0c19d83f70dee0bba06ac99f063a236201ac3171289009601a85c1004a005406a84b10c1634fc73581ff05561684079834705cd03560128111023a009408f80d503ae063208fc025006a035416a8551050207340ee85c1056e0bac1a782ab023e0b9a06ac035068e035408e80350b82122c2f582671ca1035601a801505aa15440c0834f07f610f42c380d505a5060601a85c10bda009416a8551099616742cd8e6b05022fec175810d03020ade00a843d09e9063615b818c85af07dc25a411d806a0094742855f001e04746b18e50823b00d401285c103ee047426640eb81d6042a08ec4af02390b5600a857f074e1602169c21505a6083a15bc50904a10a061a68553066106362888280806b14440128035031a13ac15b418d8a220632139c31b12bd0636012818d096238e401a8273063614244b84273804a34fc25884e8831b00d401282d5031a0b5c233831d04e6245a16bc035031a29cc5378c2114a6138452d42d5831a00d42848874831b00d401285c3095e07dc7428d75082a0a9c0c642b782220a0628489da84e7169c2e586f30d1204043cc81f3070606cc268425186360c74444424f849e24ec18f88a4849f0c6c18441ff854e0dda0f9c5cb0de61a2432e8da5056d06463658d02831b170c578856706d23b2a0bccbff049d04761c58e808223076c77340f9929a0c7c46140ed830a32a2073c0ed182d025e41f8189031a21aa021c32106ba38f442e403589d600944258e6b17f607cc0cb82eb004e0aac1ce803505e204741f080430b3e05e407982d505ae0b642d084b1012e083c26387c4812f0a0414482230625010e1048c6f0406082c268860b10ce044201ac4eb004a39ac5fd82eb03e6065c42580f902f2039c02181db07c213ec01e8c4b040e00d420f85850a66025c5e880a90e760bd2021c0251cd62fec17584d104a2010a07cc0251cd62fec17582ab09d607cc0cb884b04e6076c0eb810d07c22ae401e820703fe0b8c0c880f9060e2e345b1861a87c314243fe885110522f3442f42eb802a1012139c02518ae00942658be90b3a166c1f081f3021a03e41838e2910f907ce5fd801505e60a4c6be85870816107c63781f309e609cc1758cbe89f72c245c6813717a11016014840509ef0e2c26443e1802a13441c583e080672cb400a800d9e3e0184006803289eb161c279c41f083a02ca275c0251c1e12bc274c38b17f10aa602d82a8876710f4107405b86320c5c44340258a12143c012805b147a2744029896c86870c7c4a9405b80b60b961998eee853f00341b6426386860d140594123853e0b5409180e70579078e1d9857e833f3cdc1b6414d8a1e2892098c5a508fe3252088c58518c6083a012c05b004a3a7c088404190e629940b08912804b07dc2e1801505e60a4c0988b7d029a01040128f371dfa078a088c1f704c6212c172819f109613a408884ea85cb0b941fb44eb8a1e2712274c50f135d0fde28789d685cb0bc404b426383ee0c5442582e504c604442878a2a84c7143c51a411199621bc43498c530b4a13a40d58481064214cc131811109f10cee2878a6485df143c439411187223b2c088844685cb143c52142a9918e0c7c4a84025804a0aa4172833b05d10b762858bcb0a16233202dc50f00b6171404a405b89d6144400a890f05ba170c177805b196636640fb83f689d7144451f8319121d12d61538bf1068e0bb20cfc2f1033d0cee19d8122872f0ccc1798e2a87273914463437d86320c744c7419f98f6076402982a7002a170c0fb82e9033e0e5c1c9837d09690fde14f8cb307ee039c17444e58a222a42270c48108a602a21fbc3f71a8513664e8831d12191306480831d138912ee1508c8905f207646468b11097303a4085449d866a100224cc5451af9125e08b85f6892b14dc1d442ed82f2) (ReplayFast.packedGroup 6 0x205a0b0c1e902c20ee41dd8b2e82c32ca41e08c40801b0034596404798f2366c6bb402f85f231ec01782f9040e067a017c02f1dfa011c756817506f2161a017c04705f208540ed802e81df04a43e2402f85f20764017838f004e0d82017c16103a607640178c7905f20fb40778b1082c3011c17c817306d9011e17c8c7b05260be40ed81eb025e09ac0b0827f05220a4c1298047092631e40ed8d4907da13bc0684253858e036c2068d4883d70be42eb4127824e2cba005c00b0a5507a66198c2f078e2c5a0ddc04d071d00366db800c824f049c5cf41a598662cbc3e283bb17023102096c3730925049e09681268037009c00d810a832b0274056819481ab03540d240ef8dc603bc04141a5961a30541d78c1083470e247138dd2833b14d448d404b85760af4025819c82e731fc68e413f8c5604fa0b0cf170975057e14481f71e8105364c58147863a230a010c07700e6008412041138b3a0a9415184cf07160e3401441099ac214646a982531d31037618e88be81730c442de8d8a806b212c01a4067862e0c54403405d980e037441e405b87c20da202bc26900a2215202ac1a500cd00d602a8035140627e441d8161116d0156174805503b6005402b814d006a171c379868900ba016c3d880fb1b6229d202dc03505d2015c00a814d0b8e01540ed805d0de61a240f4805a80bb289c52887b101f6042202ac03506760ba402b803500ba01545428a7d071202e202ac03505d2015c02e8015029a171c02a86f280bb00540a685c70de21a4c32f86f90d8e297c4298a5114ce0bbc1ca815f0606111c29985db064211ec2f78a7080b71ec4770886c80ab074c34482e2806b068c02a83e1006a00541748057029a171c37c86c70de61b2c34480550302016c02e8a050226280202ec05d10720c141c9405d884a0d3402e82991afe03ec3518a0c822705ac1628ea2806b068c00a82e900ae05342e386f90d8e1bcc35d8055028e06040898e3b0069044e0a685c70de21a4c37c86c70de61aec41a87890f1627cc4fa89f7128631742528345035a0e540dd81b50a82139c0f586410be210b40898444828f05340a38ef700b727cc4fb8a7b13f501560d1801504e2016c174805702e6076c02a8c4d0df618a437c85f90d8e1bcc34485ab062e0b8c4b48967101e1ec4255816b0a6a0cfc07d835909c60ebc09f405582e60ba40ed82710b5631a426583830b3a01545ef417385d2015c02d8271034616ac00a8ef702e60c5c764830682e7313437c801507ee05cc1fc405b84e2068c62686f30d120ba41aa805b18d20e0c18c8317191e220202dc35504e2068c2d58ef700b50d561748057030109c60d18c4d0df217e400a82e900ae0d54138817307e10d560d1827505d2015c0d18c4d0de21a4c32f85ab03a60a2418c88d30fee236c3d883950606045c66c8355175509762df897e83f309740fc43f9863223bc47588e90a6a0ea2138ca53149e09c4147816b058a256a1fbcc4d0df217e42d58015063220043fe87fb04e20a3c0b58c5d0fde085c13781b3047d0fc6428885504e20a3c0b5880d058b085c1378f3c84eb0c6418b887e844f0c5c40341a39d2600542e386f30d12068c4f5883313da0c1445541a38b8a00540d180571e09068e74980150b8e1bcc37c85f90d8e1aec1138a21145a38ec51582750562076c1628a2f03462fb2162c18106b909d62e28f04844f3a4c00a85c70de21a4c37c86c703d220f44218425095601741ca84e7058a158a0f4c01502e7045c093cbbb024e33643fc8173173e2cbc09b8be482cf0fc43fc816680cf08a403341a3895607a4147853502d60cfc0d18227019209d46f881c087e3059c0938cd902e613ea1f0c319062e21ea1dac31911250e9e18c83170fdd0e8618e88c083d312ac2a081e8872722e4457834d1169051e50a8a1114260d344ff401f803e051a1c2c4b309ed0df674b83f8847301cc11c41af815a06ba1abce9708010d362d98356868b0e1425384c285d31714180801518310b3e18c8b6f1139015e02b801505420ba419d834d0a620aa41a28e9306ba171c37986f1059e0d0a1bbc7f5063e202a1b4c8ab063e2502069c0d311890d764a5831f11810b3e252835c80af212c02b4109802a29644fc837710a5015e00a81d30b9a1bcc34487b101f6014c00782cf06d20df408488bf144627ac41e818b00ad0df66e48a2086d31a2418c83690212235c45687f706ef063c02b436986323724469436791ba0424476435d884a3c9c769434d92c20c5c18c87ef08b622021a2c3170632220443d887f189a109476e434392920c7c45f42e98542048e2e181f705e21b5c174834502450cee19d8955063e232a19dc3170632222a189c07f16a90c262de8e5e81a30a8469580d103b21ec2183c2a1177633643cd8ee28607045c5ba8ca485eb0d2c1a483de85df294408b885285cf0ce424542cf859e0c6417342eb9b62361c674847485cf28ac0848a2485c70e8408441d183a207fa16cc33901690b56181831f112e117c44e42d392f6117c4bb42cf91b2042447442b78316127a155c9cb08be2692073cddb063a3892015c02b01cd0a7e1be8392828f009c00b840107e2087c0a380b2829b169c0a64279863a277a133c9c7063a240a128c25111120c5c464425186320d0a0ffc2a308b107362c08367053e161a0d8c31d1c61)) (q (ReplayFast.packedGroup 6 0xc842998f1a812b33d437980951b92026207cc4630f69004e641801281e714cc79440ef8032264a075c2f306663572074c217051d036e20d813081a70c841ba40d192620c7c44d40c1863a03ca05cc33906fd02ce19c836b18fe399c1e940a98112227204cc1b11ca5025e04b831d0239025e403831f0fe102562348beb01130c7c18e893280b70c7449f4053867212c4748807b06d5013e0be80b2809b0bb4186404b88c602aa022c60b002900fe20584090bdd00c602785fc805b15742ad80b2804f16fc2aa824d06e217ac2078341091d006e69f8014803300b41508123004e006417e8dec803300fc07d802d004e16fc15086e7006200bc00d8019085e168425784b7009a074c02281a9025e065c25b84af148239e40748a7703461b0410d8088808b00b42df80d0807f00bc3d881d3015100b601f802d05fa37b4013403f975200b6018802d00a6016a016c02d0302009c01682a1007e036c15086e716221ec40e58205028a019427a403f813200b604a81d30f6200fc1508031005e02e410b802d108e27c45228a31147229245198a471d463ae434b86cc805b00bc018803f012a00b40e987b101f639e418c89191176248c401890911e224440698535008a115408b83a90c4e04ea01fc2a1012a074c0438d7b0f62020425c402d842a076c15086e701d6009c25f8031005e0ac40e8811501de0c4c01688cf108e27c45188a3914520544519402d8172087c10b822500360e740cb812f024203ec07c8a7708661a3434886cf0ce2025c5d28bc51792012c00280c10c7a020401f860d16b200b456e40c1897231bc186832106960f7c1f7835b15ba09640608e7902ca01b47518bf2812f086c04b8ea302d903e618c88e081df1b9c07582a101b503ae0ed8113057d039652a839514d5036e00c804c81a7246427f8910815300c404d40958062016e017809a8063016c0178053006a009c1cd805b03a631ec018805b005e014c04c8034806300bc02d8053032e171405481d3044a0ac409780d3041608042e28095034a2fb45f28bf5165e06ec01881bf017e049c31d814281a7016c02981d3048a3cf46238ecc8153016c0178053006a074c305405b80b6044402d81db005e182c01a405b8b8a02a402d8025025e3062065c1fb0b01016e017805a815300bc178805b80b600d204cc02706fe0d2c37383490a8e13cc2bf405b804e053c01786c50552142c02d8b1101f602a418b8319110a026444040a9962200bc06980fb05521b14285835d0133114c072810a80b700bc02d85ab05521b1428585c904d61bec3598099062e0c64442818f08da37e204cc02f004e0aa4362850b00b616ac04c87b101f609ac0858cf701f102660d981eb03fa07ba022c18f03122422015c651090602a2013c02b004e01140c0402b808a00bc0758099042a00aa04cc2a1013202c40b0827f03fd00ae01782a1005605fc17e80cb0f62082407740cb805600bc07582a1004e152c1848527008a311c15c81bb0196083c06d8e4d07d9032e06586eb07d903ae02282a10dce009c015802f025a03ac0ed860b1cd60642077c197025e03ba0c8c11502c205141d940eb8056009c075812d84121d1437587b081d7009c0158275040a1602026ce73028a362a022c027025a01340e98289048a1ec401e8045041e13c427680ea809b00bc026802b05fa00d404d412d804e13540964145815a088c2de412d805e00ac0cb82fd054201340fa84f902fe04bc09682b9041203ba096c2a10f6207fc00d81610731026e04d831704d1013601580270a8a312478782010b01009e151802b05fa00bc1488035004e29245568a1d155205145528df509561c1c36589731d6209ea013c191005e0a4401a802b05fa08440c8802703b61ec4150802f052200ac17e82a304a2013401a84b9061a0c441908217054a2f0438386cb1d4604b2152c03506322462128cc69004d06460178291006a00ac17e88cf005e0a4401a802b05fa0a8c5228507063e00bc148803500560bf452382a3148a12ac52585370f421e7c4f882a112b2094413d8707042e0642151c531004d0a4610a802684f7074c150802f061209ec11f42518f2a2f0464f86cb06520c9c36f833f1e6615e20f5c5c90de61b1415481eb04a105fe3cd8d8902fe0c3213fcd63061107d60fa8363061109a6467831f12b103a607488e083b30dec666852882c302c40e38e568097012c43b412d8632247a074c3191451026e447831912b1009e017802b004e082415087b1007e31bc04d8d8901d2026c0a4402780560bf401782a104ea076401383e5025903be2cf826a804f04bc0778161058e3184013826884eb00ac17e812f0f62006c0dd80ef18c205820ddc01b037508560ed860a838f02c470041c1842a308461f4005838200140e3427189fe0ea204ec09d013e15a210aca7314da29c2109c2131ce2085461883ab1859084e1688213185e0eb46154215876e0e9461b42118632249a0fcc21503f20842085c2750685012e50e8117151100ae2eb8c7b03b20a8415e810b01d2012c0178197025e12346c4809b189600aa135c3a706ed09a60a48d8882431e6c090830c84a70f5c29741eb8d761f7a0cfca1b0b9104b6096819e83d30f5c692412d825a0e3a0cfc19f02c20f241de83c31629067e0b0819f077e0edc595419f96320f14618417588ae) (q (ReplayFast.packedGroup 6 0x24620d2c8bb020627f20d1c31d11f9066e240862d0355065618a8019004506464e584ff1389063622784491049051e00c8146830f00640894183802a3162089c1131cd90606742803482db12c40f082210da200740f4835707e63ce46bd81910b7a05b4627816080cb0ce41498d7d0b0e39ac0328f2f04460df20bbc0351cf60a3a01dc0f50075003617f800c82cb005475f41579bfe2e520a9c2211a75054629a8270807712c4132822103c204b41ab83f304da35ec2de803b189e34e20a5c31d121103ce37986f10d3a314c079409d833602745ee8568818f320c636409f873e0e7404f80c6816702cc1984147821a2b7c179812f171a051c01282f31831051e56f822c8263106c6f5412788fe32ac6d841158936077c64f41138ac238ca088c31d100504262818105884a112c6de40fb854e35aa07ac2a7068e35aa00fc263003d038e0a58cfc81670d3c279407d8a8e36ac03e85e9030613ca014c3d70051021e20984150bdd00e61908ce68023006401c808700220b72039c221019e01cc0b64087802200d4043806310f9021e01c85010022039a039c12d00e500e60088035007221f41cd802d01ea039a039c2af039100b61108087010201fc096807307e60d5c2de82f5005a02461ea852c8073004401a8039012202ca067c22102aa021c096807301020fcc1ab81c7019d024665185ab0b921be42fc887d1aaa088409680d1012215e4190826f1ad6048c18740d190fa14cc29c8f2b01cd02ce059831d00220c5445540b38022024e1da89748073004401a803905be004401c803500c6286c2e486f30df61acc0598ca30022286c2e486f118a60c5401a8147012611fc5f180fb1be502ce34e868900222f1c01a8165131a261c4c581871129024e18e88c480770884184403990fa00462878019002100ae20d82b6802300e4015803b01a2004425280930b56317c0d983390165024e18e88ac8023089425280e30b560a6c2e48c5f1b261bcc37881bd036e0e1c36586e90cbe358421384290bba0044084864f0d060f3c04983fd0432146a071c339094a0c74459845f1c1a06cc059c285179e0dac0ca80b281a300ec0158339007203442d581050b92038c37c89a5075214d42998ec1134104162d585c5022a06cc6da86bf0df23aa42e340e38672172437986f90d121a740a880e3020a044429985eb0bde166423d8c8b192605040ab8d950d4626aa088c5c90de61b2c37c84a50752146c10b8283053204444d9410593960ea429985350bd616fc4e340e38b921be42fc889d114a0ea409885351141034619c82d30b9a1be40a88983075214cc29a825d0bd500ee01c803b0132129406085ab05360c7418d8111110100ee04c8039007603440c6403b80720344449402b807200ac02d803b19320894252802b01c616ac18e874f0ea2092462f85c91b2635bc0de81b70de61be41c3842708520a14365801102123b6479240d18b563bda01cc03901a204140158c8702260c7448288dd116e247422f85ab0b9a1bcc37c86890bf2049c098c33905b216fc23d85eb192614cc0c287190af1044e0158c870672330c08986f30d120c74093c915024e0d9a089c96b0b99041604a802b020a038c2d585c90de60c7449288e31b96242a082cdb7051a088416d812d0516020424e8549083a3592071c31d1179034601c80230076025619c811c807700ac3b589a9139e172422f8cbc807300ac01c805b1cee0c6c18e8099110a117c2e686f30d121a74068842704ae11cc09383cd049a222201cc03910f224b4499845f0b9a1bcc344893104ae054c089403985aa00ac01d802300b6173437986f90d121a742fc831f0152093c04c872b11261c9c6c185ab1136109c12b8473079a093449b84a3196e1ba40da822f053a15ec01c868307a100ee015803b1cba00ac05c81308077008c05c89a9139e117c0bb402b8032041404a8cf50df21254015815100760c744d2403b820a169477b402b8b4a33d43788105094a025437c84950de61aec6da81511172229414d85f3036e1d1c6c9803b0d96358411286fb0d661a74344890711be117c1c380e3005610a40088ed7021105461468f250a663c7a082c01902a2008c18e818081c7169422f842708ea095c60782eb015617cc071810506de18c42548010830333d4379815100461aec46e838908c6130c2c68cf90869025600c809482a300640a88cf50de61a242e281a3063a060475481b11b92036c4ce41a38d1216940d181a5009611fc66088de82a302541468cf50de2314c37986890b4a06ec18e81a3034a2f8c23f853302a217820ddccf50de2314c37986890b8a3aa40d8810b16f20e244ce41b19b92266a0d2c04b11ad068e47988d508d23722079cbe301e63712068ce5901a106461108d6b05c206261458334830f117c12b84750296361a0c0c9bf009626920b6c2211e561564184404b8712012a0b2c353016f0c6405b4161896e101a0a8c3211e3504560e281151e19053e17981f702d23c2467f4131863604c20a2c29316f9050e497831f113104c618e8890825b12f412941278a020ad2091c075030d033e06782388243034418d831d1105016e02d831b1ce9016e02d889081130224070411d8442331438f41158672087c1ba8e6707a6154401f8d64822724cc4978d5912610446226835082172f8c71a813081f7) (ReplayFast.packedGroup 6 0x14242e441b9835601ac0c6803b03ea33d20b8c50902b1029605280d6828b05c40fd40d7831a00ec054802500d6006c0d581b90fa902960d981ab031a00ec035814503f501ae0ff818d007606ac00d87d1002202a43f5806901ad006e00c81ff03e206ac0c68dbb1afa01ac0ed8015004a006c24c83db18ce0f9c0ac81e70149076e0d58d7d1b76102c73581b500e201bc1c282e503f20f640ed8bfc80d70634038806b008a13441ed83e716d9080600c877883ff063401d87bd031a16a42d5878f031a169c0ac8397035507ee711815883f300ec0c681ab05261264797819e83eb00540f5c509093205620dcc171109637540ac403b835600ec0f581f50de61a740c6806d00e20b9400881b90f7507d60c681df0fa107ae00c86f3036a1a7438a81ea83e31e0c18e874883df12ac29041eb80da01c40f7403b835607ac0c6801100761cfc00c831d0ef100ee0f886f303ea15b4034801903f200ec01141f983e21bcc0fa87170ada01a401d41f58d9601c40378d790a3e3a8c6b4858d02b214cc326869d00da01c423b87c283e307c4379869d00da01c43b08d510eb507c618d8019063e1caa0f7c7711aa21dca0f5c147035507a60c6801503cb212c2e641e19b6a19cc6b041cf80321d520e6c47d188a10ac2d9839508a21a7a0c6c1cd031a006470541cd863a06346d041c580321dc20d5c731063a06aa0dfc3150ee506f618b8766837335443d241b7862a1de20d5c0190ed9064618e8736831b043c390818d021e1efc00c87850f520404230868a831b043c3e440a580e201ac5b48b5c81470a4c2c38699066e0de46b8407980ee01e405180a5037105ae4cb8011053d00a603c802882cb0cf4179823c805711ac0154049871e012412240fd8fe603f445681011125056e07f80048287050c18d815a829f006419540138b822fc41a38e511c4205f400985ea822b1ab46b640e381c63b1a083c0250b9102562868107178100ee0b680950075041628a816481f7072c4f340e9892e164477840a9804a33d2013c027139a2ecc00e89cb0152091c4e282e50021009e5d9801d13960034054401d976600744e38ed50209007607489c5003a27340138010803b2ecc054801d0e161ddc17f8e8306422f0421f89ce81d302a407481ce803b00744e68027002203ec4e24105939a009c00881151389009e074802317663c64054401d8bf2009c2b680e9004602a43bb8105138e00740b689c4803b03a401184b70152053c795801d0a660f8c2bc826f05b504162b689cf01d2008c5d980a90eee134c29c812302da0c844e28ce7032206cc2388578804f03a401180a9020a03a401181bb0d7e053c1c48bb3174e009c4e34105843a2712074cbb3015204144e2816b139a003c0ae80e9138d05ae0548105138a2ecc0afc28502ba075c79a4105820a26b20a7c4bf0ada2ecc0c88ed5138d04160dd850d0209045600780a8820f128c29c87070e121c2c35d86b503c903ee0da80a881670a4c17f81cc812f0064180406780ba2252019c019063a001604b8005106200cc40f8821031a1764402882503e21bec033882f197237340de882880cf07c438681ab0a66347c4148deb083215fa019c81f104206342d785d9100a20944168033104e106c6608115105e057c4144033905a1764402881f196a2092002c005038a20ba002c5c50066077c002403380ce00cc41680fb016620c207dc5c503be03ea019c011020e142c2e28023000a00cc418853705e608d2019c5c5006620a42e18005067a053c6e7410783be1714083883101f606da083c81d01ea089a002c82f002200cc41480051062170c16b4005800a20ba019c023094a20bc00881e11c461bcc37886cb18a6041c418853f0065041e01184a5002a169c62f81b3020e06fc0b5828f04de3c8a0f0c82f004612940088e230de61b2c0f488310c4614cc0f041e9905e388c37986cb00461294008853f03c3146c10b8762836f20bc033c06703be207207dc82f103a03ec00881b7104611fc41241df828e0042026c2a70099076e1118e8f16d5074e0ef85de83a300644c140fd81fe03f44bb41cf843a008a0e5c9cb137e269415588a501ee26ca079c42701e5072618c88a4837f02cc41641ad8a6e384a059c1c9175207242e08713037e0a0403e80230166153441484ab0a6606b2059c2810166160a0d6c82f035a20820e4c1c5105e004404bc827036a025a0e2c5b91b8e207418c87f0837f0a4c40e828900cd03ee190832301f6206a0afc4af1daa207471c8066820f019c40e4005903a019c00a8cf50de2314c37986cb0d7600d401182a7020e00146da8827001e1e544144107894a12ac413800f105100160d98225006a0a9c00a8cf50df21b1c37986cb0582008c40e81bf06420c9418582171a0620b40af88290a7e04d44ab8e09020e00120dfc01519ea1bc462985a500461f340c1882d0a7e057c41440338066146c190877a837b005424c881d00c6089a0ddc019176226720bac31b02e906de0128df2836b075c26881b5071a38e42ca860b039e091c007801906260f941f58243042e043463781bb175204bc0db8f0102ad06ee00c81f90b9e0c020dac285036906de02b822d019a0a3c67d415782ae2afa0dac3eb048906c600c81b113b9048e6b582211e360e8c662812d0b320c3c1458411080631ac09141b1863a)))) (q (q (ReplayFast.packedGroup 6 0x1c403488fd02be23d40068ed511ed0036585806b001a3a0c47d8321012901a60348121002223d4036821d11f101b60908069002223d412388fb113601c4018806b116216ac18a8735044a14540828537002a2f0c0c185c902de0c9c37c85f9000e3aba034c89b028e01c2032c065113623d40ef807080cb0c7418c89bb03be262a030c01913ad014e160801100320a7a001c2f30005004e029801300ca00c407740138062006414f8031002600646aa805300c200c400c872f02ee039a029c5c50062014c0188019043a21f2030c06100620064007887c80c300c400c829f006200644c9806100cb011c08386f3002a212c6e4406180621714029c01902d603d443e4047806200d201fc047006203bc2e080470062004400c829f0032168c01f80470b961bcc3448053070602ac64789ab063a2392029c5c1008e00c469f8034808f16e402985bf036200fc2e0804700ca01a4036806103762a4c0848a9480db24ac52a8a071c8e1a1c219810311e101862dc85bf0362011c032806900a617042cc806113fa282403682b30d461a1c3318cfd0282322c437406d8b7216fc0d8804700ca01a403085c113fa24ac02985a30b261a3c0d286a280d3128c2558a9c80c3014c14d80650b7224ac2df81b11db61a3c1308a5717a62a32023c5b90b7e06c401f806100da011c08d8a89151e2a5c1ca859508fa07341e68069187101b603085b900a616fc0d885c1010a2a5c50e8a89153e01b45474085810a16e449580530b7e06c401f85c10b4616542a38f2d0a52311c1e6837b01860e5405a8bef187a283c0438a928187281c540829b04bd02d61ca81cd194e2fbc5468a09010f13741c4829b1b7d021602985b90b7e06c42e081bb14aa27f452b8a6300db0a6c04240618b72014c2df81b1007e170403081bb14aa27f452b829b00da298c042c4a304c101b60dd8a5514ae11f42b680e5008e106c61c80c7186901862dc8053174616e401f85bf0362014c0368061034501b62dc814b00a5018623e813080a716e401f8019004e269c03080fb00ca061c2dc85bf036200644da89d50f0e014c346806d0d45014e35f81510fbe008c0d9805280db006445386a10d62038c4e040658b2a38e42dc818680c300642dc81130b7200644d389b50b7e06c42ca8e3913aa0184084802280c316542a386d080a716542cc8155044216f41708286807f16e40974031807e06d4029803106723a240788e8c80a700fc19c8031041a014a018c03f00c2046c2cc8c8b006235dc14185bf00a6399c16580c3008e124a030c06100ca00fa030c84b002a16fc2d180190b8e1be4363824f023e050c1a68e76807f02d40ac8061067204740428599191601b4057803f010e052468b8212810b06bc173404998020122030c15900c20a3478f808506720df46f7808b0185056600c814700220caa0a7c011130a056205ac33902ca00440a785bf0bd602d420b82850116123a0b2cdcf067a05a4640816482b3072c44f80050056009a027c04f02fa0cba0a6c5810bd6078c2f44145820e067a09cc6f118a61bcc36580e719461e543974133883606ea009c11b002600d206ec01901ba261a08dc5471e4212c426483db0afd04460a3887c820f00940f240d797ee07f460e4007800e3cca067c0071bd102e600386168153001c37640a5800e3322047c019021902360bd817d16cd008625f80208117399c6f740858aa609f42c04071862a0532037c10103e501b62cc8283027216fc19c85650bde359c761406b8032270c18e88fe80d3178c294404f8812013a031c923123e14dc493403b80320444002401b86c62d7a004c35f032d001e00d8317031a01ac3798007020e16a43ae8007007603d40c6806b0de6001c08385a901521ee2003c06b0de6063400380090b561ef2003c0070013006c00c806c800f01ac38386f30cc200ec0c6801b0b56172403183231bea1c04299800709ae01a47558265062e073a003c06b0de6006c0c68c4d0cda198401d8515010a0024003808f011602342a186d50cd6187c321865b03da0b2421d811b026606641ad4069831a01ac37985ab0b92198471184d71d560802031c18d00d61bcc2d585c902e2006c01d835300c61fac00c839b0d6d018e01d801b00d2018c0d481bc805b00b4067406d862a1da2035c06b00e201b434e8d5103220512035c01b062a071201dc03b031a0054037806b1ac101be0ca801a8077006c1a9803b00321cba01dc18d002a00ec035c6cd0dea079201dc18d00360d4c01a803b00d60564038806f0172162408386f30d3a035c05285330a39051600c877281af01b403887d50f762a6c3d640b980e201bc28f40a5831a006c1a9818080d701c403780a48077063400d8353006a0d1c01d815903d21bcc365806a814b12ac28f406b831a006c1a9803500320cc4299872f00e201bc0f7403b83d21bcc00d8019036e00ec0c6801b06a600d415387d708461a7400c806d00e201ac23d8479037d01ae0c6801b06a6387c01a403b831a006c1a983470069006e0c6803b003602e400a806b01ae379c3c8406b831a02e400a80a500d600ec0d5801103c202a40a287e6817306ac0c681df00d6006c01d81ab031a02e43ea81eb19e902e603580b903550296035801b031a01a4052801103721f540ed81a902b1076e00d818d014a00443c885ab0076) (q (ReplayFast.packedGroup 6 0x6c005841b008500a6110830b055a0abc1d180810051013655e8b9907922e6a025c0bd01762e2a021c451033500e622a8481064603a200ecf03038e108200ac315016d00460068015004e007475480f70021000e1428155036608840ae80030ada010c01c8122805f0064010402b805e00ac70e402f805e16e4024c019006100be00c887d0056161c779849106723a3474482971d2e013a015c049069600ac1ee80af014200bc01f85eb0bda15f46b383e907ca09141cf81d5070100ae024834b014200ac2be814d0bde16646b3402b80920d2c0568f2f0056023406c402b8092022c0154049809202c42a983491d850126279801900ea01dc032822b10f900be017828900320a4c43e402f8a9a1602012c02f014604bc14681b5004a04340258b9107d601241b983e51e1a08240ab404b805e000c1c48015000f0c740034003800601aa022c00300c500ee001803a8087000c0d840318006044a015c00301350096001822c8043000c4cb401f80061d3200ec0031369006e0018908802f000c49140158006269a009c003124d004600188a68017000c478400791c2000e00381b50022002c00c810d109e1714001802a800f001c160802a800f005c00381070de2314c37986cb0026006443e82a7072e014a003c017000e041c379868908c600541c180ab0019005669f8014800f001c0a38e2e802f030400340158062006400581471c81001e00c800b000e0cac003800b002203ac00e40118032002c14f4007836a006400380230962026400b802708be01a46584007803e005c00980430a2a005467a86f118a61be42fc86f30d96007c00c887d06a616941278537020a00443e68eaf019205bc1fa8021126e302c0ee8007045208cc28d84ad019e035c5ff808300362d82003c515002a00644948753000d008628a801519ea1be42fc8eaf020a0324363813500aa0a3a00fc0190221005e009801900b6004c0058061008a006400b40118a2a14dc02c400b80160ac400881070de600940ef801f08c6264a00fcdc9172d005e0758ca2801700440838019001600940ef800d00260a9c65181390b8607dc026832118062eca005c0110016012c144801903be005c01082211cd2385c16d8d3b00fe007c02f809080430a042e0807c802f0084025400b802210e400c81df0022072c08386f90bf21bcc35d8025009608841538e691c2e0c4407a812d02a6313c00b81610016128426281b3047e09bc6c080d11945012e0ef8019097e00c408386f30d1238dc025800c80d700644ea831d1221019619c830e80b300545e1404780320e844c4404188c2040409340358b6e0462015c035003200c42e2802b1d4e075c0ba402b802600d40d98043003200c42e2802b0a2201ac07d402b808e0d4c01a81b3008600c4015806d03ae010478e85cd0de6197403786fb0d661be433f80130376106c24f81370796016418d806512c501be6fb8e608083004c03785a50b560102037c353002601bc40c807106362022038c5cd0de2197c14d831b0bba0194408406d802606cc035ca1f03ae09cc037831b102900ae0188019006a075c04c80310032173403584b1005601a601380f3001900ae0188019008600d402381d70b8a03ec2e686fb0d6600141a98013115200ac034406b80621714021801901f61734379868900260014011806b0a6e14d44ef84af09920e0c1b288a880d7171407d85cd0df217e42bb841b004d011e01a803103ae171402180970032212c60c85110d6d01160eb8035806200640218035008a004c06f83831e7e05b404c80f9028500d601880451816011c0218035028a1be42fc81c1003201ac099857680d717146a680fa806b00c40218019008e302c50d804508c6171c37986cb006a171403580fb049e0c740ae891d122e249410b8e0480d7011c6058a1b008a118c2e386f90bf200d41a9806b044a057410b806d00460c74490874300ca2412036c46304ee01b429b8279033901b62bb841b04cd01ae1a9806a80a7016c73b8795023d010e01880131096014c00a85cd0df61acc01a83530032091c6dd8293083201a424f818500b60dac021836c80d3004c0444053806212c471c80310c16014c0188d3f0962212c00c81d900da01a42998013143634fc1c185cb001a1bcc378868918a601c2034c4b10c16161403d806880e3004c05581bb17c63992036c3e51a7d01ae02d8e770112106c0d64053989215140658f0e8063004400ec01d006228ac00e803113de28d423488410b8a025c0b3403180323b94029801d803a01ac0088e07006201b437986890636204c4ae866f12c901b6658868080d700c4008801d005e381c64884c1001a32c437d86b30de2314c2d2847f1b0e036c2f0818501a6053a00ec011005e25f42d5806b13a600c44eb801d04760032035c293005e00c400889d71d4e01b424c89d119721bc4629806b004d01b601780310022275c00a8cf50de2314c01382931d4e00c44eb806b82160032034c20701a9001e67a86f118a61be42fc85a50f9a04147578eb306520c9c00340658b4a33d43788c530a761bec3598469083639f46608ac7093e14f424280c50149003600c800d063a048403281b513750196006831d00ca27040348b0b137e266c0138295196901a6006831d00ca270418e8775063202cc4c54065897e0192006c1211136) (ReplayFast.packedGroup 5 0xc00380190036008c0138029006e04340108537170a106c0bc8000805b007c001802d000e0064013801d021a000420d81c9005d00d62b8856f009d00b60038019004e043401b8b7b0053063c0c5803c8037006c00f8029008e00b2014c01b000600d416d8079003e00a4029805919d500d616d822107c614b200dc0190099001e003801f0089001e001829b062a00fc00d80070086045c2db8425089e181c31286610d2a04ec09e8ca5006a110c2228163017e09541ff80b90cd20cb200dc01b0d0e0c5401f8daf0085006e2d88315007e0a6c32f869300b6010c00d8117194a00d4212860708860ca419381a7088a189424484df027604f405f80a880b70c54232803e802b040400a4051862a00c2027c18f014e35b2023c205008d011618e8315008900e611b80fd0646014402d815b007d004e02780388017004c005401d8026007202dc01300cd0166009807280ab004c04e402d802600b2029c013038d0146009805c809f004c781404d802621f2025c013184d000e58580028093347c00140478bae000a022c0131155010e0098046807f004c06e403d8026225201bc013032d00c600987f4805f004c4ca402580262662003c0130f450006026800704062e241048b87034200945c5824b173600f4000804b046232145ce802f1e26064c2698d9b172500be01b82310c82190c31d8657038614346714025800e082c026401580262e5a004c013000600c400c8009004a1174767801512ea011c240819b084a126c29986ad0d5e1a2434b84310882110c1c882c30d7a136c4c88c430712263a00ac00300323b3c0188009004a117419189790902066c212849b0a661ab435786890d2e10c42208391072a0e244bf8c4312f9002600a8009011e00645c78baf000a004c095819717a9005600985d902fe0abc09240098026006400b808f0062001c0028009007e005444a818b01fe2dfa00ac013003200c400b800508c2023c1678d6d16fe00bc00a887d0d56008c70e8c531d6e014201fc00305ee001a01dc13f093d00e60098d4680630064013402f8026024a012c01301ba0c8c4bb4017802e225a003cc13000e30341d88c14800f001c012809f160d00960038c13077e3c0460440218026328a00fcba90005005e009831901b9004e087800280230f1c08a400b936626544f480391305001e2ea8003800600640084003805e012418e80070026005c0058221003e0a1400182411e56155c0c48028802f00640178017004a00c200bc01901f60c7400b401b884a16bc2f94007800e00ec01f8019004200c418e8e89001a0a1400d847b1b6637bc23080ec801700bc01280450026))) (q (ReplayFast.packedGroup 3 0x10dc16686890021001e00b8003000a009c12d80010056007c11b80fd01fe00e418b85b110f2387426a84190a66074c6b64003809a000401f8005004e1184001802b09aa0094299819b0085000e20c8e1d0003000400c800500a200cc000c019000600540004003800e0004001801f0071001e00382c10006009c094800f0092004c02a81730016106c0048c25184600d4012400f804e001c16080010006003c00d818f17ae00745f0841b00ad006e0948027007e009400d8042801f000402b85070a1a0334427800f0099006e678812b05f5001e000801f01f9000600c80070006007c016802100020744191802e8003) (q (ReplayFast.packedGroup 1 0xc18a803f00060004015831d009a012c70e80e10832003402080308007000c0028027031e096c00b8037021a001c5c1800907820ee401d4009831e) (ReplayFast.packedGroup 0 0x32))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19955 : (runProg 6 (evenMask 217) (s19955,get4 s19955 0) p19955).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4109 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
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
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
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
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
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
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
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
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h36 h64 h76 h84 h93 h100 h102 h107 h110 h116 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u38 := (R u102 Z1924 102)
  have u46 := (R u110 Z2348 110)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u109 := (R u126 (R u110 (R u102 Z2382 102) 110) 126)
  have u112 := (R u126 (R u110 (R u102 Z2388 102) 110) 126)
  have u106 := (R u126 (R u110 (R u102 Z2391 102) 110) 126)
  have u78 := (R u126 (R u110 (R u102 Z2394 102) 110) 126)
  have u108 := (R (R (R (R (R Z2290 u76 76) u100 100) u106 106) u107 107) u112 112)
  have good : Claims4 f s19955 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4748 u76 76) u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z1001 84),(R Z5476 u107 107),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u7 Z1996 7),(R Z7714 u108 108),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3352⟩,⟨⟨(R u102 Z292 102),(R (R Z4928 u78 78) u107 107),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u84 Z1215 84),(R Z5805 u107 107),(R u84 Z1215 84),(R u84 Z1215 84)⟩,Z2407,Z3663⟩,⟨⟨Z456,(R (R Z5036 u78 78) u112 112),Z456,Z456⟩,⟨(R Z1443 u76 76),Z6838,(R Z1443 u76 76),(R Z1443 u76 76)⟩,Z2668,Z3875⟩,⟨⟨(R u71 Z749 71),Z5323,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1706,(R Z7078 u108 108),Z1706,Z1706⟩,(R (R (R Z2926 u116 116) u118 118) u128 128),Z4300⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4790 u76 76) u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1058 93),(R (R Z5608 u106 106) u107 107),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R (R Z2081 u100 100) u112 112),(R Z7780 u116 116),(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,Z3427⟩,⟨⟨(R u71 Z324 71),(R Z4947 u78 78),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 (R u93 Z1268 93) 121),Z5861,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,Z2507,Z3738⟩,⟨⟨(R Z540 u76 76),(R Z5053 u78 78),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1553,Z6866,Z1553,Z1553⟩,(R Z2745 u61 61),(R Z4043 u76 76)⟩,⟨⟨(R u1 Z814 1),(R Z5377 u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1817 u107 107),(R Z7192 u28 28),(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),Z4463⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4832 u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5641,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2210,(R (R Z7844 u108 108) u116 116),Z2210,Z2210⟩,Z3500⟩,⟨⟨(R u7 Z340 7),(R (R Z4982 u78 78) u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1341,Z6748,Z1341,Z1341⟩,Z2576,Z3782⟩,⟨⟨Z599,Z5209,Z599,Z599⟩,⟨Z1589,Z6892,Z1589,Z1589⟩,Z2838,(R Z4103 u78 78)⟩,⟨⟨(R Z886 u20 20),(R Z5395 u109 109),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R u36 Z1834 36),Z7370,(R u36 Z1834 36),(R u36 Z1834 36)⟩,(R u121 Z3057 121),(R Z4644 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4875 u76 76) u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1165 71),(R Z5776 u106 106),(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2255,Z3574⟩,⟨⟨(R u1 Z389 1),(R (R Z5019 u78 78) u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1387,Z6794,Z1387,Z1387⟩,Z2632,Z3828⟩,⟨⟨(R u7 Z713 7),(R Z5275 u106 106),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1640,(R Z6980 u116 116),Z1640,Z1640⟩,Z2872,(R Z4223 u109 109)⟩,⟨⟨Z909,Z5412,Z909,Z909⟩,⟨(R u102 Z1957 102),(R Z7481 u116 116),(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R (R Z3234 u61 61) u64 64),Z4704⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4769 u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z1010 84),(R Z5486 u109 109),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u71 Z2012 71),(R Z7743 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3372⟩,⟨⟨(R u7 Z306 7),(R Z4932 u78 78),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u84 Z1221 84),(R Z5814 u107 107),(R u84 Z1221 84),(R u84 Z1221 84)⟩,Z2418,Z3708⟩,⟨⟨(R (R Z487 u76 76) u78 78),(R (R Z5040 u78 78) u112 112),(R (R Z487 u76 76) u78 78),(R (R Z487 u76 76) u78 78)⟩,⟨(R u93 Z1490 93),(R (R Z6844 u28 28) u108 108),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u36 Z2674 36),Z3883⟩,⟨⟨Z770,(R Z5343 u107 107),Z770,Z770⟩,⟨(R u36 Z1726 36),Z7102,(R u36 Z1726 36),(R u36 Z1726 36)⟩,(R u57 Z2939 57),(R Z4329 u106 106)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4794 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u30 Z1078 30),(R Z5615 u106 106),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u57 Z2093 57),Z7798,(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3437⟩,⟨⟨(R u71 Z328 71),(R Z4951 u78 78),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1276 121),Z5869,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u57 Z2516 57),Z3757⟩,⟨⟨(R Z545 u107 107),Z5193,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1572,(R Z6874 u108 108),Z1572,Z1572⟩,(R (R Z2766 u118 118) u125 125),(R Z4058 u78 78)⟩,⟨⟨(R u1 Z827 1),(R Z5381 u106 106),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u36 Z1822 36),Z7224,(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R u57 Z3021 57),(R Z4583 u106 106)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4837 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1132 7),Z5650,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2243,Z3506⟩,⟨⟨(R u7 Z344 7),(R Z4986 u78 78),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1362 u28 28),Z6757,(R Z1362 u28 28),(R Z1362 u28 28)⟩,(R (R (R Z2607 u116 116) u118 118) u122 122),Z3800⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z5237 u106 106),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R u93 Z1594 93),Z6896,(R u93 Z1594 93),(R u93 Z1594 93)⟩,Z2854,(R Z4111 u78 78)⟩,⟨⟨(R u84 Z891 84),(R Z5399 u112 112),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u36 Z1838 36),(R Z7419 u108 108),(R u36 Z1838 36),(R u36 Z1838 36)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z4667 u112 112)⟩⟩,⟨⟨⟨Z194,(R (R Z4883 u76 76) u112 112),Z194,Z194⟩,⟨(R u71 Z1172 71),(R Z5780 u106 106),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u36 Z2259 36),Z3611⟩,⟨⟨(R u65 Z418 65),(R (R Z5023 u78 78) u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1391,Z6806,Z1391,Z1391⟩,Z2639,Z3835⟩,⟨⟨(R u7 Z720 7),(R Z5282 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1655 u94 94) u128 128),Z7016,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,Z2876,Z4255⟩,⟨⟨Z935,Z5416,Z935,Z935⟩,⟨(R u110 (R u102 Z1965 102) 110),Z7516,(R u110 (R u102 Z1965 102) 110),(R u110 (R u102 Z1965 102) 110)⟩,(R (R Z3258 u125 125) u128 128),Z4724⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4777 u76 76) u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5494,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u71 Z2019 71),(R (R Z7752 u28 28) u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3384⟩,⟨⟨(R u7 Z315 7),(R Z4936 u78 78),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u84 Z1225 84),(R Z5840 u112 112),(R u84 Z1225 84),(R u84 Z1225 84)⟩,(R (R (R Z2450 u107 107) u109 109) u112 112),Z3715⟩,⟨⟨Z493,(R Z5045 u78 78),Z493,Z493⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z6853,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,(R u36 Z2683 36),(R Z3984 u76 76)⟩,⟨⟨Z783,Z5347,Z783,Z783⟩,⟨Z1765,(R Z7148 u108 108),Z1765,Z1765⟩,(R u57 Z2947 57),Z4347⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4798 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1088,(R Z5623 u107 107),Z1088,Z1088⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z7810 u116 116),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3445⟩,⟨⟨(R u71 Z332 71),(R (R Z4958 u78 78) u109 109),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1288,Z6719,Z1288,Z1288⟩,(R u121 Z2538 121),Z3761⟩,⟨⟨Z551,(R Z5200 u109 109),Z551,Z551⟩,⟨(R Z1579 u29 29),Z6884,(R Z1579 u29 29),(R Z1579 u29 29)⟩,(R Z2771 u125 125),(R Z4071 u78 78)⟩,⟨⟨(R u65 Z856 65),(R Z5386 u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u36 Z1826 36),Z7265,(R u36 Z1826 36),(R u36 Z1826 36)⟩,(R u57 Z3031 57),(R Z4603 u107 107)⟩⟩,⟨⟨⟨Z88,(R (R Z4863 u76 76) u106 106),Z88,Z88⟩,⟨(R u7 Z1141 7),(R (R Z5757 u106 106) u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u36 Z2247 36),Z3528⟩,⟨⟨(R u71 Z365 71),(R Z4990 u78 78),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1366 u28 28),(R Z6762 u116 116),(R Z1366 u28 28),(R Z1366 u28 28)⟩,(R (R (R Z2612 u116 116) u118 118) u122 122),Z3808⟩,⟨⟨Z657,Z5241,Z657,Z657⟩,⟨Z1604,Z6900,Z1604,Z1604⟩,Z2859,(R Z4119 u78 78)⟩,⟨⟨Z899,Z5403,Z899,Z899⟩,⟨(R Z1894 u38 38),(R (R Z7449 u28 28) u108 108),(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R (R (R Z3119 u116 116) u122 122) u128 128),Z4683⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4891 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1197,(R Z5785 u106 106),Z1197,Z1197⟩,Z2310,Z3619⟩,⟨⟨(R u65 Z427 65),(R (R Z5027 u78 78) u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1422 84),(R Z6814 u108 108),(R u84 Z1422 84),(R u84 Z1422 84)⟩,Z2657,Z3858⟩,⟨⟨(R u71 Z733 71),Z5304,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1672 1),(R Z7043 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2885,(R Z4275 u106 106)⟩,⟨⟨Z943,Z5441,Z943,Z943⟩,⟨(R u7 Z1981 7),(R Z7616 u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3319,(R (R Z4735 u76 76) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4783 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1044 u29 29),Z5500,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z2030,(R (R (R Z7764 u28 28) u108 108) u116 116),Z2030,Z2030⟩,Z3390⟩,⟨⟨(R u71 Z319 71),(R (R Z4943 u78 78) u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1235,Z5854,Z1235,Z1235⟩,Z2463,Z3722⟩,⟨⟨Z514,(R Z5049 u78 78),Z514,Z514⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z6861 u116 116),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,(R (R Z2740 u54 54) u61 61),(R (R Z4022 u76 76) u112 112)⟩,⟨⟨(R (R Z808 u78 78) u112 112),Z5351,(R (R Z808 u78 78) u112 112),(R (R Z808 u78 78) u112 112)⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z7163 u108 108),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,(R u121 Z2957 121),(R Z4434 u107 107)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4808 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1105,(R Z5636 u112 112),Z1105,Z1105⟩,⟨Z2194,(R Z7827 u108 108),Z2194,Z2194⟩,Z3472⟩,⟨⟨(R u7 Z336 7),(R Z4963 u78 78),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1328,(R Z6738 u28 28),Z1328,Z1328⟩,(R u121 Z2547 121),Z3775⟩,⟨⟨Z564,Z5204,Z564,Z564⟩,⟨(R u93 Z1583 93),Z6888,(R u93 Z1583 93),(R u93 Z1583 93)⟩,Z2830,(R (R Z4093 u78 78) u112 112)⟩,⟨⟨Z882,(R (R Z5390 u109 109) u112 112),Z882,Z882⟩,⟨(R u36 Z1830 36),(R Z7287 u108 108),(R u36 Z1830 36),(R u36 Z1830 36)⟩,(R u121 Z3045 121),(R Z4619 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4867 u76 76) u106 106),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1149 7),(R (R Z5770 u106 106) u112 112),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u36 Z2251 36),Z3550⟩,⟨⟨(R u71 Z369 71),(R (R Z5015 u78 78) u106 106),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1377,Z6772,Z1377,Z1377⟩,Z2623,Z3824⟩,⟨⟨(R Z674 u46 46),Z5245,(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R u30 Z1620 30),(R Z6942 u108 108),(R u30 Z1620 30),(R u30 Z1620 30)⟩,Z2864,Z4204⟩,⟨⟨(R u84 Z904 84),Z5408,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1923 u109 109),Z7461,(R Z1923 u109 109),(R Z1923 u109 109)⟩,Z3211,Z4696⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4921 u78 78),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1207 u20 20),(R (R Z5796 u107 107) u112 112),(R Z1207 u20 20),(R Z1207 u20 20)⟩,(R Z2321 u61 61),Z3647⟩,⟨⟨Z436,(R (R Z5032 u78 78) u109 109),Z436,Z436⟩,⟨(R u84 Z1431 84),(R Z6819 u28 28),(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R Z2662 u116 116),Z3862⟩,⟨⟨(R u71 Z742 71),(R Z5318 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1695 65),(R Z7072 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R Z2900 u54 54) u64 64),Z4291⟩,⟨⟨Z969,(R Z5469 u106 106),Z969,Z969⟩,⟨(R u7 Z1990 7),(R (R Z7648 u28 28) u108 108),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3335,(R (R (R Z4742 u76 76) u78 78) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4749 u76 76) u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z1004 84),(R Z5477 u107 107),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u7 Z1997 7),(R Z7716 u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3353⟩,⟨⟨(R Z294 u78 78),(R (R Z4929 u78 78) u109 109),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1217,(R Z5806 u107 107),Z1217,Z1217⟩,Z2409,Z3665⟩,⟨⟨Z459,(R (R Z5037 u78 78) u112 112),Z459,Z459⟩,⟨(R u93 Z1484 93),(R Z6841 u28 28),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u36 Z2669 36),Z3880⟩,⟨⟨(R u71 Z751 71),Z5324,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1712,(R Z7080 u116 116),Z1712,Z1712⟩,(R (R Z2928 u118 118) u128 128),Z4303⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4791 u76 76) u109 109),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1072,(R (R Z5610 u106 106) u112 112),Z1072,Z1072⟩,⟨Z2083,(R Z7789 u116 116),Z2083,Z2083⟩,Z3428⟩,⟨⟨(R u71 Z325 71),(R Z4948 u78 78),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1270 121),Z5864,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u57 Z2509 57),Z3739⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z5054 u78 78),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1560,(R Z6867 u116 116),Z1560,Z1560⟩,Z2757,(R Z4055 u78 78)⟩,⟨⟨(R u1 Z817 1),(R Z5378 u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u36 Z1819 36),Z7195,(R u36 Z1819 36),(R u36 Z1819 36)⟩,Z3018,Z4465⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4833 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5642,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2212,(R (R Z7849 u108 108) u116 116),Z2212,Z2212⟩,Z3501⟩,⟨⟨(R u7 Z341 7),(R (R Z4983 u78 78) u109 109),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1353,Z6751,Z1353,Z1353⟩,(R (R Z2581 u54 54) u58 58),Z3784⟩,⟨⟨(R Z620 u29 29),(R Z5212 u106 106),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u93 Z1590 93),Z6893,(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2848,(R Z4105 u78 78)⟩,⟨⟨(R Z887 u20 20),(R Z5396 u109 109),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u36 Z1835 36),Z7404,(R u36 Z1835 36),(R u36 Z1835 36)⟩,(R u121 Z3059 121),(R Z4647 u109 109)⟩⟩,⟨⟨⟨Z141,(R (R (R Z4876 u76 76) u109 109) u112 112),Z141,Z141⟩,⟨(R u71 Z1167 71),(R Z5777 u106 106),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u36 Z2256 36),Z3575⟩,⟨⟨(R u1 Z392 1),(R (R Z5020 u78 78) u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1388,Z6799,Z1388,Z1388⟩,Z2634,Z3829⟩,⟨⟨(R u7 Z714 7),(R Z5276 u106 106),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1649,(R (R Z6997 u28 28) u108 108),Z1649,Z1649⟩,Z2873,Z4235⟩,⟨⟨Z915,Z5413,Z915,Z915⟩,⟨(R u110 (R u102 Z1959 102) 110),(R Z7483 u108 108),(R u110 (R u102 Z1959 102) 110),(R u110 (R u102 Z1959 102) 110)⟩,Z3254,Z4707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4771 u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z1013 84),(R Z5488 u112 112),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u71 Z2013 71),(R (R Z7746 u28 28) u116 116),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3373⟩,⟨⟨(R u7 Z308 7),(R Z4933 u78 78),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1222,(R Z5825 u109 109),Z1222,Z1222⟩,Z2427,Z3710⟩,⟨⟨(R (R (R Z488 u76 76) u78 78) u106 106),(R (R Z5041 u78 78) u112 112),(R (R (R Z488 u76 76) u78 78) u106 106),(R (R (R Z488 u76 76) u78 78) u106 106)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z6845 u28 28),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,Z2677,Z3884⟩,⟨⟨Z771,(R Z5344 u109 109),Z771,Z771⟩,⟨(R u102 Z1744 102),Z7123,(R u102 Z1744 102),(R u102 Z1744 102)⟩,(R u57 Z2941 57),(R Z4331 u106 106)⟩⟩,⟨⟨⟨Z35,(R Z4795 u76 76),Z35,Z35⟩,⟨Z1079,(R Z5619 u107 107),Z1079,Z1079⟩,⟨(R u57 Z2095 57),(R Z7799 u108 108),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3439⟩,⟨⟨(R u71 Z329 71),(R Z4953 u78 78),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1277 121),Z5871,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u57 Z2518 57),Z3758⟩,⟨⟨Z547,Z5195,Z547,Z547⟩,⟨(R Z1574 u29 29),(R Z6876 u116 116),(R Z1574 u29 29),(R Z1574 u29 29)⟩,(R (R Z2767 u118 118) u125 125),(R Z4059 u78 78)⟩,⟨⟨(R u65 Z840 65),(R (R Z5382 u107 107) u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u36 Z1823 36),(R Z7244 u108 108),(R u36 Z1823 36),(R u36 Z1823 36)⟩,(R u57 Z3022 57),(R (R Z4594 u107 107) u112 112)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4859 u76 76) u106 106) u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1135 7),Z5652,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u36 Z2244 36),Z3517⟩,⟨⟨(R u71 Z361 71),(R Z4987 u78 78),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1363 u28 28),Z6758,(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R (R (R Z2608 u116 116) u118 118) u122 122),Z3803⟩,⟨⟨Z653,(R Z5238 u107 107),Z653,Z653⟩,⟨(R u93 Z1595 93),(R Z6897 u108 108),(R u93 Z1595 93),(R u93 Z1595 93)⟩,Z2855,(R Z4112 u78 78)⟩,⟨⟨(R u84 Z892 84),(R Z5400 u112 112),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u36 Z1843 36),Z7427,(R u36 Z1843 36),(R u36 Z1843 36)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z4668 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4884 u76 76) u112 112),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1174 71),(R Z5781 u106 106),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u36 Z2260 36),Z3613⟩,⟨⟨(R u65 Z421 65),(R (R Z5024 u78 78) u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1392,(R Z6808 u28 28),Z1392,Z1392⟩,Z2651,Z3837⟩,⟨⟨(R u7 Z722 7),(R Z5283 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z7020 u116 116),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,Z2877,Z4262⟩,⟨⟨(R Z938 u20 20),(R Z5433 u106 106),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u110 (R u102 Z1968 102) 110),(R (R Z7529 u28 28) u116 116),(R u110 (R u102 Z1968 102) 110),(R u110 (R u102 Z1968 102) 110)⟩,(R (R Z3259 u125 125) u128 128),Z4727⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4778 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5495,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u71 Z2021 71),(R (R Z7759 u28 28) u108 108),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3385⟩,⟨⟨(R u7 Z316 7),(R Z4937 u78 78),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u84 Z1226 84),(R Z5841 u112 112),(R u84 Z1226 84),(R u84 Z1226 84)⟩,(R (R Z2451 u109 109) u112 112),Z3716⟩,⟨⟨Z497,(R Z5046 u78 78),Z497,Z497⟩,⟨(R (R u93 Z1499 93) u125 125),Z6856,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R Z2688 u20 20),(R Z3988 u76 76)⟩,⟨⟨(R (R Z805 u76 76) u78 78),Z5348,(R (R Z805 u76 76) u78 78),(R (R Z805 u76 76) u78 78)⟩,⟨(R u36 Z1770 36),Z7153,(R u36 Z1770 36),(R u36 Z1770 36)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4348⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4800 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u30 Z1090 30),(R Z5630 u109 109),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R Z7813 u108 108) u116 116),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3446⟩,⟨⟨(R u71 Z333 71),(R (R Z4959 u78 78) u112 112),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u30 Z1294 30),Z6725,(R u30 Z1294 30),(R u30 Z1294 30)⟩,(R u121 Z2541 121),Z3762⟩,⟨⟨Z553,(R Z5201 u112 112),Z553,Z553⟩,⟨(R u93 Z1580 93),Z6885,(R u93 Z1580 93),(R u93 Z1580 93)⟩,Z2825,(R Z4072 u78 78)⟩,⟨⟨Z864,(R Z5387 u107 107),Z864,Z864⟩,⟨(R u36 Z1827 36),(R Z7274 u108 108),(R u36 Z1827 36),(R u36 Z1827 36)⟩,(R u57 Z3032 57),(R Z4604 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4864 u76 76) u106 106),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1145 7),(R (R Z5758 u106 106) u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2248,Z3545⟩,⟨⟨(R u71 Z366 71),(R (R (R Z5012 u78 78) u106 106) u107 107),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1372,Z6763,Z1372,Z1372⟩,Z2613,Z3809⟩,⟨⟨(R u30 Z658 30),Z5242,(R u30 Z658 30),(R u30 Z658 30)⟩,⟨Z1606,Z6925,Z1606,Z1606⟩,Z2860,Z4189⟩,⟨⟨(R u84 Z901 84),Z5405,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1897,Z7454,Z1897,Z1897⟩,(R (R (R Z3120 u108 108) u122 122) u128 128),Z4688⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4893 u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1198,(R Z5787 u106 106),Z1198,Z1198⟩,(R (R Z2316 u46 46) u61 61),Z3620⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5029 u78 78) u109 109) u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1425 84),Z6815,(R u84 Z1425 84),(R u84 Z1425 84)⟩,Z2658,Z3859⟩,⟨⟨(R u71 Z736 71),Z5310,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1689 65),(R Z7049 u108 108),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2888,(R Z4283 u109 109)⟩,⟨⟨(R u84 Z948 84),(R (R Z5464 u106 106) u107 107),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u7 Z1984 7),(R Z7627 u108 108),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3321,(R (R Z4736 u76 76) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4784 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1046,Z5502,Z1046,Z1046⟩,⟨(R u36 Z2047 36),(R Z7767 u28 28),(R u36 Z2047 36),(R u36 Z2047 36)⟩,Z3415⟩,⟨⟨(R u71 Z320 71),(R (R Z4944 u78 78) u109 109),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u57 Z1239 57),Z5855,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R (R Z2475 u46 46) u64 64),Z3733⟩,⟨⟨Z515,(R Z5050 u78 78),Z515,Z515⟩,⟨(R u62 (R u30 Z1518 30) 62),Z6863,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,(R (R Z2741 u54 54) u61 61),(R Z4028 u76 76)⟩,⟨⟨(R (R Z809 u76 76) u112 112),(R (R Z5374 u106 106) u109 109),(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨(R Z1814 u100 100),(R Z7165 u116 116),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u121 Z2961 121),Z4451⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4809 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1114,(R Z5637 u112 112),Z1114,Z1114⟩,⟨Z2196,(R (R Z7828 u108 108) u116 116),Z2196,Z2196⟩,Z3489⟩,⟨⟨(R u7 Z337 7),(R Z4964 u78 78),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1336 u94 94) u122 122),Z6741,(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,(R u121 Z2548 121),Z3776⟩,⟨⟨(R Z569 u28 28),Z5205,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1585,Z6889,Z1585,Z1585⟩,Z2833,(R (R Z4095 u78 78) u112 112)⟩,⟨⟨Z883,(R Z5391 u109 109),Z883,Z883⟩,⟨(R u36 Z1831 36),(R (R Z7288 u108 108) u116 116),(R u36 Z1831 36),(R u36 Z1831 36)⟩,(R u121 Z3046 121),(R Z4627 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4868 u76 76) u107 107) u109 109),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1158 71),(R (R Z5771 u106 106) u112 112),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2252,Z3551⟩,⟨⟨(R u71 Z370 71),(R (R Z5016 u78 78) u106 106),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1378,(R Z6783 u28 28),Z1378,Z1378⟩,Z2625,Z3825⟩,⟨⟨Z705,(R (R Z5268 u106 106) u107 107),Z705,Z705⟩,⟨(R (R Z1631 u28 28) u64 64),Z6953,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,Z2865,(R Z4215 u106 106)⟩,⟨⟨(R u84 Z905 84),Z5409,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u102 Z1951 102),(R Z7464 u108 108),(R u102 Z1951 102),(R u102 Z1951 102)⟩,Z3231,Z4699⟩⟩,⟨⟨⟨(R Z269 u38 38),(R Z4922 u78 78),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u84 Z1209 84),(R (R Z5800 u107 107) u112 112),(R u84 Z1209 84),(R u84 Z1209 84)⟩,Z2401,Z3649⟩,⟨⟨Z440,(R (R Z5033 u78 78) u109 109),Z440,Z440⟩,⟨Z1433,Z6822,Z1433,Z1433⟩,(R Z2663 u116 116),Z3863⟩,⟨⟨(R u71 Z745 71),(R Z5320 u112 112),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1698 65),Z7073,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R Z2904 u54 54) u64 64),Z4295⟩,⟨⟨(R u84 Z997 84),(R Z5470 u106 106),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u7 Z1992 7),(R (R Z7650 u28 28) u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3337,(R (R Z4745 u76 76) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4750 u76 76) u78 78),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z1007 84),(R Z5478 u107 107),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u71 Z2007 71),(R (R Z7739 u28 28) u116 116),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3355⟩,⟨⟨(R u7 Z302 7),(R (R Z4930 u78 78) u112 112),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u84 Z1219 84),(R Z5807 u107 107),(R u84 Z1219 84),(R u84 Z1219 84)⟩,Z2411,Z3670⟩,⟨⟨Z460,(R (R Z5038 u78 78) u112 112),Z460,Z460⟩,⟨(R u93 Z1485 93),(R Z6842 u28 28),(R u93 Z1485 93),(R u93 Z1485 93)⟩,Z2671,Z3881⟩,⟨⟨Z758,Z5326,Z758,Z758⟩,⟨(R u36 Z1715 36),Z7081,(R u36 Z1715 36),(R u36 Z1715 36)⟩,(R (R Z2929 u116 116) u128 128),Z4307⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4792 u76 76) u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1076,(R Z5611 u106 106),Z1076,Z1076⟩,⟨(R u57 Z2086 57),Z7790,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3433⟩,⟨⟨(R u71 Z326 71),(R Z4949 u78 78),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1271 121),Z5866,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u57 Z2512 57),Z3752⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z5055 u78 78),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1562,Z6868,Z1562,Z1562⟩,Z2758,(R Z4056 u78 78)⟩,⟨⟨(R u1 Z823 1),(R Z5379 u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u36 Z1820 36),(R Z7198 u108 108),(R u36 Z1820 36),(R u36 Z1820 36)⟩,(R u57 Z3019 57),(R Z4567 u106 106)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4834 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1128 u94 94) u118 118),Z5645,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,Z2213,Z3503⟩,⟨⟨(R u7 Z342 7),(R (R Z4984 u78 78) u112 112),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1355,Z6752,Z1355,Z1355⟩,(R (R Z2582 u54 54) u58 58),Z3787⟩,⟨⟨(R Z625 u29 29),Z5216,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u93 Z1591 93),Z6894,(R u93 Z1591 93),(R u93 Z1591 93)⟩,Z2852,(R Z4107 u78 78)⟩,⟨⟨(R Z888 u20 20),(R Z5397 u112 112),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u36 Z1836 36),(R Z7407 u108 108),(R u36 Z1836 36),(R u36 Z1836 36)⟩,Z3071,(R Z4654 u112 112)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4878 u76 76) u109 109),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u71 Z1169 71),(R Z5778 u106 106),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u36 Z2257 36),Z3606⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5021 u78 78) u107 107) u109 109),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1389,Z6803,Z1389,Z1389⟩,Z2635,Z3830⟩,⟨⟨(R u7 Z716 7),(R Z5279 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1653 u94 94),(R (R Z6999 u28 28) u116 116),(R Z1653 u94 94),(R Z1653 u94 94)⟩,Z2874,Z4248⟩,⟨⟨Z917,Z5414,Z917,Z917⟩,⟨(R u110 (R u102 Z1961 102) 110),(R (R Z7484 u108 108) u116 116),(R u110 (R u102 Z1961 102) 110),(R u110 (R u102 Z1961 102) 110)⟩,Z3255,Z4716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4774 u76 76) u106 106),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5491 u112 112),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u71 Z2016 71),(R Z7749 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3375⟩,⟨⟨(R u7 Z309 7),(R Z4934 u78 78),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1223,(R Z5826 u109 109),Z1223,Z1223⟩,(R (R (R Z2448 u107 107) u109 109) u112 112),Z3712⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u106 106),(R Z5042 u78 78),(R (R (R Z489 u76 76) u78 78) u106 106),(R (R (R Z489 u76 76) u78 78) u106 106)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R Z6846 u28 28) u116 116),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,(R u36 Z2678 36),Z3885⟩,⟨⟨Z774,(R Z5345 u112 112),Z774,Z774⟩,⟨(R u102 Z1757 102),(R (R Z7133 u28 28) u108 108),(R u102 Z1757 102),(R u102 Z1757 102)⟩,(R u57 Z2945 57),(R Z4334 u107 107)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4796 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1082,(R Z5620 u107 107),Z1082,Z1082⟩,⟨(R u57 Z2099 57),(R Z7801 u116 116),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3441⟩,⟨⟨(R u71 Z330 71),(R (R Z4956 u78 78) u106 106),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5872,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,(R u57 Z2525 57),Z3759⟩,⟨⟨Z548,(R Z5198 u106 106),Z548,Z548⟩,⟨(R Z1577 u29 29),(R Z6878 u108 108),(R Z1577 u29 29),(R Z1577 u29 29)⟩,(R (R Z2769 u118 118) u125 125),(R Z4060 u78 78)⟩,⟨⟨(R u65 Z843 65),(R (R Z5383 u107 107) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u36 Z1824 36),(R (R Z7253 u28 28) u108 108),(R u36 Z1824 36),(R u36 Z1824 36)⟩,(R u57 Z3029 57),(R Z4599 u107 107)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4861 u76 76) u106 106) u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1137 7),(R (R (R Z5754 u106 106) u107 107) u112 112),(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2245,Z3519⟩,⟨⟨(R u71 Z362 71),(R Z4988 u78 78),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1364 u28 28),(R Z6760 u108 108),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R (R Z2610 u116 116) u122 122),Z3805⟩,⟨⟨Z654,(R Z5239 u109 109),Z654,Z654⟩,⟨Z1597,Z6898,Z1597,Z1597⟩,Z2856,(R Z4116 u78 78)⟩,⟨⟨(R u84 Z894 84),(R Z5401 u112 112),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1871,Z7437,Z1871,Z1871⟩,(R (R (R Z3097 u28 28) u58 58) u64 64),Z4675⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4885 u76 76) u112 112),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1175 71),(R Z5782 u106 106),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2261,Z3615⟩,⟨⟨(R u65 Z422 65),(R (R Z5025 u78 78) u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1393,Z6811,Z1393,Z1393⟩,Z2652,Z3840⟩,⟨⟨(R u7 Z723 7),Z5298,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z7025 u116 116),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,Z2878,Z4263⟩,⟨⟨(R Z940 u20 20),(R Z5434 u107 107),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R u102 Z1973 102) u118 118),(R (R Z7562 u108 108) u116 116),(R (R u102 Z1973 102) u118 118),(R (R u102 Z1973 102) u118 118)⟩,(R (R Z3260 u125 125) u128 128),Z4732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4781 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5496,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u71 Z2022 71),(R (R Z7761 u28 28) u116 116),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3386⟩,⟨⟨(R u7 Z317 7),(R Z4939 u78 78),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z1227 84),(R Z5848 u112 112),(R u84 Z1227 84),(R u84 Z1227 84)⟩,(R (R Z2452 u107 107) u112 112),Z3718⟩,⟨⟨Z499,(R Z5047 u78 78),Z499,Z499⟩,⟨(R u62 (R u30 Z1513 30) 62),Z6858,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,Z2719,(R Z3990 u76 76)⟩,⟨⟨(R (R (R Z806 u76 76) u78 78) u112 112),Z5349,(R (R (R Z806 u76 76) u78 78) u112 112),(R (R (R Z806 u76 76) u78 78) u112 112)⟩,⟨(R u36 Z1773 36),(R Z7154 u108 108),(R u36 Z1773 36),(R u36 Z1773 36)⟩,(R u121 Z2955 121),Z4351⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4803 u76 76) u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1099 u54 54),(R Z5632 u112 112),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R Z2160 u58 58),(R Z7823 u108 108),(R Z2160 u58 58),(R Z2160 u58 58)⟩,Z3449⟩,⟨⟨Z334,(R Z4961 u78 78),Z334,Z334⟩,⟨(R u30 Z1305 30),(R Z6727 u108 108),(R u30 Z1305 30),(R u30 Z1305 30)⟩,(R u121 Z2542 121),Z3763⟩,⟨⟨Z555,Z5202,Z555,Z555⟩,⟨(R u93 Z1581 93),Z6886,(R u93 Z1581 93),(R u93 Z1581 93)⟩,Z2826,(R (R Z4089 u78 78) u109 109)⟩,⟨⟨Z871,(R Z5388 u107 107),Z871,Z871⟩,⟨(R u36 Z1828 36),Z7275,(R u36 Z1828 36),(R u36 Z1828 36)⟩,(R u57 Z3033 57),(R Z4614 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4865 u76 76) u106 106),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1146 7),(R (R Z5759 u106 106) u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2249,Z3546⟩,⟨⟨(R u71 Z367 71),(R (R (R Z5013 u78 78) u106 106) u109 109),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1373,Z6764,Z1373,Z1373⟩,Z2619,Z3821⟩,⟨⟨Z663,Z5243,Z663,Z663⟩,⟨(R u30 Z1608 30),(R Z6928 u108 108),(R u30 Z1608 30),(R u30 Z1608 30)⟩,Z2862,Z4191⟩,⟨⟨(R u84 Z902 84),Z5406,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u102 Z1900 102),Z7456,(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R (R (R Z3121 u108 108) u116 116) u122 122),Z4691⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4895 u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1203 u20 20),(R (R Z5792 u107 107) u109 109),(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R (R Z2318 u46 46) u61 61),Z3644⟩,⟨⟨(R u65 Z430 65),(R (R Z5030 u78 78) u109 109),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1427,Z6817,Z1427,Z1427⟩,(R Z2660 u116 116),Z3860⟩,⟨⟨(R u71 Z739 71),Z5314,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1692 65),Z7061,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2897,(R Z4284 u109 109)⟩,⟨⟨(R u84 Z950 84),(R Z5467 u106 106),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u7 Z1986 7),(R (R Z7628 u108 108) u116 116),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3326,(R (R Z4738 u76 76) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4786 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1049 u29 29),Z5506,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u102 Z2059 102),(R (R Z7768 u28 28) u116 116),(R u102 Z2059 102),(R u102 Z2059 102)⟩,Z3422⟩,⟨⟨(R u71 Z321 71),(R (R Z4945 u78 78) u112 112),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u57 Z1251 57),Z5858,(R u57 Z1251 57),(R u57 Z1251 57)⟩,(R (R Z2477 u46 46) u64 64),Z3735⟩,⟨⟨Z519,(R Z5051 u78 78),Z519,Z519⟩,⟨(R u62 (R u30 Z1519 30) 62),Z6864,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,(R (R Z2743 u54 54) u61 61),(R Z4032 u76 76)⟩,⟨⟨(R (R (R Z810 u76 76) u78 78) u112 112),(R (R Z5375 u106 106) u112 112),(R (R (R Z810 u76 76) u78 78) u112 112),(R (R (R Z810 u76 76) u78 78) u112 112)⟩,⟨(R (R Z1815 u100 100) u107 107),Z7166,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,(R u121 Z2962 121),Z4452⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4828 u76 76) u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1123 u94 94),Z5638,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2198,(R Z7829 u108 108),Z2198,Z2198⟩,Z3491⟩,⟨⟨(R u7 Z338 7),(R Z4965 u78 78),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1337 u94 94) u122 122),Z6743,(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,(R u121 Z2550 121),Z3778⟩,⟨⟨(R Z570 u28 28),Z5206,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1586,Z6890,Z1586,Z1586⟩,Z2834,(R (R Z4096 u78 78) u112 112)⟩,⟨⟨Z884,(R Z5393 u109 109),Z884,Z884⟩,⟨(R u36 Z1832 36),Z7300,(R u36 Z1832 36),(R u36 Z1832 36)⟩,(R u121 Z3048 121),(R Z4631 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4869 u76 76) u107 107) u112 112),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1161 71),(R (R Z5772 u106 106) u112 112),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u36 Z2253 36),Z3564⟩,⟨⟨Z386,(R (R Z5017 u78 78) u106 106),Z386,Z386⟩,⟨Z1384,(R Z6789 u108 108),Z1384,Z1384⟩,Z2626,Z3826⟩,⟨⟨(R u7 Z707 7),(R Z5271 u106 106),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1637,Z6965,Z1637,Z1637⟩,Z2866,(R Z4219 u107 107)⟩,⟨⟨(R u84 Z906 84),Z5410,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u110 (R u102 Z1952 102) 110),Z7469,(R u110 (R u102 Z1952 102) 110),(R u110 (R u102 Z1952 102) 110)⟩,(R (R Z3232 u61 61) u64 64),Z4700⟩⟩,⟨⟨⟨(R Z270 u38 38),(R Z4924 u78 78),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1212,(R Z5803 u107 107),Z1212,Z1212⟩,Z2402,Z3651⟩,⟨⟨Z452,(R (R Z5034 u78 78) u109 109),Z452,Z452⟩,⟨(R u84 Z1435 84),Z6823,(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R Z2664 u116 116),Z3866⟩,⟨⟨(R u71 Z746 71),Z5321,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1700 65),Z7075,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2914,Z4296⟩,⟨⟨(R u84 Z998 84),(R Z5471 u106 106),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u7 Z1993 7),(R Z7676 u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3341,(R (R Z4746 u76 76) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4768 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z1008 84),(R Z5479 u107 107),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u71 Z2010 71),(R Z7741 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3357⟩,⟨⟨(R u7 Z305 7),(R Z4931 u78 78),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u84 Z1220 84),(R Z5808 u107 107),(R u84 Z1220 84),(R u84 Z1220 84)⟩,Z2413,Z3707⟩,⟨⟨Z465,(R (R Z5039 u78 78) u112 112),Z465,Z465⟩,⟨(R u93 Z1487 93),(R Z6843 u28 28),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u36 Z2672 36),Z3882⟩,⟨⟨Z769,(R Z5342 u106 106),Z769,Z769⟩,⟨Z1720,Z7090,Z1720,Z1720⟩,(R (R (R Z2930 u116 116) u118 118) u128 128),Z4308⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4793 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1077,(R Z5613 u106 106),Z1077,Z1077⟩,⟨(R u57 Z2089 57),(R Z7791 u108 108),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3436⟩,⟨⟨(R u71 Z327 71),(R Z4950 u78 78),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5868,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,(R u57 Z2515 57),Z3756⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z5056 u78 78),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1571,(R Z6870 u108 108),Z1571,Z1571⟩,Z2761,(R Z4057 u78 78)⟩,⟨⟨(R u1 Z825 1),(R Z5380 u106 106),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u36 Z1821 36),Z7199,(R u36 Z1821 36),(R u36 Z1821 36)⟩,(R u57 Z3020 57),(R Z4571 u106 106)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4836 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1129,Z5648,Z1129,Z1129⟩,Z2214,Z3505⟩,⟨⟨(R u7 Z343 7),(R Z4985 u78 78),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1358,(R Z6754 u28 28),Z1358,Z1358⟩,Z2596,Z3789⟩,⟨⟨(R u93 Z637 93),Z5221,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R u93 Z1592 93),Z6895,(R u93 Z1592 93),(R u93 Z1592 93)⟩,Z2853,(R Z4109 u78 78)⟩,⟨⟨(R Z890 u20 20),(R Z5398 u112 112),(R Z890 u20 20),(R Z890 u20 20)⟩,⟨(R u36 Z1837 36),Z7416,(R u36 Z1837 36),(R u36 Z1837 36)⟩,(R (R Z3092 u58 58) u64 64),(R Z4655 u112 112)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4882 u76 76) u109 109),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u71 Z1171 71),(R Z5779 u106 106),(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2258,Z3609⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5022 u78 78) u107 107) u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1390,Z6805,Z1390,Z1390⟩,Z2637,Z3833⟩,⟨⟨(R u7 Z719 7),(R Z5280 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1654 u94 94) u128 128),Z7009,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,Z2875,Z4251⟩,⟨⟨Z928,Z5415,Z928,Z928⟩,⟨(R u102 Z1963 102),Z7506,(R u102 Z1963 102),(R u102 Z1963 102)⟩,Z3257,Z4719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4775 u76 76) u107 107),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5492 u112 112),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u71 Z2018 71),(R Z7751 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3382⟩,⟨⟨(R u7 Z310 7),(R Z4935 u78 78),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1224,(R Z5835 u109 109),Z1224,Z1224⟩,(R (R (R Z2449 u107 107) u109 109) u112 112),Z3713⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u106 106),(R Z5044 u78 78),(R (R (R Z492 u76 76) u78 78) u106 106),(R (R (R Z492 u76 76) u78 78) u106 106)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z6847 u28 28),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,(R u36 Z2680 36),(R (R Z3976 u76 76) u78 78)⟩,⟨⟨Z777,Z5346,Z777,Z777⟩,⟨(R (R Z1762 u100 100) u106 106),Z7140,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,(R u57 Z2946 57),(R Z4335 u107 107)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4797 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u30 Z1087 30),(R Z5622 u107 107),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R (R (R Z2131 u106 106) u107 107) u109 109),(R Z7808 u108 108),(R (R (R Z2131 u106 106) u107 107) u109 109),(R (R (R Z2131 u106 106) u107 107) u109 109)⟩,Z3443⟩,⟨⟨(R u71 Z331 71),(R (R Z4957 u78 78) u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z6713,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,(R u121 Z2535 121),Z3760⟩,⟨⟨Z550,(R Z5199 u107 107),Z550,Z550⟩,⟨Z1578,(R (R Z6879 u108 108) u116 116),Z1578,Z1578⟩,(R (R Z2770 u118 118) u125 125),(R Z4070 u78 78)⟩,⟨⟨(R u65 Z849 65),(R Z5384 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u36 Z1825 36),Z7260,(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R u57 Z3030 57),(R Z4600 u107 107)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4862 u76 76) u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1139 7),(R (R Z5756 u106 106) u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2246,Z3521⟩,⟨⟨(R u71 Z363 71),(R Z4989 u78 78),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1365 u28 28),Z6761,(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R (R Z2611 u118 118) u122 122),Z3806⟩,⟨⟨(R u30 Z655 30),(R Z5240 u112 112),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨Z1598,(R Z6899 u116 116),Z1598,Z1598⟩,Z2858,(R Z4117 u78 78)⟩,⟨⟨Z897,(R Z5402 u112 112),Z897,Z897⟩,⟨(R Z1893 u38 38),(R Z7446 u28 28),(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R (R (R (R Z3118 u108 108) u116 116) u122 122) u128 128),Z4676⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4888 u76 76) u112 112),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1182,(R Z5783 u106 106),Z1182,Z1182⟩,(R u36 Z2262 36),Z3618⟩,⟨⟨(R u65 Z424 65),(R (R Z5026 u78 78) u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1421,Z6812,Z1421,Z1421⟩,Z2656,Z3854⟩,⟨⟨(R u7 Z725 7),Z5300,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1666 1),(R (R Z7032 u108 108) u116 116),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2884,Z4264⟩,⟨⟨(R Z942 u20 20),Z5437,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1977,(R Z7614 u108 108),Z1977,Z1977⟩,(R (R Z3261 u125 125) u128 128),(R (R Z4734 u76 76) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4782 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1023,Z5498,Z1023,Z1023⟩,⟨(R u71 Z2023 71),(R (R Z7763 u28 28) u108 108),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3388⟩,⟨⟨(R u71 Z318 71),(R (R Z4942 u78 78) u106 106),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1228,(R Z5850 u112 112),Z1228,Z1228⟩,(R (R Z2453 u107 107) u109 109),Z3719⟩,⟨⟨Z503,(R Z5048 u78 78),Z503,Z503⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z6859 u108 108),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,Z2735,(R (R Z4014 u76 76) u107 107)⟩,⟨⟨(R (R (R Z807 u76 76) u78 78) u112 112),Z5350,(R (R (R Z807 u76 76) u78 78) u112 112),(R (R (R Z807 u76 76) u78 78) u112 112)⟩,⟨Z1791,(R Z7156 u116 116),Z1791,Z1791⟩,(R u121 Z2956 121),Z4352⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4807 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1103,(R Z5634 u112 112),Z1103,Z1103⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z7825 u116 116),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3458⟩,⟨⟨(R u7 Z335 7),(R Z4962 u78 78),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1312 u28 28) u58 58),Z6730,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,(R u121 Z2544 121),Z3764⟩,⟨⟨Z557,Z5203,Z557,Z557⟩,⟨(R u93 Z1582 93),Z6887,(R u93 Z1582 93),(R u93 Z1582 93)⟩,Z2827,(R (R Z4091 u78 78) u109 109)⟩,⟨⟨Z873,(R Z5389 u107 107),Z873,Z873⟩,⟨(R u36 Z1829 36),(R Z7276 u116 116),(R u36 Z1829 36),(R u36 Z1829 36)⟩,(R u57 Z3034 57),(R Z4616 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4866 u76 76) u106 106),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1148 7),(R (R Z5766 u106 106) u109 109),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u36 Z2250 36),Z3547⟩,⟨⟨(R u71 Z368 71),(R (R (R Z5014 u78 78) u106 106) u112 112),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1375,Z6766,Z1375,Z1375⟩,Z2620,Z3823⟩,⟨⟨(R u30 Z664 30),Z5244,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1614,Z6939,Z1614,Z1614⟩,Z2863,Z4196⟩,⟨⟨(R u84 Z903 84),Z5407,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u102 Z1903 102),(R Z7459 u116 116),(R u102 Z1903 102),(R u102 Z1903 102)⟩,(R (R (R (R Z3123 u108 108) u116 116) u122 122) u128 128),Z4695⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4901 u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1205 u20 20),(R (R Z5794 u107 107) u109 109),(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R (R Z2320 u46 46) u61 61),Z3645⟩,⟨⟨(R u65 Z431 65),(R (R Z5031 u78 78) u109 109),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1429 84),Z6818,(R u84 Z1429 84),(R u84 Z1429 84)⟩,(R Z2661 u116 116),Z3861⟩,⟨⟨(R u71 Z740 71),(R Z5317 u106 106),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1694 65),(R Z7064 u108 108),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R Z2899 u54 54) u64 64),(R Z4288 u112 112)⟩,⟨⟨(R u84 Z952 84),(R Z5468 u106 106),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u7 Z1987 7),(R Z7632 u116 116),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3333,(R (R (R Z4741 u76 76) u78 78) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4789 u76 76) u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1051 93),Z5507,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u102 Z2072 102),(R Z7778 u108 108),(R u102 Z2072 102),(R u102 Z2072 102)⟩,Z3425⟩,⟨⟨(R u71 Z322 71),(R Z4946 u78 78),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1265 121),Z5860,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R (R Z2480 u46 46) u64 64),Z3737⟩,⟨⟨Z531,(R Z5052 u78 78),Z531,Z531⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z6865 u108 108),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,(R (R Z2744 u54 54) u61 61),(R Z4042 u76 76)⟩,⟨⟨Z811,(R Z5376 u106 106),Z811,Z811⟩,⟨(R (R Z1816 u100 100) u107 107),(R (R Z7168 u108 108) u116 116),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,(R u121 Z2963 121),Z4461⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4829 u76 76) u107 107),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1124 u94 94) u118 118),Z5640,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2207,(R (R Z7838 u108 108) u116 116),Z2207,Z2207⟩,Z3498⟩,⟨⟨(R u7 Z339 7),(R (R Z4981 u78 78) u106 106),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z6744 u108 108),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,Z2560,Z3780⟩,⟨⟨(R Z572 u28 28),Z5207,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1588,(R Z6891 u28 28),Z1588,Z1588⟩,Z2836,(R Z4099 u78 78)⟩,⟨⟨(R Z885 u20 20),(R Z5394 u109 109),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u36 Z1833 36),(R Z7303 u108 108),(R u36 Z1833 36),(R u36 Z1833 36)⟩,(R u121 Z3055 121),(R Z4643 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4871 u76 76) u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1163 71),(R Z5775 u106 106),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2254,Z3572⟩,⟨⟨Z387,(R (R Z5018 u78 78) u106 106),Z387,Z387⟩,⟨Z1386,Z6790,Z1386,Z1386⟩,Z2629,Z3827⟩,⟨⟨(R u7 Z710 7),(R Z5274 u106 106),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1638,(R Z6969 u116 116),Z1638,Z1638⟩,Z2869,(R Z4220 u107 107)⟩,⟨⟨Z908,Z5411,Z908,Z908⟩,⟨(R u102 Z1954 102),(R Z7472 u116 116),(R u102 Z1954 102),(R u102 Z1954 102)⟩,(R (R Z3233 u61 61) u64 64),Z4703⟩⟩,⟨⟨⟨(R u102 Z289 102),(R (R Z4927 u78 78) u106 106),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u84 Z1213 84),(R Z5804 u107 107),(R u84 Z1213 84),(R u84 Z1213 84)⟩,Z2404,Z3656⟩,⟨⟨Z453,(R (R Z5035 u78 78) u109 109),Z453,Z453⟩,⟨(R u84 Z1438 84),Z6832,(R u84 Z1438 84),(R u84 Z1438 84)⟩,Z2667,Z3868⟩,⟨⟨(R u71 Z748 71),Z5322,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1701 65),Z7077,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R (R Z2925 u116 116) u118 118) u128 128),Z4298⟩,⟨⟨(R u84 Z999 84),(R Z5475 u107 107),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u7 Z1995 7),(R (R Z7693 u28 28) u108 108),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3351,(R (R Z4747 u76 76) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19955 ok19955)
