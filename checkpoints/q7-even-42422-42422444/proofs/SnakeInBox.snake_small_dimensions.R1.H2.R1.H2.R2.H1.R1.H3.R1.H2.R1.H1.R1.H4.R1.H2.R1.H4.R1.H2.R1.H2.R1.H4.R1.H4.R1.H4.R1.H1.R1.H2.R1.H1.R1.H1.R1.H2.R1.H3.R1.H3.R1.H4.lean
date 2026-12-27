import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s15457 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1035933474257174592) (lf 155653) (lf 155653)) (node (lf 11745452199) (lf 8191327228716233981974) (lf 11745452199) (lf 11745452199)) (lf 1925227) (lf 9060728932)) (node (node (lf 81000833945388945089052676) (lf 6711672916) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 105015911211163) (lf 8781559997477323096102) (lf 105015911211163) (lf 105015911211163)) (lf 2023639) (lf 1080947480969642008)) (node (node (lf 84023517546408279781031942) (lf 7305658325498614562824) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 48933166948361) (lf 3227975) (lf 8855491092258906521644)) (node (node (lf 1368103) (lf 7453160222693544607756) (lf 1368103) (lf 1368103)) (lf 119311441748119) (lf 9060286492) (lf 7896071254737473241142))) (node (node (node (lf 1335435) (lf 963875881829974080) (lf 1335435) (lf 1335435)) (node (lf 8855301943827497320592) (lf 7453250307880231714852) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 827469) (lf 8633850929201975492632)) (node (node (lf 1695919) (lf 6124949611188743929864) (lf 1695919) (lf 1695919)) (node (lf 106115691372719) (lf 7969876242132420296752) (lf 106115691372719) (lf 106115691372719)) (lf 3318163) (lf 1080969471201902620)) (node (node (lf 10268893321) (lf 7674638242969750470664) (lf 10268893321) (lf 10268893321)) (lf 5436465223) (lf 3424599) (lf 7896071253637961613364)) (node (node (lf 860199) (lf 6493992585651732906004) (lf 860199) (lf 860199)) (lf 53332287348761) (lf 1080962875676033076) (lf 1035927976699068470))) (node (node (node (lf 11074183301) (lf 117653516222536) (lf 11074183301) (lf 11074183301)) (node (lf 3557072917) (lf 6494019617145101828134) (lf 3557072917) (lf 3557072917)) (lf 1080995317913600174) (lf 8855256894083166552088)) (node (node (lf 14027202705) (lf 8781316786604770230280) (lf 14027202705) (lf 14027202705)) (node (lf 15235342531) (lf 8560289158177139441734) (lf 15235342531) (lf 15235342531)) (lf 3227925) (lf 810742495758942252)) (node (node (lf 4228112407) (lf 8191237149027105013768) (lf 4228112407) (lf 4228112407)) (lf 16040845519) (lf 3506535) (lf 1053941275965358132)) (node (node (lf 129205167038635) (lf 6125057705276382412822) (lf 129205167038635) (lf 129205167038635)) (lf 193520556769360) (lf 105562176651328) (lf 1035927976699232310))) (node (node (node (lf 684626317392527492) (lf 128651317035080) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1107989974220161190) (lf 8191210143922015158310) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 1666396739890462770) (lf 83569595187224)) (node (node (lf 83417800140907063963435012) (lf 7674539163777948139528) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 98531217821735768226848774) (lf 3195179) (lf 819749698637578284)) (node (node (lf 15235063971) (lf 5682263784414951669772) (lf 15235063971) (lf 15235063971)) (lf 14430134467) (lf 3408255) (lf 1035926877187637300)) (node (node (lf 792728653582860428) (lf 7305703369191469744150) (lf 792728653582860428) (lf 792728653582860428)) (lf 108203214755541699262988326) (lf 117656804573260) (lf 7896071256936496496698)))) (node (node (node (node (lf 286739) (lf 105559827775552) (lf 286739) (lf 286739)) (node (lf 16040452263) (lf 8560036932408750424090) (lf 16040452263) (lf 16040452263)) (lf 130857656139978) (lf 128652189614186)) (node (node (lf 253969) (lf 8456536148) (lf 253969) (lf 253969)) (node (lf 102816283967642) (lf 8560262118987189125158) (lf 102816283967642) (lf 102816283967642)) (lf 16577650871) (lf 819754091852234780)) (node (node (lf 819738705199775878) (lf 8191102041038283653128) (lf 819738705199775878) (lf 819738705199775878)) (lf 12175202411205714526218) (lf 3457353) (lf 819754093865517108)) (node (node (lf 127005875364007) (lf 7453223273088327909388) (lf 127005875364007) (lf 127005875364007)) (lf 135804250415255) (lf 94567328940076) (lf 864791192469504054))) (node (node (node (lf 1597603) (lf 1035933474257403968) (lf 1597603) (lf 1597603)) (node (lf 3691421747) (lf 7969786163542802956324) (lf 3691421747) (lf 3691421747)) (lf 69826572574827) (lf 810731500911099928)) (node (node (lf 3288473613) (lf 7305541231908302716936) (lf 3288473613) (lf 3288473613)) (node (lf 105565935550638) (lf 8560289146082511536176) (lf 105565935550638) (lf 105565935550638)) (lf 3211529) (lf 131948912115740)) (node (node (lf 14563877013) (lf 8781442887394336833544) (lf 14563877013) (lf 14563877013)) (lf 7449731147) (lf 3408225) (lf 98961147363380)) (node (node (lf 7046733833) (lf 7674584206371291693076) (lf 7046733833) (lf 7046733833)) (lf 48933972287513) (lf 100064618512438) (lf 100062269702198))) (node (node (node (lf 73735) (lf 131948912214088) (lf 73735) (lf 73735)) (node (lf 12148162708) (lf 7231916401692590342182) (lf 12148162708) (lf 12148162708)) (lf 7584211049) (lf 837753102030815256)) (node (node (lf 10134659219) (lf 7010438362724686807048) (lf 10134659219) (lf 10134659219)) (lf 46734412161093) (lf 3277079) (lf 810742497637990444)) (node (node (lf 12886147216) (lf 8191246156226359771144) (lf 12886147216) (lf 12886147216)) (lf 62127843418185) (lf 3482023) (lf 98962758074420)) (node (node (lf 8633913991695816810634) (lf 8560027923010472411158) (lf 8633913991695816810634) (lf 8633913991695816810634)) (lf 15772475619) (lf 105562445217856) (lf 1035927976699265078))) (node (node (node (lf 106507) (lf 8456405068) (lf 106507) (lf 106507)) (node (lf 450613) (lf 7453367402570055188518) (lf 450613) (lf 450613)) (lf 1859795) (lf 83569326784536)) (node (node (lf 83572884127876) (lf 6272631650169745866760) (lf 83572884127876) (lf 83572884127876)) (lf 1035941177349128326) (lf 3326251) (lf 864785692898099244)) (node (node (lf 12013887651) (lf 6493920523659648335884) (lf 12013887651) (lf 12013887651)) (lf 1531272257522516036) (lf 810731504870522904) (lf 8855473082258443518004)) (node (node (lf 96768634421388) (lf 7453340372176197894166) (lf 96768634421388) (lf 96768634421388)) (lf 131407277777063) (lf 126452897726548) (lf 102263037689914)))) (node (node (node (node (lf 1138821) (lf 1035933474257272896) (lf 1138821) (lf 1138821)) (node (lf 132504104607919) (lf 7674755346455666966554) (lf 132504104607919) (lf 132504104607919)) (lf 1071985919098699946) (lf 83569594826776)) (node (node (lf 1187979) (lf 8634112172065223917654) (lf 1187979) (lf 1187979)) (node (lf 69823350956091) (lf 8781505956480817807402) (lf 69823350956091) (lf 69823350956091)) (lf 2015448) (lf 100061195714588)) (node (node (lf 963870385950048390) (lf 7010528434717234380808) (lf 963870385950048390) (lf 963870385950048390)) (lf 15772246211) (lf 3244369) (lf 8486322028001467220020)) (node (node (lf 1035927981531652230) (lf 8560036924712169029644) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 8191327264458147414166) (lf 963869285364187188) (lf 100062269603894))) (node (node (node (lf 2483134469) (lf 8855491103254022799424) (lf 2483134469) (lf 2483134469)) (node (lf 12148170915) (lf 8560145024297365651492) (lf 12148170915) (lf 12148170915)) (lf 110620845065368920025317422) (lf 8486313005409049673752)) (node (node (lf 9731940489) (lf 8781280757807751200776) (lf 9731940489) (lf 9731940489)) (node (lf 12953567408) (lf 7674755366246876266558) (lf 12953567408) (lf 12953567408)) (lf 3293453) (lf 131948912214044)) (node (node (lf 85231410240267290920763402) (lf 7674701293364533772296) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 14027448519) (lf 3309923) (lf 98962757976116)) (node (node (lf 10920940892388130586632) (lf 7305793440084505690132) (lf 10920940892388130586632) (lf 10920940892388130586632)) (lf 1663131) (lf 1035927978913873974) (lf 100064014532662))) (node (node (node (lf 1122439) (lf 1053959967663112264) (lf 1122439) (lf 1122439)) (node (lf 4228309031) (lf 7969786164642314584102) (lf 4228309031) (lf 4228309031)) (lf 132507192074417) (lf 864774698050256920)) (node (node (lf 10403111059) (lf 7674521149379438624776) (lf 10403111059) (lf 10403111059)) (lf 13222035588) (lf 3195163) (lf 7084369473998944649260)) (node (node (lf 12886147216) (lf 7969930263337716285448) (lf 12886147216) (lf 12886147216)) (lf 101553901350691461298454544) (lf 3506547) (lf 963869282746941492)) (node (node (lf 26941055131685) (lf 7231871356900223533078) (lf 26941055131685) (lf 26941055131685)) (lf 15772442787) (lf 117656804573256) (lf 8634112154473037873206))) (node (node (node (lf 1155211) (lf 128649974808652) (lf 1155211) (lf 1155211)) (node (lf 532533) (lf 7453376409769309945894) (lf 532533) (lf 532533)) (lf 2023543) (lf 83571340050456)) (node (node (lf 98966248267908) (lf 7453223270889304653832) (lf 98966248267908) (lf 98966248267908)) (lf 48933166964805) (lf 3309881) (lf 864785694911365164)) (node (node (lf 6778429477) (lf 7453151215494289850380) (lf 6778429477) (lf 6778429477)) (lf 52232775721031) (lf 83571943997464) (lf 837769591886659638)) (node (node (lf 7449468971) (lf 8781505945485701529622) (lf 7449468971) (lf 7449468971)) (lf 9076870067985174806694) (lf 1035945571099918422) (lf 102263037919290)))) (node (node (node (node (lf 1204359) (lf 963875880085143616) (lf 1204359) (lf 1204359)) (node (lf 132504104607889) (lf 7674593222366639472676) (lf 132504104607889) (lf 132504104607889)) (lf 876589) (lf 6715389545532692463640)) (node (node (lf 1433739) (lf 1080992560946430052) (lf 1433739) (lf 1433739)) (node (lf 96114251527134608856825886) (lf 7969849220534656024624) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 1720444884563640414) (lf 963875879145439260)) (node (node (lf 5972893719) (lf 8781415865796572561416) (lf 5972893719) (lf 5972893719)) (lf 42336231399437) (lf 3473749) (lf 837768491569725492)) (node (node (lf 2617548809) (lf 7453340366678639755276) (lf 2617548809) (lf 2617548809)) (lf 53332287348821) (lf 98965375451188) (lf 100061195894838))) (node (node (node (lf 11074084997) (lf 6711509064) (lf 11074084997) (lf 11074084997)) (node (lf 12282388627) (lf 7969885242734605287460) (lf 12282388627) (lf 12282388627)) (lf 132507192090831) (lf 819738699897421848)) (node (node (lf 11879456905) (lf 7231790284410349322248) (lf 11879456905) (lf 11879456905)) (node (lf 5033746499) (lf 8781560015069509140550) (lf 5033746499) (lf 5033746499)) (lf 3260687) (lf 8456536092)) (node (node (lf 15944730714125) (lf 7305793433487435923464) (lf 15944730714125) (lf 15944730714125)) (lf 14966972619) (lf 3506533) (lf 98961684267060)) (node (node (lf 58827831861283) (lf 6125012669280108625942) (lf 58827831861283) (lf 58827831861283)) (lf 14967029966) (lf 1080963975456096310) (lf 8634040096878999814198))) (node (node (node (lf 1122313) (lf 128649974775880) (lf 1122313) (lf 1122313)) (node (lf 105015642841255) (lf 7231979452087373643814) (lf 105015642841255) (lf 105015642841255)) (lf 132507124957360) (lf 83567984574488)) (node (node (lf 29139004497941) (lf 8781325793804024987656) (lf 29139004497941) (lf 29139004497941)) (lf 56630151012419) (lf 3227943) (lf 819749696624312364)) (node (node (lf 2886000675) (lf 8560262102494514708488) (lf 2886000675) (lf 2886000675)) (lf 131955422773392) (lf 3219847) (lf 98962758172724)) (node (node (lf 26941055082509) (lf 7969741119849947774998) (lf 26941055082509) (lf 26941055082509)) (lf 61029942616103) (lf 126452897726536) (lf 1053942376819408950))) (node (node (node (lf 1155085) (lf 117654187327572) (lf 1155085) (lf 1155085)) (node (lf 1531963) (lf 8560181054193896308774) (lf 1531963) (lf 1531963)) (lf 7986798679) (lf 1035911484024717336)) (node (node (lf 84022336846697872777953286) (lf 6272640657369000624136) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 44535120453641) (lf 3350935) (lf 94564711497772)) (node (node (lf 98967590576290) (lf 8559955859918876213260) (lf 98967590576290) (lf 98967590576290)) (lf 103367511432038939215151174) (lf 83572212662296) (lf 8855274924974350483510)) (node (node (lf 11879702699) (lf 8191237156723686408214) (lf 11879702699) (lf 11879702699)) (lf 7047258185) (lf 131950455947360) (lf 105558754000960))))) (node (node (node (node (node (lf 548869) (lf 1080969471201968192) (lf 548869) (lf 548869)) (node (lf 12819226795) (lf 7453223280784909303834) (lf 12819226795) (lf 12819226795)) (lf 61030076604459) (lf 1053968765970890854)) (node (node (lf 81000834017446539126980612) (lf 128649974775892) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 104466155454634) (lf 7969930279830390702118) (lf 104466155454634) (lf 104466155454634)) (lf 2023607) (lf 8855491081263790243864)) (node (node (lf 118207768879251) (lf 7453232278088559411208) (lf 118207768879251) (lf 118207768879251)) (lf 48933703852041) (lf 3260743) (lf 7084369478396991160372)) (node (node (lf 6912663591) (lf 7674521151578461880332) (lf 6912663591) (lf 6912663591)) (lf 122610110881991) (lf 126452897726492) (lf 864791190724673590))) (node (node (node (lf 1597579) (lf 105559827939392) (lf 1597579) (lf 1597579)) (node (lf 1080969475564880016) (lf 7969759141945038684196) (lf 1080969475564880016) (lf 1080969475564880016)) (lf 827437) (lf 8855211858086892765208)) (node (node (lf 927837190414745734) (lf 6272523563778688778248) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 864796144299327662) (lf 7674737344151785357360) (lf 864796144299327662) (lf 864796144299327662)) (lf 3350935) (lf 105561572507676)) (node (node (lf 14563877015) (lf 7969786148149640167432) (lf 14563877015) (lf 14563877015)) (lf 7449747535) (lf 3490135) (lf 864790091213045812)) (node (node (lf 401445) (lf 7231862348601457147924) (lf 401445) (lf 401445)) (lf 48934106505241) (lf 98965375664180) (lf 1053942375476985910))) (node (node (node (lf 13221666949) (lf 6443139144) (lf 13221666949) (lf 13221666949)) (node (lf 1387137825643986964) (lf 7010528451209908797478) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 1080995317645164718) (lf 819738703521300504)) (node (node (lf 1543675923) (lf 6124994647185017716744) (lf 1543675923) (lf 1543675923)) (node (lf 8338874188302428700867) (lf 8781650092559614853200) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 3162391) (lf 810742496564248620)) (node (node (lf 6375596055) (lf 8781532959386884407304) (lf 6375596055) (lf 6375596055)) (lf 1712209) (lf 3162479) (lf 1080962874132234292)) (node (node (lf 129205167022243) (lf 7010501420816051503126) (lf 129205167022243) (lf 129205167022243)) (lf 6913040483) (lf 963875882433953856) (lf 1053942375477149750))) (node (node (node (lf 79174032212100) (lf 131949851967560) (lf 79174032212100) (lf 79174032212100)) (node (lf 1107989974220161174) (lf 8560145025396877279270) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 2023651) (lf 1053925882802536472)) (node (node (lf 83418980732527781374738436) (lf 7969687068957837836296) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 98531217821735768159698950) (lf 3244331) (lf 864785691287486508)) (node (node (lf 11476983971) (lf 6051198665889813790732) (lf 11476983971) (lf 11476983971)) (lf 14430134419) (lf 3441023) (lf 1053941275965554740)) (node (node (lf 96768634470564) (lf 7969786155846221561878) (lf 96768634470564) (lf 96768634470564)) (lf 128108608643271) (lf 9328951372) (lf 864793389747929146)))) (node (node (node (node (lf 548883) (lf 963875879145603136) (lf 548883) (lf 548883)) (node (lf 16040583343) (lf 7453340374375221149722) (lf 16040583343) (lf 16040583343)) (lf 130857656139946) (lf 774702701744455704)) (node (node (lf 385041) (lf 1053959967663194198) (lf 385041) (lf 385041)) (node (lf 855786745484361882) (lf 8781623047872106397734) (lf 855786745484361882) (lf 855786745484361882)) (lf 16577798361) (lf 98962757812252)) (node (node (lf 963853893275631750) (lf 8560036922513145774088) (lf 963853893275631750) (lf 963853893275631750)) (lf 99740291179273090748661770) (lf 3195211) (lf 7896026217641687826484)) (node (node (lf 819750800901554310) (lf 7969732107153134878732) (lf 819750800901554310) (lf 819750800901554310)) (lf 122609976631495) (lf 864790093561856052) (lf 100060658991158))) (node (node (node (lf 7158066364012550996100) (lf 1080969471202197568) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3959857203) (lf 8560081973902582349860) (lf 3959857203) (lf 3959857203)) (lf 69826572574823) (lf 7896017195049270280216)) (node (node (lf 5435957261) (lf 7453115184498247565320) (lf 5435957261) (lf 5435957261)) (node (lf 105015844192430) (lf 7305793463174249873470) (lf 105015844192430) (lf 105015844192430)) (lf 3178765) (lf 8456306716)) (node (node (lf 119307280490633) (lf 7231979435594699227144) (lf 119307280490633) (lf 119307280490633)) (lf 6375989319) (lf 3440993) (lf 98961684234292)) (node (node (lf 401417) (lf 7453232284685629177876) (lf 401417) (lf 401417)) (lf 53332287234073) (lf 963870384875814966) (lf 1035927976699134006))) (node (node (node (lf 188423) (lf 117654187327560) (lf 188423) (lf 188423)) (node (lf 99517749035156) (lf 7305703377987562766374) (lf 99517749035156) (lf 99517749035156)) (lf 7584210993) (lf 864774696171208728)) (node (node (lf 10403094675) (lf 7231799291609604079624) (lf 10403094675) (lf 10403094675)) (lf 55530505183301) (lf 3293463) (lf 8486313016404165951532)) (node (node (lf 1245328) (lf 8781541966586139164680) (lf 1245328) (lf 1245328)) (lf 62128917192781) (lf 3359091) (lf 1035926877187506228)) (node (node (lf 8633913990596238000266) (lf 6272640665065582018582) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 15504007363) (lf 1035933476472012864) (lf 1053942375477182518))) (node (node (node (lf 221195) (lf 1080981565829988428) (lf 221195) (lf 221195)) (node (lf 3691421721) (lf 7674728331454972461094) (lf 3691421721) (lf 3691421721)) (lf 1859763) (lf 83569595219992)) (node (node (lf 98966248267922) (lf 6493992579054663139336) (lf 98966248267922) (lf 98966248267922)) (lf 1035945575395639430) (lf 3506485) (lf 864785693166534700)) (node (node (lf 15235113123) (lf 7010429357724455305228) (lf 15235113123) (lf 15235113123)) (lf 1531272257522515988) (lf 819738704125280280) (lf 1035926878798266420)) (node (node (lf 3288719403) (lf 7969849206241004863510) (lf 3288719403) (lf 3288719403)) (lf 135805324288199) (lf 128652189450324) (lf 102263037788218)))) (node (node (node (node (lf 1204357) (lf 1080969471202066496) (lf 1204357) (lf 1204357)) (node (lf 106114751766673) (lf 6494001601647080685604) (lf 106114751766673) (lf 106114751766673)) (lf 925803) (lf 1035911484024258584)) (node (node (lf 1187975) (lf 131948912345184) (lf 1187975) (lf 1187975)) (node (lf 69823350956087) (lf 7674728333653995716650) (lf 69823350956087) (lf 69823350956087)) (lf 16510681304) (lf 100062269456412)) (node (node (lf 1253401) (lf 7231889363602151653384) (lf 1253401) (lf 1253401)) (lf 1053955576127045770) (lf 3375445) (lf 8855256909476329340980)) (node (node (lf 8486322024707295297670) (lf 7453250294686092181516) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 9076798002144061472918) (lf 963869285632622644) (lf 1053942375476953142))) (node (node (node (lf 4630618117) (lf 1080969472141819968) (lf 4630618117) (lf 4630618117)) (node (lf 12148170899) (lf 7305793448880598712356) (lf 12148170899) (lf 12148170899)) (lf 110621361578709332567638062) (lf 8855247886883911794712)) (node (node (lf 1187981) (lf 6051198663690790535176) (lf 1187981) (lf 1187981)) (node (lf 1597507) (lf 7674737355146901635140) (lf 1597507) (lf 1597507)) (lf 3162383) (lf 117654187327516)) (node (node (lf 10404098780955983101962) (lf 7969849198544423469064) (lf 10404098780955983101962) (lf 10404098780955983101962)) (lf 14966989007) (lf 3375461) (lf 1035926877187407924)) (node (node (lf 1400875) (lf 7453367392674450538516) (lf 1400875) (lf 1400875)) (lf 122059885199514) (lf 1035927979182309430) (lf 963870382258569270))) (node (node (node (lf 1237127) (lf 1080981565829988424) (lf 1237127) (lf 1237127)) (node (lf 4228309015) (lf 8191147093527231856678) (lf 4228309015) (lf 4228309015)) (lf 132507191877809) (lf 8486367048604578218008)) (node (node (lf 12013723795) (lf 7969669054559328321544) (lf 12013723795) (lf 12013723795)) (lf 13222035588) (lf 3244315) (lf 819749695013699628)) (node (node (lf 1335331) (lf 8191291192222633558024) (lf 1335331) (lf 1335331)) (lf 16107839694) (lf 3252619) (lf 963869283015376948)) (node (node (lf 26941055131661) (lf 7305658333195195957270) (lf 26941055131661) (lf 26941055131661)) (lf 13134550210374361710628) (lf 9060483144) (lf 8855473083357955145782))) (node (node (node (lf 1269899) (lf 131948912345164) (lf 1269899) (lf 1269899)) (node (lf 434201) (lf 7674737338654227218470) (lf 434201) (lf 434201)) (lf 8523800679) (lf 963853888913047576)) (node (node (lf 1237015) (lf 7674584199774221926408) (lf 1237015) (lf 1237015)) (lf 40136939708425) (lf 3211583) (lf 94563100852268)) (node (node (lf 99517413499043) (lf 7674512144379207122956) (lf 99517413499043) (lf 99517413499043)) (lf 52232775720983) (lf 83571944095768) (lf 7896044233139708969014)) (node (node (lf 4228243495) (lf 7305793441184017317910) (lf 4228243495) (lf 4228243495)) (lf 1908841) (lf 117656804900950) (lf 1035930177333149754)))) (node (node (node (node (lf 1335431) (lf 8486466149786613104704) (lf 1335431) (lf 1335431)) (node (lf 864788446912544912) (lf 7969741127546529169444) (lf 864788446912544912) (lf 864788446912544912)) (lf 925797) (lf 7084324427007554584600)) (node (node (lf 1695883) (lf 131949851967588) (lf 1695883) (lf 1695883)) (node (lf 96114251527134608588390430) (lf 8560145030894435418160) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 1720444884563640382) (lf 105559559241756)) (node (node (lf 10268893333) (lf 7231916385199915925512) (lf 10268893333) (lf 10268893333)) (lf 44535388872717) (lf 3490133) (lf 864790089333997620)) (node (node (lf 401447) (lf 7453160227091591118868) (lf 401447) (lf 401447)) (lf 48934106603593) (lf 1035926879402246196) (lf 963870381587398710))) (node (node (node (lf 13221568645) (lf 126450682921032) (lf 13221568645) (lf 13221568645)) (node (lf 12550824083) (lf 7969930278730879074340) (lf 12550824083) (lf 12550824083)) (lf 132507192090799) (lf 819738700165857304)) (node (node (lf 14026940553) (lf 7305577260705321746440) (lf 14026940553) (lf 14026940553)) (node (lf 13356277955) (lf 7969930297422576746566) (lf 13356277955) (lf 13356277955)) (lf 3293455) (lf 128651317035036)) (node (node (lf 2080595991) (lf 7453367386077380771848) (lf 2080595991) (lf 2080595991)) (lf 16040714443) (lf 3539301) (lf 963869282075770932)) (node (node (lf 90068884478223274941366282) (lf 7010456384819777716246) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 53332690018385) (lf 1035930178205564986) (lf 8855401025763917086774))) (node (node (node (lf 4899151881) (lf 131948912312392) (lf 4899151881) (lf 4899151881)) (node (lf 105015642841239) (lf 7305766428382346068006) (lf 105015642841239) (lf 105015642841239)) (lf 132507124760752) (lf 83568521445400)) (node (node (lf 46731190542357) (lf 6125012661583527231496) (lf 46731190542357) (lf 46731190542357)) (lf 98530627489893313900199942) (lf 3309863) (lf 819749696892747820)) (node (node (lf 11208532131) (lf 8781623031379431981064) (lf 11208532131) (lf 11208532131)) (lf 16107839632) (lf 3416479) (lf 1035926877187604532)) (node (node (lf 97318390292645) (lf 8191102048734865047574) (lf 97318390292645) (lf 97318390292645)) (lf 57731273252903) (lf 128652189450312) (lf 1080963974583681078))) (node (node (node (lf 42333143965709) (lf 117654455763028) (lf 42333143965709) (lf 42333143965709)) (node (lf 34638576050203) (lf 7674755353052736733222) (lf 34638576050203) (lf 34638576050203)) (lf 7986798647) (lf 1080947480969510936)) (node (node (lf 84023517438318590189256710) (lf 6494001586253917896712) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 48933166964745) (lf 3547567) (lf 1053936877918847020)) (node (node (lf 94569074278532) (lf 8781316788803793485836) (lf 94569074278532) (lf 94569074278532)) (lf 103367511432038939215151126) (lf 1035911486239457304) (lf 864791188845625398)) (node (node (lf 11879702695) (lf 8191246163922941165590) (lf 11879702695) (lf 11879702695)) (lf 7584161865) (lf 126452897726564) (lf 963875879145504832))))) (node (node (node (node (node (lf 155659) (lf 105561572573248) (lf 155659) (lf 155659)) (node (lf 16040452267) (lf 7453232287984164061210) (lf 16040452267) (lf 16040452267)) (lf 131407411962027) (lf 126453166358630)) (node (node (lf 774698310208405636) (lf 126450683117652) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 104466155454618) (lf 8191291208715307974694) (lf 104466155454618) (lf 104466155454618)) (lf 16577781975) (lf 810742494416699420)) (node (node (lf 118209782161559) (lf 7674593206973476683784) (lf 118209782161559) (lf 118209782161559)) (lf 57729796874249) (lf 3293511) (lf 819754093060210740)) (node (node (lf 88859811120685952352403462) (lf 6272586616372495335436) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 135804250415303) (lf 128652189450268) (lf 8486367065097252634678))) (node (node (node (lf 1335443) (lf 1035933474257371200) (lf 1335443) (lf 1335443)) (node (lf 1080969475564863632) (lf 7231916400593078714404) (lf 1080969475564863632) (lf 1080969475564863632)) (lf 630829) (lf 6715425574329711493144)) (node (node (lf 1187857) (lf 6493884492663606050824) (lf 1187857) (lf 1187857)) (node (lf 105565935583414) (lf 7969885249331675054128) (lf 105565935583414) (lf 105565935583414)) (lf 3383707) (lf 6443040796)) (node (node (lf 119307280507017) (lf 8191147077034557440008) (lf 119307280507017) (lf 119307280507017)) (lf 5302214727) (lf 3318163) (lf 8855301945472603127860)) (node (node (lf 303113) (lf 7305649324896429572116) (lf 303113) (lf 303113)) (lf 53332287332425) (lf 864791193073483830) (lf 1080963973643862070))) (node (node (node (lf 13221798021) (lf 6711574600) (lf 13221798021) (lf 13221798021)) (node (lf 99517816152213) (lf 7453250308979743342630) (lf 99517816152213) (lf 99517816152213)) (lf 1076488969238724782) (lf 7084387477402337886232)) (node (node (lf 1812111379) (lf 6272568599774962565128) (lf 1812111379) (lf 1812111379)) (lf 1613893) (lf 3211543) (lf 7896017206044386557996)) (node (node (lf 6375858207) (lf 7674737322161552801800) (lf 6375858207) (lf 6375858207)) (lf 53331750412361) (lf 3285391) (lf 963869282075836468)) (node (node (lf 6862972516324592599178) (lf 7231862349700968775702) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 7181492323) (lf 105562176749632) (lf 1080963973644025910))) (node (node (node (lf 83572078723204) (lf 126450682986572) (lf 83572078723204) (lf 83572078723204)) (node (lf 1107986125593821334) (lf 8781505954281794551846) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 2023635) (lf 1080947480969412632)) (node (node (lf 99516071190675) (lf 8781343808202534502408) (lf 99516071190675) (lf 99516071190675)) (lf 127008023044291) (lf 3260715) (lf 864785692092792876)) (node (node (lf 12013854883) (lf 6124985642184786214924) (lf 12013854883) (lf 12013854883)) (lf 1728707) (lf 3473791) (lf 1080962874132430900)) (node (node (lf 96768634470540) (lf 8560081966206000955414) (lf 96768634470540) (lf 96768634470540)) (lf 128108608643239) (lf 9060728908) (lf 8486367067296275890234)))) (node (node (node (node (lf 77978150488493595035746308) (lf 105559559405632) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 106114751783085) (lf 8191210137324945391642) (lf 106114751783085) (lf 106114751783085)) (lf 130857655943338) (lf 819738698689249304)) (node (node (lf 385055) (lf 1080981565830103126) (lf 385055) (lf 385055)) (node (lf 1564735) (lf 8560289140584953397286) (lf 1564735) (lf 1564735)) (lf 16510681304) (lf 1035926877187244060)) (node (node (lf 7896026202252887867526) (lf 8781397851398063046664) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 12175328513094792527882) (lf 3178833) (lf 819754094670823476)) (node (node (lf 1035923583015338118) (lf 7010510422517748121612) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 135804653068487) (lf 98965106786356) (lf 963870381587365942))) (node (node (node (lf 872488965) (lf 105561572802624) (lf 872488965) (lf 872488965)) (node (lf 12282405043) (lf 7453340379872779288612) (lf 12282405043) (lf 12282405043)) (lf 69826438324327) (lf 810731502253277208)) (node (node (lf 5435957257) (lf 7674476113383164837896) (lf 5435957257) (lf 5435957257)) (node (lf 1581121) (lf 7969876249829001691198) (lf 1581121) (lf 1581121)) (lf 3195149) (lf 6711574556)) (node (node (lf 14563877001) (lf 7305766411889671651336) (lf 14563877001) (lf 14563877001)) (lf 7449731143) (lf 3490145) (lf 963869282075738164)) (node (node (lf 860209) (lf 8560036929110215540756) (lf 860209) (lf 860209)) (lf 14564384921) (lf 100064618610742) (lf 1053942375477051446))) (node (node (node (lf 319495) (lf 117654455763016) (lf 319495) (lf 319495)) (node (lf 12148048020) (lf 7453277330577507614758) (lf 12148048020) (lf 12148048020)) (lf 62129856716849) (lf 864774696439644184)) (node (node (lf 12013707411) (lf 7305586267904576503816) (lf 12013707411) (lf 12013707411)) (lf 55531042054213) (lf 3326231) (lf 8855247897879028072492)) (node (node (lf 1573016) (lf 7674755336560062316552) (lf 1573016) (lf 1573016)) (lf 62128917192777) (lf 3391859) (lf 1080962874132299828)) (node (node (lf 8633913991695749628042) (lf 6494001593950499291158) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 15504007331) (lf 1080969472745799744) (lf 1080963973644058678))) (node (node (node (lf 352267) (lf 131948912312396) (lf 352267) (lf 352267)) (node (lf 532535) (lf 7969876236634862157862) (lf 532535) (lf 532535)) (lf 1728691) (lf 1035911484024651800)) (node (node (lf 810731505810817156) (lf 7231862342004387381256) (lf 810731505810817156) (lf 810731505810817156)) (lf 1035945575865442438) (lf 3522869) (lf 8486367059599694495788)) (node (node (lf 3557138469) (lf 7231790286609372577804) (lf 3557138469) (lf 3557138469)) (lf 1531272257522401300) (lf 837753102903230488) (lf 1080962875072053300)) (node (node (lf 3154468903) (lf 8191210135125922136086) (lf 3154468903) (lf 3154468903)) (lf 128108608413863) (lf 117656804655190) (lf 8855401027962940342330)))) (node (node (node (node (lf 1335429) (lf 105561572671552) (lf 1335429) (lf 1335429)) (node (lf 132504104607917) (lf 7010510435711887654948) (lf 132504104607917) (lf 132504104607917)) (lf 876645) (lf 1080947480969052184)) (node (node (lf 1433745) (lf 8456536160) (lf 1433745) (lf 1433745)) (node (lf 69823216705591) (lf 7674737340853250474026) (lf 69823216705591) (lf 69823216705591)) (lf 1900760) (lf 105557948629020)) (node (node (lf 1677910037) (lf 7453250292487068925960) (lf 1677910037) (lf 1677910037)) (lf 44535388921925) (lf 3391829) (lf 819754096684089396)) (node (node (lf 3288653861) (lf 7969759128750899150860) (lf 3288653861) (lf 3288653861)) (lf 9076798001593970114710) (lf 98965106982964) (lf 1080963973643829302))) (node (node (node (lf 9463472261) (lf 5637767240) (lf 9463472261) (lf 9463472261)) (node (lf 12550856883) (lf 8191237164420267802660) (lf 12550856883) (lf 12550856883)) (lf 110621361574202983892762670) (lf 6863008534118911098904)) (node (node (lf 11879456909) (lf 6124985639985762959368) (lf 11879456909) (lf 11879456909)) (node (lf 4765294659) (lf 7969885260326791331908) (lf 4765294659) (lf 4765294659)) (lf 3211535) (lf 1080981565829988380)) (node (node (lf 10404224882845061103626) (lf 8560145008904202862600) (lf 10404224882845061103626) (lf 10404224882845061103626)) (lf 16040730831) (lf 3391845) (lf 1080962874132201524)) (node (node (lf 32438747504683) (lf 7674728321559367811092) (lf 32438747504683) (lf 32438747504683)) (lf 1826911) (lf 1053942377691824182) (lf 963870382527004726))) (node (node (node (lf 1368199) (lf 117656200593480) (lf 1368199) (lf 1368199)) (node (lf 3691307031) (lf 8560081975002093977638) (lf 3691307031) (lf 3691307031)) (lf 132506789224625) (lf 8855301930079440338968)) (node (node (lf 12013756563) (lf 8191029983444245594120) (lf 12013756563) (lf 12013756563)) (lf 1613956) (lf 3277083) (lf 819749695819005996)) (node (node (lf 2885984291) (lf 8781587002582412951560) (lf 2885984291) (lf 2885984291)) (lf 14027440272) (lf 3449251) (lf 8855401024664405458996)) (node (node (lf 24741897609229) (lf 7453232285785140805654) (lf 24741897609229) (lf 24741897609229)) (lf 1892455) (lf 9060515912) (lf 1035927978309894198))) (node (node (node (lf 1400971) (lf 1080992560946430028) (lf 1400971) (lf 1400971)) (node (lf 532505) (lf 7969885243834116915238) (lf 532505) (lf 532505)) (lf 8523800663) (lf 83569326850072)) (node (node (lf 30238247673875) (lf 7969732104954111623176) (lf 30238247673875) (lf 30238247673875)) (lf 48933703852103) (lf 3277119) (lf 94564711465004)) (node (node (lf 99517413499013) (lf 7969660049559096819724) (lf 99517413499013) (lf 99517413499013)) (lf 48934106488855) (lf 83571944194072) (lf 837769592960401462)) (node (node (lf 7449468967) (lf 7453367393773962166294) (lf 7449468967) (lf 7449468967)) (lf 7047274597) (lf 9060515936) (lf 1053944575842664506)))) (node (node (node (node (lf 1597575) (lf 8634040102376557953088) (lf 1597575) (lf 1597575)) (node (lf 1080969475564880044) (lf 8191102056431446442020) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 925773) (lf 774702704428941336)) (node (node (lf 1433735) (lf 5460866824533992112136) (lf 1433735) (lf 1433735)) (node (lf 96114251522628260181950494) (lf 7305793455477668479024) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 1720444884563509310) (lf 105559827677212)) (node (node (lf 84122774184073) (lf 7305703361494888349704) (lf 84122774184073) (lf 84122774184073)) (lf 1695823) (lf 3539285) (lf 864790089602433076)) (node (node (lf 3288653833) (lf 7453178241490100633620) (lf 3288653833) (lf 3288653833)) (lf 48934106603545) (lf 1035926879670681652) (lf 100062001201206))) (node (node (node (lf 10000375941) (lf 128649974612040) (lf 10000375941) (lf 10000375941)) (node (lf 1482805) (lf 8191327236412815376420) (lf 1482805) (lf 1482805)) (lf 131407411994831) (lf 819738700702728216)) (node (node (lf 1450129) (lf 7453151213295266594824) (lf 1450129) (lf 1450129)) (node (lf 13624729795) (lf 8191291226307494019142) (lf 13624729795) (lf 13624729795)) (lf 3326223) (lf 6715425585324827770924)) (node (node (lf 4228112411) (lf 7674728314962298044424) (lf 4228112411) (lf 4228112411)) (lf 14966972615) (lf 3359079) (lf 98962758008884)) (node (node (lf 90068884532267570048622602) (lf 7453178242589612261398) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (lf 1585320401457315920) (lf 1053944576715079738) (lf 963870384271835190))) (node (node (node (lf 79791760533807327459983364) (lf 128649974808648) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 105015642742935) (lf 7453340380972290916390) (lf 105015642742935) (lf 105015642742935)) (lf 132506722107568) (lf 963853888912949272)) (node (node (lf 46732801155093) (lf 6493947543058389352456) (lf 46732801155093) (lf 46732801155093)) (lf 98531217785703672605851654) (lf 3506473) (lf 8486322023603420708908)) (node (node (lf 11476967587) (lf 8560289124092278980616) (lf 11476967587) (lf 11476967587)) (lf 5839167571) (lf 3359103) (lf 1080962874132398132)) (node (node (lf 95119232770189) (lf 8560036930209727168534) (lf 95119232770189) (lf 95119232770189)) (lf 61029808136231) (lf 131950455947336) (lf 864793387868880954))) (node (node (node (lf 42333143932933) (lf 1035945568885194836) (lf 42333143932933) (lf 42333143932933)) (node (lf 105015911276715) (lf 7969903258232626429990) (lf 105015911276715) (lf 105015911276715)) (lf 7986667575) (lf 963853889584152600)) (node (node (lf 84023517546404981246148614) (lf 7010510420318724866056) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 48933703852101) (lf 3162439) (lf 1053936877919043628)) (node (node (lf 98967120789636) (lf 6124994649384040972300) (lf 98967120789636) (lf 98967120789636)) (lf 103367511432038939215052822) (lf 1080947482513244184) (lf 864791189114060854)) (node (node (lf 12819243183) (lf 7674755344256643710998) (lf 12819243183) (lf 12819243183)) (lf 16175145191) (lf 128652189450340) (lf 105559559307328))))) (node (node (node (node (node (lf 548875) (lf 105558754033728) (lf 548875) (lf 548875)) (node (lf 12819226791) (lf 7969741122048971030554) (lf 12819226791) (lf 12819226791)) (lf 131407411765419) (lf 1080992562758418538)) (node (node (lf 79174300680324) (lf 131948912345172) (lf 79174300680324) (lf 79174300680324)) (node (lf 104466155389082) (lf 8191327237512327004198) (lf 104466155389082) (lf 104466155389082)) (lf 16577781943) (lf 94563637493788)) (node (node (lf 118209782145171) (lf 7969741112153366380552) (lf 118209782145171) (lf 118209782145171)) (lf 99135754527523827993837576) (lf 3342663) (lf 819754093328646196)) (node (node (lf 127005875298467) (lf 7453178237092054122508) (lf 127005875298467) (lf 127005875298467)) (lf 119311441649815) (lf 94567328743468) (lf 8855301946572114755638))) (node (node (node (lf 1597587) (lf 1080969471202164800) (lf 1597587) (lf 1597587)) (node (lf 1466419) (lf 7453277329477995986980) (lf 1466419) (lf 1466419)) (lf 1957999) (lf 6862999526919656341528)) (node (node (lf 1140957193) (lf 7231754255613330292744) (lf 1140957193) (lf 1140957193)) (node (lf 105565935583406) (lf 8191246178216592326704) (lf 105565935583406) (lf 105565935583406)) (lf 3178761) (lf 6711476252)) (node (node (lf 10268876937) (lf 8560081958509419560968) (lf 10268876937) (lf 10268876937)) (lf 6375989323) (lf 3375457) (lf 864790092957876276)) (node (node (lf 860197) (lf 7453223277486374420500) (lf 860197) (lf 860197)) (lf 53332287332377) (lf 100064618414134) (lf 100062001266742))) (node (node (node (lf 7231862348606289805445) (lf 128649974677576) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12148162724) (lf 7010555472807673069606) (lf 12148162724) (lf 12148162724)) (lf 1974385) (lf 8855274908481676066840)) (node (node (lf 1812127763) (lf 6493929528659879837704) (lf 1812127763) (lf 1812127763)) (lf 46734143692867) (lf 3227927) (lf 810742497369554988)) (node (node (lf 12953264273) (lf 7969885227341442498568) (lf 12953264273) (lf 12953264273)) (lf 53331750395977) (lf 3342703) (lf 98962489638964)) (node (node (lf 8633859947400709554314) (lf 7453223278585886048278) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 106993846205060452603936802) (lf 105562176782400) (lf 100064014630966))) (node (node (node (lf 83572548509830) (lf 131948912214092) (lf 83572548509830) (lf 83572548509830)) (node (lf 1107989974220062870) (lf 7305793449980110340134) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 2023603) (lf 83568521478168)) (node (node (lf 99516071190661) (lf 6125057697579801018376) (lf 99516071190661) (lf 99516071190661)) (lf 963883583311200390) (lf 3309867) (lf 7896071249239915102252)) (node (node (lf 15235080355) (lf 6272559594774731063308) (lf 15235080355) (lf 15235080355)) (lf 1728659) (lf 3506559) (lf 98964503035956)) (node (node (lf 95119165653132) (lf 7305766419586253045782) (lf 95119165653132) (lf 95119165653132)) (lf 131407277777095) (lf 9060483156) (lf 102261024423994)))) (node (node (node (node (lf 1106053) (lf 105559827841088) (lf 1106053) (lf 1106053)) (node (lf 132503030849709) (lf 7453376403172240179226) (lf 132503030849709) (lf 132503030849709)) (lf 129207784521898) (lf 864774695634042904)) (node (node (lf 81605370723245044590002182) (lf 117656200708182) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 35738356244535) (lf 7969786166841337839658) (lf 35738356244535) (lf 35738356244535)) (lf 2015464) (lf 1080962874132037660)) (node (node (lf 963870386017198214) (lf 6494019600652427411464) (lf 963870386017198214) (lf 963870386017198214)) (lf 15772278987) (lf 3211601) (lf 819754094939258932)) (node (node (lf 1035927981061849222) (lf 7453232280287582666764) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 9076798002144061571270) (lf 98965106884660) (lf 100062001168438))) (node (node (node (lf 1409392645) (lf 1035933475868033088) (lf 1409392645) (lf 1409392645)) (node (lf 12550840499) (lf 7969849213937586257956) (lf 12550840499) (lf 12550840499)) (lf 69826438291535) (lf 810731502521712664)) (node (node (lf 5436219409) (lf 7969624018563054534664) (lf 5436219409) (lf 5436219409)) (node (lf 12953575601) (lf 7969885257028256448574) (lf 12953575601) (lf 12953575601)) (lf 3244301) (lf 126450682986524)) (node (node (lf 972861642219094152) (lf 7453340364479616499720) (lf 972861642219094152) (lf 972861642219094152)) (lf 14027448523) (lf 3514795) (lf 98962489540660)) (node (node (lf 860169) (lf 7453340371076686266388) (lf 860169) (lf 860169)) (lf 14564376728) (lf 100064618643510) (lf 1080963973643927606))) (node (node (node (lf 581639) (lf 1035945568885194824) (lf 581639) (lf 581639)) (node (lf 1499191) (lf 7674638259462424887334) (lf 1499191) (lf 1499191)) (lf 132507192074449) (lf 864774696976515096)) (node (node (lf 14161191059) (lf 7453160220494521352200) (lf 14161191059) (lf 14161191059)) (lf 1614018) (lf 3162395) (lf 810742499382820908)) (node (node (lf 1573008) (lf 8781559980984648679432) (lf 1573008) (lf 1573008)) (lf 101553901283135817486237712) (lf 3473779) (lf 98964502904884)) (node (node (lf 1417261) (lf 7010510428015306260502) (lf 1417261) (lf 1417261)) (lf 15772442819) (lf 9060384840) (lf 100064014663734))) (node (node (node (lf 614411) (lf 126450683117644) (lf 614411) (lf 614411)) (node (lf 450585) (lf 8191237165519779430438) (lf 450585) (lf 450585)) (lf 135255098540210) (lf 1080947480969445400)) (node (node (lf 98966046916740) (lf 7305649318299359805448) (lf 98966046916740) (lf 98966046916740)) (lf 44535120453701) (lf 3178809) (lf 8855301941074556616748)) (node (node (lf 6778363941) (lf 7305577262904345001996) (lf 6778363941) (lf 6778363941)) (lf 1761367) (lf 864774700399067160) (lf 837769591081353270)) (node (node (lf 4228243499) (lf 8560145016600784257046) (lf 4228243499) (lf 4228243499)) (lf 9076870068535266394310) (lf 117656804687958) (lf 963872583295090746)))) (node (node (node (node (lf 1597573) (lf 963875879816708160) (lf 1597573) (lf 1597573)) (node (lf 132503030833297) (lf 7453232293481722200100) (lf 132503030833297) (lf 132503030833297)) (lf 876621) (lf 6641602569237720039448)) (node (node (lf 1695889) (lf 1053968763756265568) (lf 1695889) (lf 1695889)) (node (lf 96111964126363120197550110) (lf 7674755355251759988778) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 69826438225983) (lf 105558753935388)) (node (node (lf 1677910025) (lf 7674611221371986198536) (lf 1677910025) (lf 1677910025)) (lf 44535388921869) (lf 3424597) (lf 7084387492795500675124)) (node (node (lf 319525) (lf 7969786150348663422988) (lf 319525) (lf 319525)) (lf 1777753) (lf 98965107015732) (lf 100064014434358))) (node (node (node (lf 10000343173) (lf 117653516157000) (lf 10000343173) (lf 10000343173)) (node (lf 12282388643) (lf 7674737337554715590692) (lf 12282388643) (lf 12282388643)) (lf 132507192090855) (lf 7084369463003828371480)) (node (node (lf 1187977) (lf 6493920521460625080328) (lf 1187977) (lf 1187977)) (node (lf 5033730115) (lf 7969930296323065118788) (lf 5033730115) (lf 5033730115)) (lf 3244303) (lf 126450683117596)) (node (node (lf 102264984453258) (lf 8781505937789120135176) (lf 102264984453258) (lf 102264984453258)) (lf 13893198023) (lf 3457381) (lf 98964502806580)) (node (node (lf 58827831894059) (lf 7674755343157132083220) (lf 58827831894059) (lf 58827831894059)) (lf 69825498701911) (lf 1080963975187660854) (lf 8486466144289054965814))) (node (node (node (lf 1630343) (lf 6711672904) (lf 1630343) (lf 1630343)) (node (lf 34638307581975) (lf 8781442903887011250214) (lf 34638307581975) (lf 34638307581975)) (lf 132507124957392) (lf 864774699795087384)) (node (node (lf 1220629) (lf 8559964864919107715080) (lf 1220629) (lf 1220629)) (lf 56630687899719) (lf 3293467) (lf 7896026213243641315372)) (node (node (lf 6644080675) (lf 8191327221019652587528) (lf 6644080675) (lf 6644080675)) (lf 131955422773392) (lf 3187075) (lf 963869284760207412)) (node (node (lf 3020251149) (lf 7674593214670058078230) (lf 3020251149) (lf 3020251149)) (lf 61029942616135) (lf 9328951368) (lf 8855491097756464660534))) (node (node (node (lf 1663115) (lf 131949851967564) (lf 1663115) (lf 1663115)) (node (lf 1405158271735988248) (lf 8191246172719034187814) (lf 1405158271735988248) (lf 1405158271735988248)) (lf 8523800631) (lf 83569595285528)) (node (node (lf 30238650343447) (lf 8560027915313891016712) (lf 30238650343447) (lf 30238650343447)) (lf 57729796874311) (lf 3326271) (lf 1053936877918814252)) (node (node (lf 810742502000967812) (lf 8191020978444014092300) (lf 810742502000967812) (lf 810742502000967812)) (lf 52232641372183) (lf 83571944226840) (lf 8486340043499488362550)) (node (node (lf 7449600047) (lf 7674728322658879438870) (lf 7449600047) (lf 7449600047)) (lf 7047274569) (lf 126452897726560) (lf 105558217130048)))) (node (node (node (node (lf 1204363) (lf 8855401031261475225664) (lf 1204363) (lf 1204363)) (node (lf 1080961229026328720) (lf 8560036937906308562980) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 925741) (lf 774702705502683160)) (node (node (lf 1695879) (lf 6051162634893771505672) (lf 1695879) (lf 1695879)) (node (lf 106115691405495) (lf 7674728336952530599984) (lf 106115691405495) (lf 106115691405495)) (lf 3195139) (lf 1035933474257109020)) (node (node (lf 119307280507029) (lf 7453277314084833198088) (lf 119307280507029) (lf 119307280507029)) (lf 5436465227) (lf 3359063) (lf 864790090139303988)) (node (node (lf 319497) (lf 6272631656766815633428) (lf 319497) (lf 319497)) (lf 53332287348809) (lf 1053941278180196404) (lf 100062269636662))) (node (node (node (lf 11074117765) (lf 131948912148552) (lf 11074117765) (lf 11074117765)) (node (lf 3557187605) (lf 8560289139485441769508) (lf 3557187605) (lf 3557187605)) (lf 131407411994799) (lf 819738701776470040)) (node (node (lf 1712273) (lf 7674512142180183867400) (lf 1712273) (lf 1712273)) (node (lf 14161600707) (lf 8191327255104513048646) (lf 14161600707) (lf 14161600707)) (lf 3178773) (lf 7084360466799689891884)) (node (node (lf 6375596059) (lf 7969876220142187741192) (lf 6375596059) (lf 6375596059)) (lf 16040714439) (lf 3457383) (lf 1035926877187440692)) (node (node (lf 90068884532267569981440010) (lf 8191048005539336503318) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 193520556818520) (lf 105562176553024) (lf 100062269800502))) (node (node (node (lf 684626317392527492) (lf 8456536136) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 855784546461073558) (lf 7969849215037097885734) (lf 855784546461073558) (lf 855784546461073558)) (lf 811091) (lf 83569326751768)) (node (node (lf 46732801187861) (lf 7453178234893030866952) (lf 46732801187861) (lf 46732801187861)) (lf 98531217821732469624815622) (lf 3162411) (lf 8855256905078282829868)) (node (node (lf 12013838499) (lf 5534689831825006821388) (lf 12013838499) (lf 12013838499)) (lf 1761491) (lf 3383707) (lf 98964503003188)) (node (node (lf 97318390243469) (lf 8781397859094644441110) (lf 97318390243469) (lf 97318390243469)) (lf 108203214782563847118798918) (lf 9060728904) (lf 864793388674187322))) (node (node (node (lf 80999653353768227677749252) (lf 1053959967663112276) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 105015911276699) (lf 8560199068592405823526) (lf 105015911276699) (lf 105015911276699)) (lf 2023655) (lf 1080947480969609240)) (node (node (lf 84023517546408279848181766) (lf 7231871349203642138632) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (lf 44535120437257) (lf 3211591) (lf 1080958476085919788)) (node (node (lf 98967590576260) (lf 7231799293808627335180) (lf 98967590576260) (lf 98967590576260)) (lf 119311441748167) (lf 83571944439832) (lf 864791189650931766)) (node (node (lf 16040468655) (lf 8191291199919214952470) (lf 16040468655) (lf 16040468655)) (lf 16108036326) (lf 131950724382820) (lf 105559827742784))))))
set_option maxRecDepth 524288 in
private def p15457 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x10e40514b73805e07545b94b7584f20a9a513c1cf166502a60548a4d123e02a452680b7032e2cbc5134adf84162b7a5b9c24116e301fc07084c1095d02a60cd80a896db0954593403183aa00c25b3c44707fd02a650280a914892d6e014817c96730cc41aa4b378416110a2acc52308c107ae17c8a7105760b4a018c03102aa01fc59b81ba815307ac2ac898f03a602a45b880b7024e26ac09c80c5005e01fc25784ab0982131c26f81bb02aa285c01c8065164a27540898b31964e09a4070455f849e0aa22adc0bf029515660588b708aaf04e42a845558a5a0ef22a9c1cf02ed154606284d484bf097c23382668a9f139427a8296800307bc000454b864a2d9a1c9c0e7072513560f784d48a9301bc2ad4547809e2ce2193c3271661150e05e814e8a7f015c5b6452f86422d6a02ec04900b904c60358130810701a404141bb80da06ea099c06b026504d6035813485bf013c16f407f80d201fa185c06f06150b6e02782da85c7013c17142e1809e0b820c2c04d03090406025810081f7012c07d40fd809603f207fc04b01fd03e602580f8861301bc184408180d202020dfc06d037d0c36037830c837b01b40de405f80a6017a290c5550a4113062a984c08967155c25944fb8aae150a276c4fb09d914b6297852c8a4714bc291451b8a5e146a29ec5490a7d14262a485088a6f152429b449f8abe127a292c55f0a7913e627c8546878f14941e344f18a4a13c2006c559001911862a884608a63153c230449f8a9611821e3c531078d003624f800c969b09ec09e81ef052d2c9e063804b164d2d2602a8b4886b701d41ad418b80aa062a189c0770625064e02a8192831f01540c7418d80aa06320c8c0550321073603a81cc838b01d40e241c780ea071a0e4c07503912b2603a8ac8839701d40e542e980ae0ba2084c0530211043e029810e8223014c088406780a2019a043c071010d02160388084821b014c086410b80a6042a09bc073026d0bae02b82ea85db015c17642e780ae0b9a246c47f09192b8e15e8ae2958b015456240b1806a02c4286433584160cd25a3c8bd027222aa273c053168d12c61e7802a800301b413d81bf09ce149425884d5000201fa26ac06d027a09ec26a813080c3014c0908060969704f4026825716992cf601a8051167913560df8b4b09a92dc60d58902923f066c0cf891e96df094412989d495df00e4577405f806e017a267c557099d2b4601c8ad08973056c0bd408f8972023a5abc04d16ad2db6060833101452dae0608b698666028a031c01b002a018a030c1090026018202fc11d00bd1136226834e96bf07fc5af4b67809201bc25182dc8ab70ae42ad4b6589fe142e2ac850a96c701d40fc80a2965702f40a544fd811e2cac07d435189fa0d425b0c05503f6028a14dc2ad05352d7e05e80a296bb025c11142dd863e012415c82dc96b7012416ec2f905b92d6605980a2897b12f4047455b88060c32259c4b3011d15362ad854d08c1151622a822289eb151427a4b57818e04ec036827b04ae04c45a68b55898e134a591c00d011e2c8c24f4b538a4a139a5a8c17d02ba0792283c4f90a0d2d3e2288222896b12d40474b4d818e03e258dc05516352d2e2a284e4959f014401b8ace966f139c29284b0816b01c405a81df166d2d260fd818a8943014c2504b478192046c0844b1b83f62c6a5a2c1fd05552d0e26384e2897712ec0474b418a4614bc2b345158ab6145259fc475076e1272590c0b31641018605b806080cb04840324335866a028a599c0b11665137e2ab84de967b02c402f4b3b8072019259cc15907ba061226cc55309b112b62ac84ac966f00fc0424b3580a600d459a44e18ab2138259ac0b100c12cce03880350109128e283808f094612f225bc4b7011d14062a9850096630ae41bb82e2824f00dc0934acb80722b2a597c0390a192cb601b806496532ca404744c78aa6131a595c4c70aa612da594c4b9099203e2590c0711641130e2ab84c2964f04ec07c4b2580a2017a268c55909a12c8e2ac84b489b707f415782a6894303240844061824201820bfc4a109b505e60bc801502fd2c8601e8084963f02541554b1d80aa081c58dc15b03152c6602a820702b6063258bc0b9043d2c560b2816708dd2c4e0828264962311e416b8378961f08b41244b0d84e21b222aec483092112962ae84a50a4e0efa57ecafd077d2b96572802a96170e5c2484b0196020aa2584c3bf06ba14ac28b836a960f12041d68490960b00fc0bd4b0388ee1272580c0a107712bfe117824895fb14542ad85288a2f155428b4afb87fa2be623f848e891b0ff42464af786f2144c28fc55f0a3d086610c821101450d6e10181c486a70d4c04b835a95eb0e6c579c35d06d10b46009802705a1057e0af815d05112bc603a815d0406071a577c0510172017a032c05100c92bb604b814a824f014405b812700c12bae28184c98a8a1322574c22f048d2b9e04d809f00552b960af816108dd2b8e02b833705cd2b8605b812102912b7e1a080a295bb02dc090814a95b702dc028812d00c12b6606480e895af0ccc1ac4ad587fe2b4e23f849095a30144567c0b900c51436028806289fb13f42ab850c872703940b9802a87230e4c2328390959b015c15d82e89597014405d80629593058c0e245358ab614d2563c55f0ab92b160b182010325) (q (ReplayFast.packedGroup 6 0x133e18b831512d9131627c84e88987100c21944c180ea080c05144bf8186031c4b044b591b2100c46744b1809613f2257c3cb090e11ba031c0a1012e018c0c644ad81a2044215ec33d05d9089619b82bc843b089404a821c8957094c4ec44a986ba0e641b542d986ba0b62229c35d07320edc57e836a885f0e641e8c3b7094a2cfa1cac52d0acd0b661cc8b3f06d6145c2b140f188ce0922075c0f1002603aa16ac20305510af615e82e8859f0b3c00b82d48583120424842bf845e0a22159c35d0a2a0da2151c48907290a762448262852f14541db852907790a1e0e0840a85030704141427b838207be117828283d7085422d41d782ba071a0dfc529077d02360468b6f04aa29720dec20305020aaa0bbc07116b104c6009817681f304c409d80f8826304c44dd8143141904c60a0813d028a26fa07cc13f027a27b2071c4ad09fd03860258377064e2bac08040a987921022052c0a5154a0c0454e40a585e60bec550408d96de27a2045c097012a2cdc1e484408107094c07c408181aa08bc09b407f817200ee01d850c80f3032c09b404d82f205ec1188248806702ac019831b010500c605c8066805b0f44258400d85820afc2374001815202f4000811302950006054802d000200340268915014e264c0cc8030809b00b4000800d009a264c0558a97032e2b2c510404d815200b40068197006302d4510400d811a000401680a9001a237c0408987015628440cb8acb14050036054800d006200b40ac80010116049c49781d704f60944064811b09ce06fc085848904c21394116823509ea189c1388b4c806300b40ac80a900020294045804d01c60384018812115de01e406284d5032e28b2018c07f006202ac5588197159628b2070c159006a04c407084e3144e06ea071c92f0aa222f2018c15916ae00c203fc99916ae260203cc197134d01360ac807901c601fc455899900ca065c01c804c80ff02d459a807e81c705640eb81bd02b202d459981cf0376138c26380e2837b26640de898083af056449788cf037b09ec5a58b43037d00060468000836b0cfc1744155845a091a000c0a900022454016819715a228820a9c0c10a890006000808d833e00b2026c9890aae269a018c9810aae266a000c0a9000200360fe82af0981000605480bd005a02a40008a0b11be02044c3800d137a04845778030801b095c0a0800d024e2672006c1ed02b201b4026802f018603e426284cb099200340bf808f0566061418e82d907aa0ba45074081816a00c60cb8a02800300b4054808103da0564036804d00f200c4497827b027a155c0008b57037e22f40e788cf09c6139427084e709b213d425a824f030a2dd414e842f129e07fc10d403183da00c40468b2f145905260ff8451043d02360ac855716ae05240908aef024e269a03cc07903da056409c808d125e2d1c13d81bf09c6139426384f516962dd40de88ce811b023409389ae811b07b40ac827b027a06fc27184e5098e13d45a5814915c20ab40464149824e266a070c4c700ca0382098c15909aa2d5c06280651335023612882968103020401681ed02b201b4026808d125e22ac13d813d00e206fc27184e1098e12d45a5831d119e014c051408d805a07b40ac806d009a0144046899904f604f40df84e309c2131c25a8b4b063a260409080a3050e15b2046c1ed02b201b40268b33039e06ec270808c81c703845a58197138d03865b689e8811b00d4038805100ca028c18e84b5027a04ec4f44081805a02a40a781ed02b20ab41068081133209ec09e82510a9e06fa040c0b5166601fe0cb88f0805b02a45028a4502aa240c5b9898f0102038c0fe80a7005a02f4157814901c202340f88a8102a6129c25484cf095a01fc0da8131018e27540dec11b02a103860548a4502aa2dcc4c780e10101052615780bd140a240c07181fd014e00b44d580c501c202340f88a810292054e02e822308a2114c53f830514f50386502890301c6029c01680e1095212b40eb807e81c3038c05382af017a07f401681510436073c03f84af0956131c26f81bd04f20a8c1278b2713aa03840918a7c8293129c25484cf095a04c40da807e81c707f4053802d027226ac05e82af029204a408d8a7d13aa038425384c30abe2c9a070c05d035e0c0c11184d714fd02060aa8903148a29740f78b73131e029c2798031142e00b45028553094e0174255808100fe073c07089ab01c629ec09e804900d602a405e815301420c7410d808f09ea2dd20a9c0bd06a9038e02082ff03d629a2070c553097e03142ab80e101c6054c11e82c902ee011453444f3940a29145b9898f015204e44d580bd14ba13cc5ba814e89e7297409e827b03de13cc26884e1037e002409a4b75855a2d3412784e716dd2dce0aa89030152069405a8a16966311541ac455384f607bc26784df09a600240df44d384f604f409844c1854e0aa411a828882ab02a45c08a05131e02e4522812713560314017813902aa29740fe82af0446154c50b803900ca275409d84c109a62dd409844c1818a13042638b308aa7069c5b98a7f0156135e22a8a7a82ab04e401780c503de09ec09e85570262054c0aa84d309ae285c2608b53007203840de823d0aa52e0605480b9006a14320b0c40f08d605845bfc24902f92df607480f1019a091a5bdc3c9081d2de615a82da96ef) (ReplayFast.packedGroup 6 0x128c31342418a2a14a41e040f785ae29d2076c2f1123902764a68319115900162818501099212dc00280fa812704ec270408184820f4a00cc09d0722020400c826700ae0074007801b01da024c1d680f70b8a16942e085c3069a17642e683fd05a6171c0be858b0b960b3416b8a3281ef0e4400c80ed01260eb404e808104ce015c02a8051003a003c13882f70b5a16a42d5834d0b6e0ff42d885af05a60b5c16680f712710bde1c883ad013a0204245839704ce015402985d904ca16542c78591044e0d341ae85a107fa165c2cd83c30ab1024e04985690bb215aa049c1130ad2176404940ed84de027404080190722099c02b8055003a003c13685c50ade17041a683ad0b9a170c1fe85cb05a6171c16b8183124d027600c809d0b4e09b42df409d8bb20064356409384ea1692040c0190126020408981508103020400c8391013e027402a805313260aa42ef85a70b7e15c414983ad0772153a040c267091e17ec17b401984ce00644c9848f08fe17ec17b85a7133a020402a819f035e2a32040c05500a20c14484401984ce15fc040805500a2007400c800f05a615142c185730af615c407685770afa0b3447f85d907fa17c22c1c08102520e422c0c35d1621151613385450aa7106c2fa4545869a23c2040c08104ce0074007854505a617a22a2c0810afe0e441cb85710ba6173c1d68b090ba1020604e800f003602040cf85450b0216342ec8aff049a17540bd841b0bba08542a9454584ce015c02a82f905fe151453345818b9e037c2c0457b80ae015400e800f0ae20be417f82d301ef067c53340818afe0e442bd85710b9e0eb42c080df0b1a1764124808101ee024c02a8051001e236c09c8087114103de2d3809f00a6014412a80f68af715fc133805700aa014400e800f117215cc2c183fd0af60b4c2bb82cd127223fc0cd83dd123611444a148b987220eb445c809f00a2007400783b905a6250245cc267013e015c02882ef077225222f4c0570bd20be417f89b08bd3015c02888bb05de22e207bc3b911a903d607b80f51645151600e800f05a50c16029805111aa257412a854485ef015c02882f715820c144a442f785f20bdc4ae45838aea0d342be43918722099c02b805500a601442c1895714022a1c55f825505f215742d345d98906261a1c8c26700ae015402985830722176446f8a770bd2276a2ecc05300ae0e44028819f1292176417a85d08b17162c0b885c691bf015c02a805105ea0c0c480468b8d160e641d285d08d17174c1cd85ec8bf7027c24083b88be716b40c185f68be3263c2b545d980ae014c028895711aa0dd44a4426784ce015c02a805300a2160c1c885d912ae2354484894904aa0dd42ae85aa8bd30dd42e845d984ce160c24a809f012601540cf81ab150a2cc45294583813e0b041dc426784ce15fe08989988a8b0f6c2d842678bb2160c245839700aa014c00e800f0a8a0eb42ba857f0ae215cc23983bd0a4e2b1c24e828d04ce15ac2bb82d303060b3412989d08a8b17642c1809f00aa01441dc85e90a8a2a1448484550356294a2a2c5830bb2027c1dc85e90be2151422a89148be301440cf89528bd30f5404f809d0126015c02a835908862a1455e83dd158517662c185d90af60ff44c145d98b06122c04f809300aa01441d683b90be217641ac8953033e2a122ecc01d001e006c1fe85b10bb217a42fd82d3130e0b340be859b02e228d22f8c09f01260154029801d001e17c41ac83fd0bb217a42fd82d3059a29bc12a89f88be30154029868a8b0726641d6839713262be42c188df0b61160e04f83ad077226741cb848f08ce11c423f85f10be60b5c2fb85e9077a14a428a81290952160c12480df0b3517ce1cb85cf0ba60ef42948515025212a42c0824901be16322f8c09f077201542f985ed0be20ef42938ac709320f741eb8a8c933b015c02a805313f6095453b499b8aaa12724ccc093029515562aa85669327120c247498f830615ea4c4c1db0435261e02a8053045a09922b4c56904ea09cc2c545698ad209c42b749838afa106c2bb497f80ae01541fb82d714f1237e2d385ad0b56237c2d4494f85ae249e1668a66922b014448a83dd0336067c494491580ae01440cd819f123923c620d85d48ab311e42ac8b1091bf0d7458883bd117b147c29346ad8b7e09c42c6468b950a09544ff4545813e024c2a24677802a062a313c2b505e20b6a308cae705d1181e04b8095088917fe58a818a820304ec0638100822b012c0a184ba8187050406181150105046e08d810a8bfb105c20a88728bc7178c2fe861101ba1ab22fec0d901be19da2f1c62f0d16036c3a4458980aa063401080a2871f12241c7458780ee01d45bd456d8806295a2b1c2531429157e4f8825113bd155e03b807508c6103a2a9c2ab056115462a88983062a25fa2a8c317063227da2a7c9ed04aa29822a2c44f06b1147628e854488c3118428d83688a3b109428e45458b0e10842c4451d8846178a28bc4ed0a3913f60388075042a0792279c4f30836105430344f38bfa104c2ff44e9803e0424583811089cb08040b1818c89c707ec186416982d205ac237430d82b60632171c32505720b8c5b2830c89c3031c258449b88e6126a26fc33f05d9136622a835786620d5a26bc1f903b605740e244d589aa249c0cf8a5489ab06b40cd81ab1215))) (q (q (ReplayFast.packedGroup 6 0x1d4200844500fa038407a83db0b66181414a85ba81eb23e4201890c81c32444201893680fb0264010819300ee24bc467890307ae095c2d9407b8276031c15c832506ee038419382e309fe140c268850b099204d4099830901f606dc0dc807b00fa03d215fc07500e60afa0ecc8a311d2076448749a78c1e0264010818d034224024cecae915fe01040e1499787e22b8c204499588461af2312c41b0e1d1836312863d01be18324c2c4fd0a3925fe091826292fb18bc314c4210c51253e0228b5b05a523c61e4840a838707040e1817a8bff2b8c2e7425987e217fc12c846e919b062c0b282468bff081c2ff487591e60bec51b47e58462091a1a0c34116bd012e024804b009e233237dc35d08ea2cfc1db83990df51b6e579835d15ed1a2e41787e5052a1e12198c33105d90f661ec81ad034e068450943d987b2065c0d18a5487b328ac0cd8a1e87af0f6453883d715010f661ed83d9157117f6013811082db17f4387816d0db517f60b8816f0d79176e20185da8bf3082c22045f793c6231c17d89e08beb01b403589848be709444e045ed84a225f22f3ca430806299202ac25500a908060b182010315176605c81fb0445174e068810a8b5b05e425c8595845a01041244575819204322a9c20903210c7e18f834e88c321d401580e5049111361f98992820b08b4478810488730a8415841c98b5e10e420441c58a7a1592057c0af0899056e0ad818a817702ec0288b6882d707240e2816b08110ed623c846085470f24143405584a6296a00ec25304a2276a00dc0df06d9003e02b8055003616b41378575160e174c2f6800f08fe17dc2f985e705ae25fc345848b14e9003e00d85ad04de15d458385ed0aa6174c02b8055003a003c24783fd0bce0b4c2fb85f3129e17d200dc019076a015c02a8053003a003c00d85d9090616540be85f504ca05c42e9846d054617b42f382d3059a17f222cc21508b1154e2a985f8931f2c3c0be411b8192046a07ac04b01e9262e0258b2882c3076c0b04005809600124c3c213041a028a4c1c04305a203a24abc2330491254e08382648c6b0a4431a4355865e0d52478c15b0df112be11684ae8b7f10ec478845a890b12142df494992922a3c4cb81d5145125264a481d103b226524a4c98b03a6288a493c333077124860488099043524560fc81c8839702840e548f183f207fc20541cb812e086a0aec15d0395237e06881088263009409844f789f213da46ac21503d1232e20181ba917b042c1324105820a1be414e88bb840e063245cc20b0889226619e82e881270ddc049488192422a7c1798aa28edf0a443b7487b881e10ec0e24875846208cc0154389871221c61c0846e8ee708240c6458f868e0f021d5c48906c608e4237438f8b1e0eac3a24261871e122423682608c930a441498772874f0a3c32443a1874e0e823efc7df052a1dfa26ac4d5035e06b40d088fa819b0334067846e909f27dc46582f913e5213604a82a89083119c24847c385760baa3a0c1fd05511cae0ae8b048e03108c36146ff84a62c0a270c48508de0f2e1e584e0879b0f3401546c788461b1a37ec02902f51bee5a0837a8df3122458946e986c212ba33ec4150f85129621186e8893b129424e465b808212e22fdc5fb0826106420a86fe8c3709c430d42d9908a0b6442643ab873e1caa1d0c3ab10820e8432d43a98752212c1ce865e8ce7025c1dc43bf917a0efa1d4c39b075219f21d5c39f075619ca14bc3a5052e2bd2356c48f092a12041d746a788e6213a0e3c15d038d19761a5834d0e51186e13982690c6d071e0fc81c68c1f0fcc57c45fd94660ddc4e245fb8bf6107c20d86fc8bf722642118700879b121c1e6846e89330e941668368816710b42398498810b02cc04245f1802a2d222e1c3b709310f7e2418260878b0f1421683de8a5b14b4291851b08ea0d741db85c28bd3121c132451f8a3e094c1bd45df875a1204249442584e6186a20bc4170849177611a829f05091096212842308421bea212c6fd084a21c220bc417082a106437c4087807e021a2d7c32f0b5d1756197831287df0ff41f745d188421d022e7c47f07e1173628d853886b302fc1ac45cb86761102215c473085612622e3c1290929162e09484908183030411143ef88fe0fba1d3c3a70b15171604b814e8b870da41bc82ef077917062c7839b0ea116fe1b1846e8b6f032413245b181be037430745af8676116a2d5c27110550f7e16b83de8b530edc1df45a7859a2bd22d2c2e707e109061cc80df048212a22d0c3a5073221422cdc87b073e21122cbc39f10fd16461d283990ff5163e1d283990e59163610a82b08b170e941cc865c8a97220420a888284cf0cac13340e18286038209fc0ad0a9504d609f813489b3030426c40838282020a2a4c3250a91151e0f88546864f013c1934559808a15622c1c12d07210c160fd830485ef0f9417b457f84022b222beca9515260bcc48b420586820814051457b83f606422bbc025002605f216fc15b031d0ad615a82de8ae715cc2bb841d083621c22bbc5731132108443a4573882617f22b8c0b9044515be398884501be1a9a2b5c0df05b115a601b80c9023a03a22acc1db0a8b05740bd44e1879a00aa251c28905550e4605b8066860b0fa40c84151817a054217bc46308d22c540fd818c84cf01ac0278371027e) (ReplayFast.packedGroup 6 0x111c1a784cf0ab2043a029c05312be002444e808f027e07cc031408f8282018a044c1b3009e25c44b78009113a25cc17c800302ce25e40b4896505ee05fc5b084110bb625ea02ec1f90445013e001807716c2013a018c1f91311000e4b7805702ce25e4050803100ba01fc0a9822312f625cc223800312ca0bdc1f783d68007073c18e8009113a06644b181db12ce000c0ac808880bb013c018821502ce015c18e80a1013e026c4bc8009113a0f5c1f4897b011e25cc5b5832f12ee25c409080af030e0174157896712d607c42018497086a13dc060412184022c6c0f3408f8062002444e819512ee000c0e689668063002444e816912ca00c42d68b1a811306744bb84030111018e157896a80af018c4b2816712f2015c03f897b07ba25bc04784d912e5023e02b806312ca002444e808f03f2086c0ed810f8332258a047c0fd02ce25e402b807f12f6018c4b283dd12de0f541128971065201bc0fa8009113a259c0ac8403011e25b415d8acd05d622640e58977039e10340dd810f16a625d408a8120811f0ca417f82b716ce0c2a03fc45103fe088a02bc06312ca0f540b389790286111c2288455042208544bd897303ea0f744b780fd00fe0ab4004889d0092015c112833d12e225dc03782af12d6125c0a2808f097a13d427c829908660c9c13c8401122a259a0a1c16707aa0ffc4bc405780ae028c01182e880c70f540048063113902ee58a818c815f050c0a280ba80cb138c4b18185067e01940d4897880cb01940574185817a16220bfc20907d216220b3c009035e22720b2c1fd017a0abc10d40c183f611540c580c1049e0a6a0b1c96902a300242c34089867225c2032c089071625dc0b28167070a25d40b18029002a0ba44bd8967012e0cdc4b8841108060194087c3bb06062162044c02905d501fe191832d065225cc4b7897100ee14fa036c32303ee12da02ec0bd039a087a027c00901122272001c2f9065a000c0a2814312d6257c0fe82af009e0f5402e404f83fa0be4196804f00bb02f407e81510446048c223897506e20eec1a882e0809f0f744b2825d0af5000e19681f100da098400183dd0309000e03681f1065a098402780fd097605fc25e85070966129c17c852f00fe0b84001895f06de0174031811312ca11140874261809e03f425e85070966129c17c83d50a5e01fc170800312be0dbc02e81130216043c0d28963161e15da0cac1fb043e0ce40ca897105ba13fc28581cd0a92259a0e6c1db006106ee0f888ca832b0f54004889d02d20616031896482d300240cf889c800b001416d4121870e257a07ec0ad01f904661778b7881ff05a40e640fd80122272057c3ed031901fe1bb82e080cb143444e406389c600c60d28962801302dc004812d00cd002624a806312de002408c897b12d600c44b4807f03fe160c4b6897505e203f44b2825100ca01844af8375028203fc2668507056a189c18e80ae80cb014412f812100ca0044009834104c2042a07ec55d0609018e05b80fd12ca018c00b850c823300244bd80b7023200c44b4411984160abc5a7410187060ee207fc375023203fa07ec0b7165e161205dc95f04ba25aa031c3ed00c60ba2057c3d507b6110c22889788113067c4b240318062066c4b24031801225ec10483e9061a068c4b140098b762b744af800912d20e44089819512ca04b44ba832d016e00ec4b682f10c4e140c28084c90a2200c4127825312d6081c262403180a203f407f84bf0282050c039896b12ee081c05d80a312e60ce425880ae801316ec196807f12da160c4ba82f10c4e140c2828501099205fc2888031022602244b281f507ba09540c2800901f9022603f896d016e022412781ba811302dc08080ff12c202240a0814300e62d844b58977055e0ce419985d912e225cc223831e8b770dbc2dd83750b0625d22ddc95f016e048408580131649131633b850c837717c4286419d83e206ec2628430832b06544b1819d113a16d605b8b2e8b3f02dc2604587835622722c2c19712c5153e2a7893f05f22ada2a7c2ef05e625422a3c247161e143e02080e889e71a2c3f9828f0fa913a63e7882d051e1fc2268c4d10f060a543f144d185260a443ba438d8d160a4c1488776870b0e141bf846e87170e2c1c68b14874f0b8c1d3865685c70b8c32144c38986134434380dd0d09134606c80db0d85130e30e860b01be185a25ac4cf13690c6625889b7063225ca258c31b062a25c2226c5850bd6037c2cf430b862a0c7c201850f0a160c2a222c24f0a8d101602180ee863f0c5418f43d789ca138c0f3432783e2130a005c4b1000a002c16d4325864a287c0d788e6864b06940d3890a803b00742a743098c261abc06e868c85c718d431b42b988d6101425140d581aa04da145c4230dc50766149876e83ab1ec43f5828f102907463f787bd051e20820dcc4750d4d06de21086f2832704d4038413b8b0e13ca038c07100ea079a09ac011004205f203ec07d0046007c00880210c1e1842099c1d503a6268203ec1af00f903ee0ec80fb113e074445240fb83a60754475407d80fa00441f98adb092903c6078848e80fb113430789a707e601f424740e1896a231203ec46308ce0264010819300ea01cc251828b00fa03ec07085b481f701dc03a840e81c3180c30485bd07b60a5447e407d89d2026401081930136)) (q (ReplayFast.packedGroup 6 0x822041c937118222c448c88d9121a239409c8b568097012c034c19f0033006417f82f914cd006600c8a72809703e40258069012611840418443015609dc27784f109660454191894a8887110c128825505de279a041c57d11a2238449888bf0272020a230c8a7115a0bbc454409391422414055809288bb29042b68a4c8127230c46d89010126242207ac0f51205116648681f711f911164898943080624ea221c84f04a624aa21fc89f032e228221dc48f08ce04a41244435833a04ac12643218252093208ac2ef0642213c08a894088670e2c158441992aa25342018916881f2cb459d824c8803149428943f981ae2bfa1fac19907710fbe123824900822b621f0cb0707c22144423839910b10f861f085a10736222a1f0c5971105010e021824c87bf0d1c3a142e3884218ea032c2e300ca19ea15fc0d304910a6620a87d0844307f4110427d84fa0afa12dc25b05310ae610582b880f708b42a3406f80de01ea041c0c70105010e0218b7c821b15d44ab810c87b7106c3e743d788d6119c23682c30b960fc21e9c2cd0f310a9e04c82a6810f021c10d438d871a13ca06ac0d500f209221e6c24704920dde07e850e846308c41bb43cb810e078a1ddc22b000d0ea610c82b0819b033407443a788d606ca1d0c0df0ea1021e04381e484f316d409740c188b2030413c858c8727138c158436b8052005c0bd406380c602ea0b5c16b08190ace159856082cf078c0b381e48313062410f424386ba037c121836a86cf08b45878341048d0d861b0836687172c7c0a542dd882a1e42147c4210f15076616782c282fb10f421f80a2828705f43bd817d02861f720bec2dd051e07643cb4167807e05f20b1c2710e61053e04a814e822f058c08b809d82ce027418a831b11550e1e139826f0e090dde0a8824a840b1e4420d8794801f003c102400b801e002a062c00f0189081e007820684f3003c13c410f801e043a047c00f011d0dce00783ca86cf003c270413f801e04fa057c00f015d013e007804e86cb003c4c34357801e11821a8c00f098105de0078176869f003c56f4219801e08621a0c00f0725028e00780a28057003c015433f88421ca219ec4210cb10cbe19787fe862f105442841a983520c5a0dbc423036d0cde0d588fe866b108c360433388461b4a0d4c42303510cbe20d8802805b003c016432d86ee00ca195c0c90215059e0b388a6801f003c4cc4329845e0aaa00cc2f314d5003e00c800f06520edc30084210bc90ca658385ef08421782182c3050be6270a002c37700090c9e0cd88ea863f094c12889dc85fb0bf4531405580aa279c12889d2808b0114026431790ba106437a42bf840603fa0ccc0a1055501ce1e183f90331002e03980a2800f006c06f8242800b002c0038004854f0afc153430d86ea0dcc553409380d6024a183c22d04c503161b38365005500be01780c482c715440b18981063627f2110c0bd055e088213fc48316161a6c58386990d2e1a5413f869f15f61a841a6830d052e1a8a13fc483160e1a6434b84910d2a11e416b869d07f209fc16683c30a32066629b85090a7a0f4c183819907c10c36166869c84ff1a5c1d686950b4e1a62029c05306760a1a08cc893111a0edc44d40e383820792019c11901c600ca102c0750409035613f80d4861720ec43282cd10dd0c263c787c105ae1eca170c3c302e20b82182c2550ac50bf612a89ee85ef2bfc58782a485c7019430a80df0c6504ce0998002818b031409c8b7085c30fd41e942dd83b21fa216dc41b0e850ad616d841b053b0ad414e42db85b61c94139865485b709c413a8632857719ac20d866e856f0db428b81ba8487145c12142b584ea09c4317429d8e4609cc328429b89a213a207fc46708da03fa14cc0d3022109e605f833484c30e6c296425d88ea170a028c0510b3d0466190811883bb07743954101867a040210dc21503c5047608e84a080d301a42fa40938656024a104c47f0b49081e0208ae480bb01742a782fb05ea0bc449e405d80ba081c18082fd1289081e55983031271017602e8ab483ff081c0c841fb876e266a0fcc3f908fa0b5c1e1818307c105fe10a817f11a9079e2e88762839b0fdc0c18a7880bb017455d408381062d5426941cb87420ea44218675074621e20ddc22b0485015e11a829f00ae17720d9c26304ca081c05d41a9882a1bda0cec841048d04160828154832b2c3c0aa80e70971062e583864e830b0a4459f417f96a205e2087c02d081d041e087810682d30fa42a94167927a0c5c49d41638aa227d20acc00d05cd054600a802501d10516184814501b6037c31841458cf203643a54143851e0a5440241418122053a09fc22d095e0f32090c6490f01043e0d08324820f0c940cf819711ed03f6012801302f5030610a845c815f10ec5bb409f8b2a0552047c22d048e0a740ba81070055022611686f880cb019406d80dd0d1d019635880d90e99018e232846d04c501762a782ff128d015e24189930aba0f7c13182b105ee21c42e940538382103a027c20b0145002617183a705260a54322400382c602f40a88009113a25a40b389790006013c4b9816912ca07ec1f68064809f25a40b3897908aa0d5c001c16712f2000c598800312de015c004889d12e603f417c8321009e25c416e85010a2202244b3807516c62d844b2805300ba) (ReplayFast.packedGroup 6 0x2fc247407991e6065c482404b80022c1c2408afb009608b403d83ef06c606ca025c001160e012c10a851d15da0862025c001160e0ac41f5804b15f600042408b0707d62bb40bb855b01f20ac412383cd008201e40f581e5019a06f415c40f986520ac207ac4e712ae0422078c3e3070903b61e4848506c200aa070c319096a26ca06ac2cd052d032e33286590696197a026c04d0cfe0d2433440c19082092205fc0bd0291029620a8660813b2c641c94093907a045c331408d8122026410f40698032066c034891d11020bbc48d408380d2125a03cc21500bb052c05f860708b501361a3834d0cdd012e57f82aa808b240417888fe801b2b8c26f840880030004025840e8003012c02e804b001a00040268b0f15fe092423580450562156c2df82aa808b012c022800c809b012c006800102a201e42ad845b086e1dcc1d7804c80f308541bb406f92ba067c546404b8002003423e814700de04a424884630aae02bc2058409133a012a037c24915fe261423580af0812102c025c35509ae116a006c00d009601761d7819c809f173c12c8b490561012e23e800d801a012c02780008097012c00685c715fd013e1178aff008203a406581c3051101360e583508097003400083ff079211fc57f8491008204a4066400f87a61e7a006c00d001d00b6205840d00ee00b2007c495091e119c1248129075d003656a800d00020ffc1d783c90562051c0948b0f0332040408a400d8002135c1ff847f09220ebc05e800d02522b52006cb0f04922c6c235800d029210442ff83fe801b05d40b0840b07fe01dc21e836480030004027819c800b23d451d82f9147100060008b3b001e00140008320800b003c002800c801f013c000800f001a05d4027804b00020ff42ae8491021a0ac458c8467049203a401380cb05d60b4c2ad81eb00ba082c45c84a306760d440ee804d022e20d41ce8836809f00041d7404d867a1982025c001001a011610a83af001d002e576800b03e9003e12284908003000407880010b8d001627e80c0800310d423e804b035200341fe804b000a0f8400782b100f2013400b82eb007e2c3c259824904b601142368aff01aa26145788147010600641fa81990626013c037800081070ac406a85d5046501be0cf819b118e243c48e8929114a249446e83dd00dd01e6020812909720d42025c00d04120762007c005001a0ff4156823d042a114422a80b509c6084407e81d7001e2bfc1248b0f009a136c4c28467008a005c1d4849105d6048c09b81a9022600640f6804b06720384034809d0f45003e0068215000a0ff406b804102f6083401482eb001e21441eb8846801f1154094805c800b00341fe8083072e157424884b308ce092402080050562051c08d800f02f608342a28b21004200a41758079011a113c1a7804f0676024c0cd819f118e027412a878a8127024c5278a4914962734526831506ea20da046c08d014a066c0cf8138811b0234052c5d508b5024e0d588ff114224244828901118623e40e9832c811b03d40d5845c80f30e5c02e844f0baa05740cd8397014a03b4222400f85620a341cb849108ce092408d814701ae15741fe84fd068209f42d783cb061607ac26f800f082a01e442f82d910ad01e603c819b072e17dc18682550f6901e603c890505ea240203cc2fb060629ca002c3970922119c12480410aba12cc1fe8113042a114422a80b5055e05ec1068545023626141d481ef005201e4175805d05ba03841cb805d063a100c046833901f2007400284590125001600282530bda26e42af89d113a6029c0fb8266800b290c53281f10009100e2f382530abe100c4e54083801a0ff4041855d092212cc2338249008207640bd820d023600a4175841906a30d4448381ab14a110ee253890688331154157805d05ba0ece1d9825504a227aa1d9c4ab14bd076624884670492118c23283fd042a13f42c68341028e09f42d7830b03d6137c0ec43518336067c491430b88c6119459c81d884fb0854080c3510795020e245820901fa04040948aff04920134236801701060ac409b83f5033207d618983b282bb03d40d58a4905e6292a041c00d07fa0824094804d002e0bac01f804515fe05742458101130a12cc07e82ad047a114422a84db0752048c09b80830351038612a8251033e2322002c98d139e296c05380048107044c00c81ed00960ce403484450832027407080830616110c166842d0f6107b60f681f503e62a42070c0e1013a09543cf4209801a08542c681470252092413e80868033006410443d790c2114c42c400d801a2b5424a4321891e091623383cc801b0ebc0068320841b1bf4169400d859e10ec00685fa82032c3c11685ad023e0992006c00d02522bfa006c3ff096212cc0ba8173041a0f8c1f3800d020108ce1fa83b282030924119846d026e0402006c24501ca0032106c47f02520924235823307e21184158820d08820f5c57344b396362c7415844b182522c3a257c027002e03a2253ca6d05e629d21f5c09502950436086822d07dd071e0ed81c6801b0fac0068ae702b110d62da8434894306ac0d2819f1425125e47788f305de23b2104c209120911f61268129033911860cc85f885ff1084340410188fe0fc457181010765082647f82ef120104e648f89290806243a08acb1d009a147400b8199009e)))) (q (q (ReplayFast.packedGroup 6 0x1c032841b01d90196032811b083605ec0a8816500f505ee40f82710ea9059610485a68237061c2c840d58e5a09c43fd406588360192003c04d07aa00ac08d84830aba084c1cb899307e6044c1278165083605ec15680070eaa1cd413b82cd082a035413084ef041a0d142b384fb03ba2cfa003c1710332214c3f682cd0456001c35a4199884220fc0c5c3b7059a02040df41658836108443340ed904e09c43ae40938e8e09c4406407b8eda09c441940658e9a09c44094057875e01ec249402b800600ac10f805713260ff40474057800600ac10f804d02aa05cc0ba822d01da000420d84150d0609d4418402b8056015c2418491075e01940498275013b108438e40938056015c2418491075e18a4032c483091e0ff4248839704e609c4325818b0ca60b3417085390a3616c41b6402b8006120c02b8491091e0ff41f98397042a160c167806501261d1c397862d059a016c015409384e6024a032c2cf00ca0cfc10a80af059a00ac02d86288057246c0d1819b0056027447f40af88421ce2032c273067a16341468065059a020429485610782163c1a181eb084e19c424d866c80cb10843334057856a15741cb8057033209cc0b8841b0cf6199432382cd00ca0ada001c1650006120c057849083130b5c09fc5a7021701cc28c40af845a120c0ca813e8007000c0b2810b15f62c1c05784a504e21b1a057c0af051609c419a40af831209c421180af0d9d062621186e50dda1bc410c86e6830f09c41c741518e6a09c4401410b822a09c40e940fd845a054412580fd117a2c64085826282cb059411683cc82cb000c211816504ea09c430b4165884a1afa0a8c1510293052445d85b7117905261958262826711cc23a887c822f1a94425872f0fce06d44214063859a169c1b683a10d65012e36281f70d95000e2ae80030906051c091804b15f604bc031829f0117022c20b40af8d961b0436182190d89018e57d83a90142018a045c0af0812045c1aa857f08b6059412f404b8aba000c096800102f2264c1ff808b053e0abc01983e907ca15fc02540fb82e2074a045c55d0246051c12f81890561000e00080030116000c20a84230c41018e241806304bd022e13981d0810b26840d588b2805728940d588ec80072cac2ae858302f200cc2ae89930b06087c075836f00562bec02b808b02f213941188015004a00a404282d3005a113c00180eb01f6011e0d181a5116d000e0d48002806700cc250832711cd00ce0d18197034a23ea015cb2b009a0f242ae8483043e00ac11b8187029100ae075855d009a0f24119805713260ac4150835b11e210f41f382cf0056160c02340038006267c4d289a9134604cc0194047859e05e40bb804681f7130c0d280fa84670eac1d7423187d60632112c23912a5087e1d7855c84330b340fb41fb859a0e6c0fd4213846a0a7c4bf421190a61cd4431856b0d51083e1a681b2841b0acc12e42098a2a080e29485a883f70d741da41f7874a11cc16b83b70db507d61a3829683e31fa40da86aa810314d428a836906da117c04041ed81460d9421c408f891208b41238173161e12bc1f7808f019f2c641324087828e021a03dc22d090e0fbc03d85e9019e0f9423741dd83ee10c20ecc23b0509075e20d87da83ab070408641d38836108c36641d1882a079a0e6c4230d89046e20d811a8397108439f41bd83321d9420e873c836b08ac1214087842a021a0d9c47503f506a626184230bc5067621087428333108416d417b8842106c43b416b853e1632097c469074d02de088812e807702dc01d416183fa088a0aec1c9014504fe132811f161d0316062813e82930e2413241398792265a094c095041e080c1e54121831e0b7c3f240e985ae0732015c0e90055046e449842110d9045e057840a81d30314074403788461b7a005c00b006d045608a841f084620aa08ac6ef08361baa086c2a90505027e26f833108ad022e112809f0052022a03cc115021a01e208acaab12560bec556400b8016106c30f410d86020bc4496410185360b3406640f981420aa2045c3cf011503d60e88121052a19243f040f18f3210843d440e986220b0a066c1d501971f7c14882930ee102fe15d841d05fd0296165800e813f0ba40da8225014205aa049c4210cd1022e43d840880f324cc1798aae809f0fa420540378c46002e20f84230d01000600585b5001600041268247006e119c2358b07019901361ff89928097102c2fd40438c8200f620d863e804f106c3df400b8002002c0aa8b0f013e08b42448b07132603341f7826507ca0272005c04b000212042478027007a0ffc00082c107060dfc240848f160e03c417283e7045e0fac1c582b109ae02f4478800a807b0004240848f160e09345be801715da0ba41f68001049a2c1c5be803d008601341028353011601e2026c35300f2013402d826f087e013c47f819711d901e603c81a5033e2862045c26f0195013e18d800e804f0004240848f160e012c1a9804f096602fc1588aed07d6052c07a817705562bfc0208983019a03a4045802701fa0ffc151831300d2024c0528117082620fa05fc001160e02fc109814a817f0004240848f07fe12cc240848f160e0f3423580bf07e1013e0008481091e012c1ff824708d611b4583823115d212040278433049a2c1c5be801101f22bb41b240f98902) (q (ReplayFast.packedGroup 6 0xd40f78ae915fe010403281c3038d019600a8aff00a3049c1a84035854a00d401cc22f05aa053c08640318062001a01ac075109a03e402882a903fa143401a803903c2252403b827100c901de35f82690da101d600a82a903fa0d4200ac077002a06ac0d28075145101de569857a802b01dc569818f0322005404a850c80ef248c0d188f500eb2b4c16f4071871a033414d80f505ae01a61cd813e80cf019c00187a680cf01a40338001101901a6134874680cf000c13687a680cb000c13686bc80c708bc0864007845e001a02ec3b70aaa097202bc26904de18aa026c31f05f900fe01f80570002013401140578046000c20d804f84d21e42026c41b0e6100fe001820504da0cba011c023009a00fc39a404d90b6013411e8849160e0842011c0231006000439a804f0cc9013643180030f2a0a4c40180010099013e001826b0f2901361348734807f00044018023800609b43ca40218382085410d80e302ce15dc01f815f0762043a00dc01b0e5a000c134878c8037000c00087fb04da1e3200cc84d02c10016002887506060bd44774017834206bc47e401181422d72005cb3d00ce085c0f44007821a07f40f740038006050400340038002002c003809b013202440118011000604d44c98b0705a6175c28682e7002e2bec09d40178b120ffc0198455002d002e00380030af209d42e480010006001c2bc82730b31001e003800b045a006c374801901120d9c0ca40198032053200dc0070016041400384890016006c248804d011e001c244800b045a09941c080b300420dac103404d8016001c00d808f0cb60082003c04d000e006c243858a809b002c003848700ae006a010c1550015006e587800a800f002c00d8021161e001c0aa40218016006c2418b0f00c6055200dc48300350066000800a802f0064041400b80060084005829d09062bec5838491009e01941cb807700e1002e010800b009a0d7c244858d054208540018afb160e157405d80eb0bc62bb42ad8583059e01740bb81eb02fe0794203801701c20ba40348838809b0084005858d053e0a8410a848315f615741d78123010e051c09784e5014609940e480fe8043008458381bd04e602fa010c003015201c403a804f069a01941cf8483009a0f540498021076e11d40d9835d04c20a5c1de8413051a159c26e82c70a5214ac293825d0a2a1484224844b09520dec1bc80c301e60bcc265825f04c60604113849f078e055c0d8404d80ca01d4038804d012502a6005899307fe087c2b9814702fa07b418780a881671224112408b876e022a049c85f112a1ae4447876711120d34120404d809a21142b78452809b0edc1a6802d009a221435b82410ec102361db834d0099022e23a80b3038a0f12040c2610ace0612010c74904e2203a005c00b0042000c027c1630ffd0086005800300e2002c0278081004102161d280468103120c001807515f61244583839700ca01de03b82710ece1d24023876080ef20b4414880f008f0edc02340758b561d92038c75904e2208a027c0030016013a032c75304e22062027c447022a107c586404d877a0e5421540478b02148429585a8805b0e942cd40218016000c14e400b8aba120c005821300422bec58389930bf600b409c814702f9002e001802115f6002c13986c9083e1d92016c3c90afe013a010c179009a120c010855d0426051c091812f0115008600185e301d615745958583004100660cb801880570d1c4394021808e021200fc19b1551000e24180030042004404c8065003e08b40158afb09220634132811f131e092a00fc003013202440088021026a007c03b8afb0a1a063401980711241007e00181350132024400f801100ea00844c9850d00ee13f457d818d00661144016841680ef000c0c9800300ee0044048899307fe143409a801f011a00cc07783e9015203ec0428415089901960018091029500ae001899302760ffa014c17102de1b0200dc22d01fa2c3c0a4817302a9001e2418afb0922047c00d4003890612440018007005605541b38029161e039c0728483023e031400d40638036047c1ff8492803708b40678306800f00ac0018483000e2bec2488b07072e006c031809300ca1cbc13887fc80cb0b3403287510eb601ee2d382d708f2042a032c2cd04e2209440b82e10b9a169a031c48309220e5c5838afb02d608542c682a1028e048c051812f0392152c031872f02e2045a031c2cd00c6146429b8415112e0b840f3401b8906001c248839700562c1c0018afb00ca01ec00d80d506ba020439b871b0e6606e410183c30a9a105411381e7085e0a3414882810e31020613884210fed006e03d8065000e120c248839700562c1c57d801b010202be210873a81030b342d385190a2a080c3b582d708f201ca00dc2cd0906123c1f98491072e2c1c57d82710102206c17085390a36006c13f4081859a020429482710b4e146429b82e10b5220ba03dc065015e09c4210880680cb120c003848f07e612441cb802b160e000c57d816b042a163414682a1028e048c051812f0392019403d80ed0e6e0f4439640ed82e203b40f8885481db0f4418b407b83a20b342c6828d02e2020429483c1068607ac213807b082a1fd41dd86ba80f70b3404085610316126c20a889080cb0194099849d076e105443f4065884221a2003c02b160e) (ReplayFast.packedGroup 6 0x69c0d781ad143a24245688a52803f01bc5468ad1003d00ae0488099044500a6136872508361c8a011c1d70f9d00360898391006a008c089826f04e6000c02d8aed010e003401483590e260d3445f40298226000c137802900461ab402d800d07d60ff40c8802b116a08540cd88b68057016c011800304de044c00688b5032e05e445940298006044c03b4023822603aa006c60d00a21a4406e8688800b00340008005058200a43a9855d0b261244231846715a6008c0e64029805612540068001000a02c41f9849108c6119c56982c10aba021c1db803702f2031401d8335073e00a40c1899480532a1c50d82bd01ee00a201dc70f009e060c16b839f14ea0af454340378002064c01d81e701160282015c00d00020014248846308ce2b4c2ae85a30ece108c367802380760742006c0010582008c00280cd0019008e011803f001a02c4002808d0105008e002876708360036002800d00021d92006c001033a0016160802b00ca0014446842110d50016032802b01aa02c4032802b00460014114800d11360214449400d878607ea002c02b000a0194248846315a60b042ae87bb0f5e008c3e680bd07360b3420a8ab5001a1f5a015c49501620fcc160855d006e013c02982690055014e248823d08c6119c569855d0aae00ec11e81790aba014c134816c80a700dc0588ad305821574134804f0f6a1f3c02b87be806f124411e80b108c6119c56982c10aba00dc2ab803b02f2014c211817104d21b4c36b86e100af0b5c1db839f14720af451e4053884609a436c403b8b1a014c09482aa806f15740588037058209a401d84150fb100ee33e84150f7208643d64037882a09a43c94005800a0b042ae803b05a202dc11e840480571ed43e787bf01161f2a002c02b000a013c1608ad30f86157411e80b10922118c23380370b1a064c1c5814b0ab6014c30381ea806f08f401b80570f6900de11e82d704d205e40b6863f074628e2015c00500ca02c456982c10f86013c44682d7006e224c08c8abf0ce62b5c0158aba806f0b04446839f11250016032855d04d2001401b806504d2157400285b905821eec3ed82c5047a02c4039849108c6119c56982e102e214cc29d8ac709da06ec3bc80530fae10b412e87c4800b08f42ae803b000a163410a80750067253c019400595a6157401d823d02f20314019855d05821254134803b15a61f0c11e817902da1154002833280cb157413483db088e00fc032855d04d202c4046802680cb09a4160855d00c9011621d804506020bec53340bf873e083a058c0b115a6157405f842304d21f2205fc0b1047a01cc248846308ce2b4c160855d017e16cc3db87c90f821b740b880d70eee014c14c40d7837613ac28d84a90f5502fe13480b080a700840298287166e0a02058cad300021d840008ad3039502be158828d085e021a039c0730922119c06b824915a602fc057876908361d82057c0730922119c06b824915a602fc2ce84630ec2051420a81e708461b2c2c682150252051c0ae407380e6124423380d704920b0405780b104d21d1206ac8670842221a058c49108ce035c1248073015e036c56982c10aba060c134826f12fa019c06f838f0e92108c36180d501622b7413c88d481bf1d34046803e81b709a43a740c583fe0312057c0bf015e01cc248846701ae09241608757010e03661ae87370ece07e4200849881ab02dc0128577031e286c0d28906818f106c3b340af8922119c06b82490582031c05f80af0ea5033e3aa80cd88361d4a063c0bf0922119c06b8249010e0edc1cc835d00e612442388ad30aba031c1df837a818f03cc24e828d04ae12ac062c57b056102fe13480738922119c06b824908e22b4c160855d00e61c2c38887050e1e0b5c05f870880e7157407882c10aba01cc3cd84210f6901ce248847115a6157403987c908421e82039c07301870a3c027407381be1a4c1cd82d706ba0f0c1668073047e14c205fc39b059a04fa05ec7d305ae1eea05dc27508361e0a05ac41b0ca102ce059826f04ea1e1a059c64104da1952056c0ad0336067c46340ad918606ac4e640ab89ae26740e340a98152246c0cf8a488153066c19b40a38f3a10843df408d873e0232050c415009d026e000897c812b0b240fa4017802e24d40cf8a62809f023c0278730811f000c3c8800104da1ffa027c003009d0226117827b02520752043c75f0e5e02243ad8473011e18b458380870eb1002e59d800a81270b7c562821a811f000c137870c8113020c57d875c810f019c16687510b820622041c41b0eb101fe5978ae880ef186c13a826f0e050176214805c80eb080458e81e280e3108c370406d800609d43c4406b8f0a07dc3c0406588361ed2028c0db01b21c2201ac003070d005601a801514be01d4028819715a228ba024c065006a0054024812700ea139c1d9806b0f0e106c14d406b8f120b0424680f5028611d4080807080a3297c0cd8a98809300540288acf04ea019401a801500ea002407284e7026e01240368907035e01ac544406d8342067c4ac806b829e054a024c0bd0092065c0d0819f11ea238c4ac80b500fe01dc4574049817a09b413a8a83120e281c4ec80ad009206bc035813d164e2a24263807f00da2a2a03bc13d00d609b413a81f3033e256c46989510646031c055898a80eb297c0cf893280cb))) (q (q (ReplayFast.packedGroup 6 0x92c4be81030022004c39387170e420a5400a401381920024069824b001a09bc005897d02460012008c0d103b1002606480d3002600945bf4007801e003400381a10336065c12880090022006400b8ad11535006600780070342065c00682510012004412a819b0006006426a89e5023a006c15f81308037006400381a10336003412a89e5000604242ef81108033003c004822080230f640838a3103fa2c5a004c00d000e095412881970342003c137800b000600241ec8107146227240fe811d0ae209344be812500090026006800704aa066c0d080030012076c26a806113c90026006800704aa0944137826d00160024008897d0bbe1c9c3908015810e1bec38f401180120034003825503360684001801100620bdc26a811d13c90046006800704a2066c0d08003009a005c54d811d15de0924092846709250026000800d000e09540cf819b034200244f28ad111ad0026001800900c21352004c009001a09bc005897d0006123c2ef8b4508ce12b41444009801a001c12881a1000601340308016800f0034137800b0006002402c81af064a1354008804d09ce26b400381cf03be2644053802f00362822003c00900b20c940bc8001000d0046003800900b20abc26a40078012016426a80030e82002402c832509aa003c10e802b035e0034137800b009a005c003897d0012016400b800d035e013426a800f00220874015832504de09b400585df000e1c841dc80870e4e0edc5464009801a09bc136800b000600244858015003225f42ef87270e42021c1db8a8d160201340928a8907321c7a00dc8df0bbe12b200cc0091216000c03080150012242c0068003009a0a94426807e802b0004004890b001a09bc005802d12f9002600c800f001a09b40058015001200540d3800d0006006c57483d9054a02e4182805f0499006e00a800f001a09b459d85df007e2cbc1fd8673103e20cc41383b7003d0066006832509aa006400b82531186005403e800f001a09bc136800b043a001c004c72507f61c6a003c1db000605cc0ba80070012177c2fe835680331354007800300320056007800b15f200fc00083f707f61da2007c0210002003c006826d04de1944210864c801f008400d8467001e12540118afb00361204007809f004200dc00180150242135200ac021001a09b4001857b020e009c0188015002e00d40a14031854a21340184035800615ec010800d002a005c07a838d006a032a007c01b09160084001846709020924024800f15f600341368121048e00e45978569012e213433982ed003a01541b8880b074a205a01cc0210036000c57d812109161204007800d00721714176803a8073000c01c82a480770b3c022825100f1003e00d848b0042119c240800d04da000c3fc87fd0b22003a01bc021011e0034136801b090200da00dc021001a09b424883ad0036023c01bc80f103220b441180951011006e24883ad072e2bec006826d00362094417881b102220041db826108ee0d742d385670a26147c581401b89220eb4010800d04da00dc20a881d0076003413680211016006c166818315f6000c21186e70112048416782a514b100ee001828d01ea26740f74037801a11ec248839704da00dc40a87f900ce07e416b83b70a8214f429185650dfe0df201bc00d04da10843fb803583f210042d34021801a002c1368021006702743914021801a09bc005897d15f62c1c0438021006600d401b8423036e012c36140378ed61d5c06c874e806b002c006826f12fa2c1c043803300420cd416687008067013c3b387490ea6025439e4021801a09bc005897d160e000c27e858d042a04a4155802103ce10543b38749015e1d4a016c12d0009009e402882f01d22082011c12b0491003600680030185005657480ab03dd003e0248248801b000c005800d0e2a000c00687c7000201b432187b1074a008c3ed8afb0faa1f3c58382cd00f61ef2006c023000600cc00687c500ce2bec3e084730f7e2c1c16687b3061201a2006c033001a008c001800f0f0e1dfc3c18afb059a2c1c035400f804e00cc00680230006003c3d787cd074a00b43dd83ad00922bfc3bc82910029003e0018afb160e003c3e487b70f5600b61cf8164801f2c1c001800f005a1ea402387b4801f10843cc879b001e07da019c00d000600cc13a82e30c7d00ce001803a804f002c001870f08421c1a006c00b0046000c0008005001a021c4be8713075a2bec38587090e22086438740238046000400580328047002c01180030176000c01e4023960e111c0018023004e000c01983db0006106c3c187b50f52020422983f90ee900ce00186248047000401a400b80a209a40018023001600dc3e78797006601c201bc2690006030c01b800b160e008c57d82690006010c3da87a9010a1f22021c03700a2002c583802315f609a400180330086108c36e40438006108c36b80850da900ce57d800500060854049812d059e0294054400b80462bec028826904e608f400186390c7e18f416684230c320854049800b006602a2011c26904e6000c02182690006008c01b8b07007e09a400180530f9a1ed43d4834d012a003c14b4053806e2c1c01f82690006106c3dd87af012a1e92028c00304d209c401dc78308421df201bc2690006028a01ac6250e25007e01a81a1032e007c51f4035951a) (ReplayFast.packedGroup 3 0x2ca003c0110012000c15280f9001e001c10585f9133a018a003c007002200241538003054a2ba457f804101ca0dcc11780f908fe173c237835f02b1002600b800d04da002c01980150182005c0938008802b005c2c180098a86002400680ad04aa094c00a4017801a09bc005801700372c1c04d401780160004043800f007e005c3b6874d0eaa006604a8742802f00340058001001e021c01f8009069a033c00980bf076e0944129801d124e275a009c00b018d001e003800f07fd002600480030026042200ac8fd0356291a009c009160e000c0884011801e002c014800c801303cc006826f04da002c06980c90012)) (q (ReplayFast.packedGroup 2 0x1d3400d87550032021a002c00b018e003c01f8011001a09bc0058003000e0804043834d000a006c57c8397019e05a402e88f103cd001e006826f0016001c00d800b002a021c007800700120a340028397002e033c0d980130ed9005e007800b007e19741ef40158002001e007800d04de09b40018007016a) (ReplayFast.packedGroup 1 0xa00040a78005000e000c0ad88cc800b00440018007018a0044006826f0016003c01f80050eda)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15457 : (runProg 6 (evenMask 217) (s15457,get4 s15457 0) p15457).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H4 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h20 h28 h46 h54 h64 h79 h80 h94 h100 h109 h114 h124 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u84 := (R u20 Z970 20)
  have u92 := (R u28 Z1394 28)
  have u45 := (R u109 Z2295 109)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have u110 := (R (R u126 (R (R (R (R Z3210 u94 94) u118 118) u122 122) u125 125) 126) u128 128)
  have u112 := (R u126 (R u110 (R u109 Z2377 109) 110) 126)
  have u106 := (R u126 (R u110 (R u109 Z2380 109) 110) 126)
  have u102 := (R u126 (R u110 (R u109 Z2382 109) 110) 126)
  have u78 := (R u126 (R u110 (R u109 Z2384 109) 110) 126)
  have good : Claims4 f s15457 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5593 u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z1167 71),Z7287,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2719,(R (R Z4690 u114 114) u127 127)⟩,⟨⟨Z269,(R (R (R Z5768 u106 106) u112 112) u114 114),Z269,Z269⟩,⟨Z1487,Z7622,Z1487,Z1487⟩,(R u124 (R u121 Z3047 121) 124),(R Z4891 u114 114)⟩,⟨⟨Z519,Z6811,Z519,Z519⟩,Z1833,Z3645,Z5307⟩,⟨⟨Z917,Z6911,Z917,Z917⟩,Z2219,(R (R Z4074 u78 78) u100 100),Z5434⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5624 u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1232,Z7506,Z1232,Z1232⟩,(R u62 (R u54 Z2789 54) 62),Z4780⟩,⟨⟨(R u71 Z332 71),Z6718,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1584,Z7708,Z1584,Z1584⟩,Z3326,(R Z4988 u78 78)⟩,⟨⟨(R u80 Z577 80),Z6834,(R u80 Z577 80),(R u80 Z577 80)⟩,(R u7 Z1984 7),Z3719,Z5343⟩,⟨⟨(R u28 (R u20 Z979 20) 28),Z7084,(R u28 (R u20 Z979 20) 28),(R u28 (R u20 Z979 20) 28)⟩,Z2249,Z4302,(R Z5459 u102 102)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5663 u100 100) u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u28 Z1302 28),Z7567,(R u28 Z1302 28),(R u28 Z1302 28)⟩,(R Z2875 u127 127),Z4810⟩,⟨⟨(R u71 Z370 71),Z6747,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u65 Z1701 65),Z7830,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z3415,(R Z5196 u100 100)⟩,⟨⟨(R u7 Z722 7),Z6860,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u71 Z2023 71),Z3791,(R Z5369 u102 102)⟩,⟨⟨Z1058,Z7202,Z1058,Z1058⟩,(R (R (R Z2480 u16 16) u46 46) u64 64),(R Z4430 u106 106),(R Z5489 u112 112)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R Z5704 u100 100) u127 127),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R Z1389 u92 92),Z7602,(R Z1389 u92 92),(R Z1389 u92 92)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z4843 u100 100) u114 114)⟩,⟨⟨Z461,Z6774,Z461,Z461⟩,Z1790,Z3519,(R Z5221 u127 127)⟩,⟨⟨(R u65 Z847 65),Z6885,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u121 Z2123 121),Z3882,(R Z5403 u114 114)⟩,⟨⟨(R Z1123 u94 94),Z7241,(R Z1123 u94 94),(R Z1123 u94 94)⟩,Z2637,(R Z4518 u102 102),Z5512⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5602 u102 102) u114 114),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z1174 71),Z7330,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R (R Z2766 u118 118) u125 125),(R Z4720 u127 127)⟩,⟨⟨(R u7 Z304 7),(R (R (R Z5778 u106 106) u114 114) u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1498 u94 94) u125 125),Z7628,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R u121 Z3060 121),(R Z4937 u78 78)⟩,⟨⟨(R Z540 u79 79),Z6815,(R Z540 u79 79),(R Z540 u79 79)⟩,(R Z1893 u45 45),Z3656,(R Z5317 u106 106)⟩,⟨⟨Z961,Z6953,Z961,Z961⟩,Z2225,(R Z4232 u114 114),(R Z5442 u127 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5638 u114 114),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u57 Z1239 57),Z7518,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2827,(R Z4788 u102 102)⟩,⟨⟨(R u7 Z337 7),Z6724,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1604 u79 79) u127 127),Z7730,(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,Z3352,(R (R Z4999 u78 78) u100 100)⟩,⟨⟨(R u80 Z585 80),Z6838,(R u80 Z585 80),(R u80 Z585 80)⟩,(R u7 Z1993 7),Z3759,(R (R Z5352 u100 100) u102 102)⟩,⟨⟨(R u20 Z986 20),Z7090,(R u20 Z986 20),(R u20 Z986 20)⟩,Z2257,(R Z4330 u106 106),(R (R Z5467 u106 106) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5669 u100 100) u106 106),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z7580,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,(R u54 Z2879 54),(R Z4825 u127 127)⟩,⟨⟨(R u65 Z415 65),Z6755,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1723,Z3427,(R Z5202 u114 114)⟩,⟨⟨(R u80 (R (R Z805 u78 78) u79 79) 80),Z6866,(R u80 (R (R Z805 u78 78) u79 79) 80),(R u80 (R (R Z805 u78 78) u79 79) 80)⟩,Z2042,Z3830,(R (R Z5376 u106 106) u114 114)⟩,⟨⟨Z1073,Z7213,Z1073,Z1073⟩,(R u121 Z2544 121),(R Z4448 u114 114),(R Z5494 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z5716 u102 102) u106 106) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u28 (R u20 Z1396 20) 28),Z7606,(R u28 (R u20 Z1396 20) 28),(R u28 (R u20 Z1396 20) 28)⟩,(R u121 Z2961 121),(R (R Z4852 u102 102) u112 112)⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z6794,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,(R Z1814 u100 100),Z3525,(R Z5240 u112 112)⟩,⟨⟨(R u65 Z854 65),Z6890,(R u65 Z854 65),(R u65 Z854 65)⟩,(R (R Z2157 u46 46) u58 58),Z3986,Z5409⟩,⟨⟨(R (R Z1128 u94 94) u118 118),Z7259,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,Z2646,(R Z4570 u106 106),(R (R Z5531 u100 100) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5612 u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1217,Z7383,Z1217,Z1217⟩,(R Z2771 u125 125),(R (R Z4745 u78 78) u114 114)⟩,⟨⟨(R u71 Z318 71),Z5807,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1557,Z7659,Z1557,Z1557⟩,(R (R u124 (R (R Z3120 u92 92) u122 122) 124) u128 128),(R (R Z4956 u78 78) u106 106)⟩,⟨⟨(R Z545 u79 79),Z6820,(R Z545 u79 79),(R Z545 u79 79)⟩,(R u109 Z1914 109),Z3691,Z5322⟩,⟨⟨(R Z968 u84 84),Z6969,(R Z968 u84 84),(R Z968 u84 84)⟩,Z2237,Z4278,(R (R Z5448 u100 100) u114 114)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5647,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u121 Z1270 121),Z7537,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2848,Z4794⟩,⟨⟨(R u71 Z361 71),Z6730,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z7782,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,Z3378,(R (R Z5018 u78 78) u106 106)⟩,⟨⟨Z620,Z6851,Z620,Z620⟩,(R u71 Z2010 71),Z3773,(R (R Z5357 u100 100) u114 114)⟩,⟨⟨(R u20 Z993 20),Z7145,(R u20 Z993 20),(R u20 Z993 20)⟩,(R u110 (R u109 Z2330 109) 110),Z4350,(R (R Z5472 u106 106) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5676 u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u28 Z1346 28),Z7584,(R u28 Z1346 28),(R u28 Z1346 28)⟩,Z2911,(R Z4832 u114 114)⟩,⟨⟨(R u65 Z424 65),Z6759,(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R (R Z1760 u100 100) u102 102) u106 106),Z3443,Z5209⟩,⟨⟨(R (R u80 (R Z809 u79 79) 80) u112 112),Z6874,(R (R u80 (R Z809 u79 79) 80) u112 112),(R (R u80 (R Z809 u79 79) 80) u112 112)⟩,Z2055,Z3840,(R Z5383 u112 112)⟩,⟨⟨Z1077,Z7219,Z1077,Z1077⟩,(R u121 Z2551 121),(R Z4478 u100 100),Z5499⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5739 u102 102) u114 114),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u28 (R u20 Z1405 20) 28),Z7612,(R u28 (R u20 Z1405 20) 28),(R u28 (R u20 Z1405 20) 28)⟩,Z3018,(R (R Z4858 u102 102) u127 127)⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z6800,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,Z1820,Z3586,(R Z5246 u127 127)⟩,⟨⟨(R u20 Z879 20),Z6895,(R u20 Z879 20),(R u20 Z879 20)⟩,Z2194,(R Z4002 u100 100),(R Z5421 u106 106)⟩,⟨⟨(R u7 Z1145 7),Z7264,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2665,Z4602,(R (R Z5576 u114 114) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5619 u114 114),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1228,Z7496,Z1228,Z1228⟩,(R u62 (R u54 Z2781 54) 62),Z4769⟩,⟨⟨(R u71 Z325 71),(R Z5857 u114 114),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1577,Z7701,Z1577,Z1577⟩,(R (R Z3232 u61 61) u64 64),(R Z4982 u78 78)⟩,⟨⟨(R u28 Z556 28),Z6828,(R u28 Z556 28),(R u28 Z556 28)⟩,Z1931,Z3712,(R Z5328 u100 100)⟩,⟨⟨(R u20 Z973 20),Z7003,(R u20 Z973 20),(R u20 Z973 20)⟩,Z2243,(R Z4292 u114 114),(R (R Z5454 u102 102) u106 106)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z5657 u100 100) u102 102) u114 114),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u121 Z1277 121),Z7548,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2854,(R Z4801 u100 100)⟩,⟨⟨(R u71 Z366 71),Z6740,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u1 Z1672 1),Z7822,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z3386,(R (R (R Z5046 u78 78) u114 114) u127 127)⟩,⟨⟨Z657,Z6856,Z657,Z657⟩,(R u71 Z2018 71),Z3782,(R (R Z5363 u102 102) u106 106)⟩,⟨⟨Z1041,Z7175,Z1041,Z1041⟩,(R (R (R Z2452 u79 79) u112 112) u127 127),Z4360,Z5477⟩⟩,⟨⟨⟨Z141,(R (R Z5689 u100 100) u112 112),Z141,Z141⟩,⟨Z1378,Z7597,Z1378,Z1378⟩,(R (R Z2926 u118 118) u128 128),(R (R Z4838 u100 100) u102 102)⟩,⟨⟨Z452,Z6763,Z452,Z452⟩,Z1777,Z3501,(R Z5215 u112 112)⟩,⟨⟨(R u1 Z823 1),Z6879,(R u1 Z823 1),(R u1 Z823 1)⟩,(R (R Z2081 u100 100) u112 112),Z3868,(R (R Z5397 u112 112) u114 114)⟩,⟨⟨Z1088,Z7223,Z1088,Z1088⟩,Z2620,(R Z4494 u100 100),(R Z5505 u127 127)⟩⟩,⟨⟨⟨Z247,(R (R Z5754 u106 106) u112 112),Z247,Z247⟩,⟨Z1447,Z7616,Z1447,Z1447⟩,(R u57 Z3032 57),(R Z4863 u106 106)⟩,⟨⟨Z514,Z6806,Z514,Z514⟩,Z1825,Z3613,(R (R Z5262 u102 102) u114 114)⟩,⟨⟨(R (R Z912 u84 84) u114 114),Z6899,(R (R Z912 u84 84) u114 114),(R (R Z912 u84 84) u114 114)⟩,Z2210,(R Z4028 u114 114),Z5428⟩,⟨⟨(R u71 Z1158 71),Z7269,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u20 Z2682 20),(R Z4662 u112 112),(R (R Z5588 u100 100) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5595 u100 100),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z1169 71),Z7314,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2735,Z4696⟩,⟨⟨Z270,(R (R Z5770 u106 106) u112 112),Z270,Z270⟩,⟨(R (R Z1495 u94 94) u125 125),Z7623,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R u124 (R u121 Z3048 121) 124),Z4898⟩,⟨⟨Z523,Z6812,Z523,Z523⟩,Z1836,Z3647,Z5314⟩,⟨⟨(R u20 Z926 20),Z6912,(R u20 Z926 20),(R u20 Z926 20)⟩,Z2220,(R Z4102 u78 78),(R Z5437 u114 114)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5632 u112 112) u114 114),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1233 u84 84),Z7508,(R Z1233 u84 84),(R Z1233 u84 84)⟩,(R u62 (R u54 Z2790 54) 62),Z4781⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z6719,(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R Z1600 u79 79),Z7713,(R Z1600 u79 79),(R Z1600 u79 79)⟩,Z3328,(R (R Z4990 u78 78) u127 127)⟩,⟨⟨(R u80 Z579 80),Z6835,(R u80 Z579 80),(R u80 Z579 80)⟩,(R u7 Z1987 7),Z3722,(R Z5346 u114 114)⟩,⟨⟨(R u28 (R u20 Z981 20) 28),Z7087,(R u28 (R u20 Z981 20) 28),(R u28 (R u20 Z981 20) 28)⟩,Z2251,(R Z4312 u127 127),(R Z5460 u102 102)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5665 u100 100) u106 106) u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1313 u30 30) u58 58),Z7569,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,(R Z2876 u127 127),(R Z4812 u127 127)⟩,⟨⟨(R u1 Z389 1),Z6751,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1706,Z7847,Z1706,Z1706⟩,Z3422,(R Z5198 u106 106)⟩,⟨⟨(R u7 Z723 7),Z6862,(R u7 Z723 7),(R u7 Z723 7)⟩,Z2030,Z3818,(R Z5370 u102 102)⟩,⟨⟨Z1067,Z7206,Z1067,Z1067⟩,(R u57 Z2509 57),Z4434,(R Z5490 u112 112)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z5706 u100 100) u127 127),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R Z1390 u92 92),Z7603,(R Z1390 u92 92),(R Z1390 u92 92)⟩,(R u121 Z2955 121),(R Z4845 u100 100)⟩,⟨⟨Z462,Z6775,Z462,Z462⟩,Z1791,Z3521,(R Z5235 u100 100)⟩,⟨⟨(R u65 Z849 65),Z6887,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u121 Z2125 121),Z3883,(R Z5404 u114 114)⟩,⟨⟨(R (R Z1124 u94 94) u118 118),Z7244,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,Z2642,(R (R Z4532 u102 102) u114 114),(R Z5515 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5608 u106 106),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z1175 71),Z7364,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R (R Z2767 u118 118) u125 125),(R Z4734 u78 78)⟩,⟨⟨(R u7 Z305 7),(R Z5798 u112 112),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1499 u125 125),Z7629,(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R u124 Z3105 124),(R (R Z4946 u78 78) u114 114)⟩,⟨⟨(R Z541 u79 79),Z6816,(R Z541 u79 79),(R Z541 u79 79)⟩,Z1894,Z3663,Z5318⟩,⟨⟨(R Z964 u84 84),Z6955,(R Z964 u84 84),(R Z964 u84 84)⟩,Z2226,Z4262,(R (R Z5443 u100 100) u102 102)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5640 u114 114),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u57 Z1242 57),Z7520,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2830,Z4790⟩,⟨⟨(R u7 Z338 7),Z6725,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1605 u79 79) u127 127),Z7769,(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,Z3372,(R (R (R Z5001 u78 78) u100 100) u127 127)⟩,⟨⟨Z587,Z6848,Z587,Z587⟩,(R u7 Z1995 7),Z3760,(R (R Z5353 u100 100) u106 106)⟩,⟨⟨(R u28 (R u20 Z987 20) 28),Z7101,(R u28 (R u20 Z987 20) 28),(R u28 (R u20 Z987 20) 28)⟩,Z2260,Z4334,(R Z5468 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5673 u100 100) u112 112),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1339 u94 94) u122 122),Z7581,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,(R u54 Z2882 54),(R Z4826 u100 100)⟩,⟨⟨(R u65 Z418 65),Z6756,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1724,Z3428,Z5203⟩,⟨⟨(R (R u80 (R (R Z806 u78 78) u79 79) 80) u112 112),Z6868,(R (R u80 (R (R Z806 u78 78) u79 79) 80) u112 112),(R (R u80 (R (R Z806 u78 78) u79 79) 80) u112 112)⟩,Z2044,Z3833,(R Z5377 u106 106)⟩,⟨⟨Z1074,Z7215,Z1074,Z1074⟩,(R u121 Z2547 121),Z4450,(R Z5495 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5722 u102 102),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u28 Z1397 28),Z7607,(R u28 Z1397 28),(R u28 Z1397 28)⟩,(R u121 Z2962 121),(R (R Z4853 u102 102) u114 114)⟩,⟨⟨(R (R Z489 u78 78) u106 106),Z6795,(R (R Z489 u78 78) u106 106),(R (R Z489 u78 78) u106 106)⟩,(R Z1815 u100 100),Z3569,(R Z5241 u114 114)⟩,⟨⟨(R u65 Z856 65),Z6892,(R u65 Z856 65),(R u65 Z856 65)⟩,(R (R Z2159 u46 46) u58 58),Z3990,(R Z5411 u127 127)⟩,⟨⟨(R u7 Z1132 7),Z7261,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2647,(R Z4576 u106 106),(R (R Z5550 u106 106) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5614 u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1222,Z7490,Z1222,Z1222⟩,(R u62 (R u54 Z2774 54) 62),(R Z4746 u78 78)⟩,⟨⟨(R u71 Z319 71),(R (R Z5840 u112 112) u114 114),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1560,Z7662,Z1560,Z1560⟩,(R u124 (R (R Z3121 u92 92) u122 122) 124),(R (R Z4960 u78 78) u114 114)⟩,⟨⟨Z546,Z6821,Z546,Z546⟩,(R Z1920 u102 102),Z3707,Z5324⟩,⟨⟨Z969,Z6976,Z969,Z969⟩,Z2240,Z4280,(R Z5450 u100 100)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5651 u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u121 Z1271 121),Z7539,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2849,Z4796⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z6734,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1659,Z7798,Z1659,Z1659⟩,Z3382,(R (R Z5022 u78 78) u112 112)⟩,⟨⟨(R Z621 u45 45),Z6852,(R Z621 u45 45),(R Z621 u45 45)⟩,(R u71 Z2012 71),Z3775,(R Z5358 u100 100)⟩,⟨⟨Z1023,Z7146,Z1023,Z1023⟩,(R (R u109 Z2347 109) u125 125),Z4352,(R Z5474 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5677 u100 100),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u28 Z1347 28),Z7585,(R u28 Z1347 28),(R u28 Z1347 28)⟩,Z2914,Z4833⟩,⟨⟨(R u65 Z427 65),Z6760,(R u65 Z427 65),(R u65 Z427 65)⟩,(R (R (R Z1762 u100 100) u106 106) u114 114),Z3445,(R Z5210 u100 100)⟩,⟨⟨Z811,Z6875,Z811,Z811⟩,(R (R (R Z2077 u100 100) u102 102) u112 112),Z3854,(R Z5384 u114 114)⟩,⟨⟨Z1079,Z7220,Z1079,Z1079⟩,(R Z2584 u58 58),(R (R Z4486 u100 100) u112 112),Z5500⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5740 u102 102) u114 114),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u28 (R u20 Z1408 20) 28),Z7613,(R u28 (R u20 Z1408 20) 28),(R u28 (R u20 Z1408 20) 28)⟩,(R u57 Z3029 57),(R Z4859 u106 106)⟩,⟨⟨Z493,Z6801,Z493,Z493⟩,Z1822,Z3608,(R (R Z5247 u100 100) u102 102)⟩,⟨⟨Z895,Z6896,Z895,Z895⟩,Z2196,(R Z4010 u106 106),Z5422⟩,⟨⟨(R u7 Z1146 7),Z7265,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2666,(R Z4618 u127 127),(R Z5580 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5620,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1229 u84 84),Z7497,(R Z1229 u84 84),(R Z1229 u84 84)⟩,(R u62 (R u54 Z2783 54) 62),Z4771⟩,⟨⟨(R u71 Z326 71),(R (R Z5861 u114 114) u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1578,Z7703,Z1578,Z1578⟩,(R (R Z3233 u61 61) u64 64),(R (R Z4984 u78 78) u112 112)⟩,⟨⟨(R u80 Z573 80),Z6831,(R u80 Z573 80),(R u80 Z573 80)⟩,Z1937,Z3713,(R Z5340 u100 100)⟩,⟨⟨(R u28 (R u20 Z975 20) 28),Z7047,(R u28 (R u20 Z975 20) 28),(R u28 (R u20 Z975 20) 28)⟩,Z2244,Z4294,(R Z5455 u102 102)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5658 u100 100) u102 102),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u121 Z1280 121),Z7557,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2855,(R Z4802 u102 102)⟩,⟨⟨(R u71 Z367 71),Z6741,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u65 Z1689 65),Z7823,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z3388,(R (R Z5053 u78 78) u127 127)⟩,⟨⟨(R u7 Z716 7),Z6857,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u71 Z2019 71),Z3783,(R Z5364 u102 102)⟩,⟨⟨Z1046,Z7179,Z1046,Z1046⟩,Z2459,Z4404,Z5478⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R Z5690 u100 100) u112 112),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1379,Z7598,Z1379,Z1379⟩,(R (R Z2928 u118 118) u128 128),(R (R Z4839 u100 100) u106 106)⟩,⟨⟨Z453,Z6766,Z453,Z453⟩,Z1787,Z3505,(R Z5216 u114 114)⟩,⟨⟨(R u65 Z840 65),Z6880,(R u65 Z840 65),(R u65 Z840 65)⟩,(R (R (R Z2082 u100 100) u102 102) u112 112),Z3875,(R Z5398 u112 112)⟩,⟨⟨Z1103,Z7224,Z1103,Z1103⟩,Z2623,(R Z4500 u100 100),(R Z5507 u127 127)⟩⟩,⟨⟨⟨Z262,(R (R Z5755 u106 106) u114 114),Z262,Z262⟩,⟨Z1461,Z7618,Z1461,Z1461⟩,(R u57 Z3033 57),(R Z4865 u106 106)⟩,⟨⟨Z515,Z6807,Z515,Z515⟩,Z1827,Z3620,(R Z5264 u102 102)⟩,⟨⟨(R (R Z913 u84 84) u114 114),Z6900,(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,Z2212,Z4030,(R Z5431 u100 100)⟩,⟨⟨(R u71 Z1161 71),Z7275,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u20 Z2685 20),(R Z4674 u114 114),(R Z5589 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5597 u100 100) u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u71 Z1171 71),Z7326,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2758,(R Z4708 u127 127)⟩,⟨⟨(R Z294 u78 78),(R (R Z5774 u106 106) u114 114),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R (R Z1496 u94 94) u125 125),Z7624,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R u121 Z3058 121),(R Z4921 u78 78)⟩,⟨⟨Z529,Z6813,Z529,Z529⟩,Z1837,Z3649,(R Z5315 u100 100)⟩,⟨⟨Z943,Z6920,Z943,Z943⟩,Z2223,(R Z4108 u78 78),Z5438⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5633 u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1234 u84 84),Z7514,(R Z1234 u84 84),(R Z1234 u84 84)⟩,(R u62 (R u54 Z2792 54) 62),Z4784⟩,⟨⟨Z334,Z6720,Z334,Z334⟩,⟨(R (R Z1602 u79 79) u127 127),Z7714,(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,Z3341,(R (R (R Z4995 u78 78) u100 100) u112 112)⟩,⟨⟨Z581,Z6836,Z581,Z581⟩,(R u7 Z1990 7),Z3756,Z5349⟩,⟨⟨(R u28 (R u20 Z984 20) 28),Z7088,(R u28 (R u20 Z984 20) 28),(R u28 (R u20 Z984 20) 28)⟩,Z2253,Z4318,(R Z5461 u102 102)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5666 u100 100) u106 106) u114 114),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1322,Z7572,Z1322,Z1322⟩,(R Z2877 u127 127),Z4813⟩,⟨⟨(R u1 Z392 1),Z6752,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1712,Z3424,Z5199⟩,⟨⟨(R u7 Z725 7),Z6864,(R u7 Z725 7),(R u7 Z725 7)⟩,Z2035,Z3823,(R Z5373 u106 106)⟩,⟨⟨Z1070,Z7207,Z1070,Z1070⟩,(R u57 Z2518 57),(R Z4442 u112 112),(R Z5491 u112 112)⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),(R (R Z5712 u102 102) u106 106),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨(R Z1391 u92 92),Z7604,(R Z1391 u92 92),(R Z1391 u92 92)⟩,(R u121 Z2956 121),(R Z4846 u100 100)⟩,⟨⟨Z469,Z6778,Z469,Z469⟩,Z1805,Z3522,(R Z5237 u106 106)⟩,⟨⟨(R u65 Z851 65),Z6888,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u121 (R u109 Z2126 109) 121),Z3884,(R Z5405 u114 114)⟩,⟨⟨(R (R Z1126 u94 94) u118 118),Z7246,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,Z2643,(R (R Z4550 u102 102) u127 127),Z5516⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5610 u106 106) u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1210,Z7367,Z1210,Z1210⟩,(R (R Z2769 u118 118) u125 125),(R Z4736 u78 78)⟩,⟨⟨(R u7 Z314 7),(R Z5804 u114 114),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1553,Z7630,Z1553,Z1553⟩,(R (R u124 (R Z3118 u122 122) 124) u128 128),(R Z4947 u78 78)⟩,⟨⟨Z543,Z6817,Z543,Z543⟩,(R Z1897 u45 45),Z3689,(R Z5320 u112 112)⟩,⟨⟨(R Z966 u84 84),Z6962,(R Z966 u84 84),(R Z966 u84 84)⟩,Z2232,(R Z4266 u100 100),(R Z5445 u100 100)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5642 u114 114) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u121 Z1265 121),Z7533,(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2836,(R Z4792 u112 112)⟩,⟨⟨(R u7 Z341 7),Z6726,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1606,Z7772,Z1606,Z1606⟩,Z3373,(R (R (R Z5015 u78 78) u106 106) u114 114)⟩,⟨⟨(R u80 Z590 80),Z6849,(R u80 Z590 80),(R u80 Z590 80)⟩,(R u7 Z1996 7),Z3762,(R Z5354 u100 100)⟩,⟨⟨(R u28 (R u20 Z988 20) 28),Z7105,(R u28 (R u20 Z988 20) 28),(R u28 (R u20 Z988 20) 28)⟩,(R u124 Z2278 124),(R Z4342 u112 112),(R Z5469 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5674 u100 100) u114 114),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z7582,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,Z2888,(R Z4827 u102 102)⟩,⟨⟨(R u65 Z421 65),Z6757,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1726,Z3430,Z5205⟩,⟨⟨(R (R u80 (R (R Z807 u78 78) u79 79) 80) u112 112),Z6869,(R (R u80 (R (R Z807 u78 78) u79 79) 80) u112 112),(R (R u80 (R (R Z807 u78 78) u79 79) 80) u112 112)⟩,Z2047,Z3835,(R Z5379 u106 106)⟩,⟨⟨Z1075,Z7216,Z1075,Z1075⟩,(R u121 Z2548 121),Z4458,(R Z5496 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5735 u102 102) u112 112),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u28 (R u20 Z1399 20) 28),Z7608,(R u28 (R u20 Z1399 20) 28),(R u28 (R u20 Z1399 20) 28)⟩,(R u121 Z2963 121),(R Z4854 u102 102)⟩,⟨⟨(R Z490 u106 106),Z6798,(R Z490 u106 106),(R Z490 u106 106)⟩,(R Z1816 u100 100),Z3570,Z5242⟩,⟨⟨(R u20 Z875 20),Z6893,(R u20 Z875 20),(R u20 Z875 20)⟩,(R (R Z2162 u46 46) u58 58),Z3996,(R Z5416 u127 127)⟩,⟨⟨(R u7 Z1141 7),Z7262,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2649,(R Z4594 u112 112),Z5556⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5616 u106 106) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1223,Z7492,Z1223,Z1223⟩,(R u62 (R u54 Z2777 54) 62),(R Z4748 u78 78)⟩,⟨⟨(R u71 Z321 71),(R (R (R Z5842 u112 112) u114 114) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1566,Z7668,Z1566,Z1566⟩,(R (R u124 (R (R Z3123 u92 92) u122 122) 124) u128 128),(R (R Z4979 u78 78) u100 100)⟩,⟨⟨(R u28 Z549 28),Z6823,(R u28 Z549 28),(R u28 Z549 28)⟩,Z1925,Z3708,(R Z5326 u127 127)⟩,⟨⟨(R u20 Z971 20),Z6978,(R u20 Z971 20),(R u20 Z971 20)⟩,Z2241,(R Z4286 u112 112),(R Z5451 u100 100)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z5653 u100 100) u102 102) u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u121 Z1274 121),Z7543,(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2851,Z4799⟩,⟨⟨(R u71 Z363 71),Z6735,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u1 Z1663 1),Z7799,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z3384,(R Z5026 u78 78)⟩,⟨⟨(R Z625 u45 45),Z6854,(R Z625 u45 45),(R Z625 u45 45)⟩,(R u71 Z2013 71),Z3776,(R Z5360 u100 100)⟩,⟨⟨Z1025,Z7147,Z1025,Z1025⟩,Z2401,Z4356,(R Z5475 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5679 u100 100) u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u28 Z1349 28),Z7586,(R u28 Z1349 28),(R u28 Z1349 28)⟩,Z2923,Z4835⟩,⟨⟨(R u65 Z430 65),Z6761,(R u65 Z430 65),(R u65 Z430 65)⟩,(R (R (R (R Z1764 u100 100) u102 102) u106 106) u114 114),Z3446,(R Z5212 u106 106)⟩,⟨⟨(R u1 Z817 1),Z6877,(R u1 Z817 1),(R u1 Z817 1)⟩,(R (R (R Z2078 u100 100) u102 102) u112 112),Z3861,Z5387⟩,⟨⟨Z1082,Z7221,Z1082,Z1082⟩,Z2613,(R (R Z4490 u100 100) u114 114),(R Z5502 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5747 u102 102),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u28 (R u20 Z1411 20) 28),Z7614,(R u28 (R u20 Z1411 20) 28),(R u28 (R u20 Z1411 20) 28)⟩,(R u57 Z3030 57),(R (R Z4861 u106 106) u112 112)⟩,⟨⟨Z496,Z6802,Z496,Z496⟩,Z1823,Z3610,(R (R Z5252 u100 100) u114 114)⟩,⟨⟨Z907,Z6897,Z907,Z907⟩,Z2198,(R Z4022 u112 112),(R Z5425 u114 114)⟩,⟨⟨(R u7 Z1148 7),Z7266,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u20 Z2670 20),(R (R Z4650 u112 112) u114 114),(R Z5583 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5621,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1230 u84 84),Z7498,(R Z1230 u84 84),(R Z1230 u84 84)⟩,(R u62 (R u54 Z2786 54) 62),(R Z4774 u106 106)⟩,⟨⟨(R u71 Z328 71),Z6713,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1579,Z7705,Z1579,Z1579⟩,(R (R Z3234 u61 61) u64 64),(R (R Z4985 u78 78) u114 114)⟩,⟨⟨Z574,Z6832,Z574,Z574⟩,Z1977,Z3715,(R Z5341 u102 102)⟩,⟨⟨(R u20 Z976 20),Z7062,(R u20 Z976 20),(R u20 Z976 20)⟩,Z2246,Z4296,(R (R Z5457 u102 102) u112 112)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5659 u100 100) u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1288,Z7561,Z1288,Z1288⟩,Z2863,(R Z4803 u106 106)⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z6742,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u65 Z1698 65),Z7824,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z3390,Z5193⟩,⟨⟨(R u7 Z719 7),Z6858,(R u7 Z719 7),(R u7 Z719 7)⟩,(R u71 Z2021 71),Z3784,(R (R Z5367 u102 102) u114 114)⟩,⟨⟨Z1047,Z7182,Z1047,Z1047⟩,(R (R Z2475 u46 46) u64 64),Z4408,(R Z5480 u127 127)⟩⟩,⟨⟨⟨Z163,(R (R Z5694 u100 100) u114 114),Z163,Z163⟩,⟨Z1384,Z7599,Z1384,Z1384⟩,(R (R Z2930 u118 118) u128 128),(R Z4840 u100 100)⟩,⟨⟨Z456,Z6768,Z456,Z456⟩,Z1788,Z3514,Z5217⟩,⟨⟨(R u65 Z843 65),Z6881,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u57 Z2086 57),Z3880,(R Z5400 u112 112)⟩,⟨⟨Z1108,Z7225,Z1108,Z1108⟩,Z2632,(R Z4502 u100 100),(R Z5509 u100 100)⟩⟩,⟨⟨⟨Z265,(R Z5756 u106 106),Z265,Z265⟩,⟨Z1484,Z7619,Z1484,Z1484⟩,(R u57 Z3034 57),(R Z4869 u112 112)⟩,⟨⟨Z517,Z6809,Z517,Z517⟩,Z1829,Z3642,(R Z5299 u114 114)⟩,⟨⟨(R (R Z914 u84 84) u114 114),Z6904,(R (R Z914 u84 84) u114 114),(R (R Z914 u84 84) u114 114)⟩,Z2214,Z4038,(R Z5432 u102 102)⟩,⟨⟨(R u71 Z1163 71),Z7278,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u124 Z2697 124),(R Z4680 u114 114),(R (R Z5591 u100 100) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5598 u102 102) u106 106),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u71 Z1172 71),Z7328,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2761,Z4712⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R (R Z5776 u106 106) u114 114),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R (R Z1497 u94 94) u125 125),Z7627,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R u121 Z3059 121),(R (R Z4927 u78 78) u106 106)⟩,⟨⟨Z535,Z6814,Z535,Z535⟩,Z1842,Z3651,(R Z5316 u102 102)⟩,⟨⟨Z958,Z6926,Z958,Z958⟩,Z2224,(R Z4212 u102 102),Z5440⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5635 u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1235,Z7516,Z1235,Z1235⟩,Z2825,Z4785⟩,⟨⟨(R u7 Z335 7),Z6723,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1603 u79 79) u127 127),Z7715,(R (R Z1603 u79 79) u127 127),(R (R Z1603 u79 79) u127 127)⟩,Z3351,(R (R (R Z4996 u78 78) u100 100) u114 114)⟩,⟨⟨(R u80 Z583 80),Z6837,(R u80 Z583 80),(R u80 Z583 80)⟩,(R u7 Z1992 7),Z3758,(R Z5351 u127 127)⟩,⟨⟨(R u28 (R u20 Z985 20) 28),Z7089,(R u28 (R u20 Z985 20) 28),(R u28 (R u20 Z985 20) 28)⟩,Z2255,(R Z4322 u100 100),(R (R Z5466 u106 106) u112 112)⟩⟩,⟨⟨⟨Z87,(R (R Z5668 u100 100) u106 106),Z87,Z87⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),Z7579,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,Z2878,Z4823⟩,⟨⟨(R u1 Z398 1),Z6753,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1714,Z3425,(R Z5201 u112 112)⟩,⟨⟨(R u80 Z801 80),Z6865,(R u80 Z801 80),(R u80 Z801 80)⟩,Z2041,Z3825,(R (R Z5375 u106 106) u112 112)⟩,⟨⟨Z1072,Z7209,Z1072,Z1072⟩,Z2530,(R Z4446 u114 114),(R (R Z5493 u112 112) u127 127)⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),(R (R Z5714 u102 102) u106 106),(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨(R Z1392 u92 92),Z7605,(R Z1392 u92 92),(R Z1392 u92 92)⟩,(R u121 Z2957 121),(R (R Z4849 u102 102) u106 106)⟩,⟨⟨Z480,Z6793,Z480,Z480⟩,(R Z1813 u100 100),Z3524,Z5238⟩,⟨⟨(R u65 Z853 65),Z6889,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u121 (R u109 Z2128 109) 121),Z3885,(R (R Z5407 u114 114) u127 127)⟩,⟨⟨(R (R Z1127 u94 94) u118 118),Z7258,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,Z2645,(R (R Z4562 u106 106) u112 112),(R (R Z5525 u100 100) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5611 u106 106) u114 114),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1212,Z7377,Z1212,Z1212⟩,(R (R Z2770 u118 118) u125 125),(R Z4738 u78 78)⟩,⟨⟨(R u7 Z317 7),(R (R Z5806 u114 114) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1554,Z7639,Z1554,Z1554⟩,(R (R u124 (R (R Z3119 u92 92) u122 122) 124) u128 128),(R Z4949 u78 78)⟩,⟨⟨(R Z544 u79 79),Z6818,(R Z544 u79 79),(R Z544 u79 79)⟩,(R u109 Z1911 109),Z3690,(R Z5321 u114 114)⟩,⟨⟨(R Z967 u84 84),Z6965,(R Z967 u84 84),(R Z967 u84 84)⟩,Z2236,(R Z4274 u106 106),(R (R Z5447 u100 100) u112 112)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5646 u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u121 Z1268 121),Z7535,(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2842,(R Z4793 u114 114)⟩,⟨⟨(R u7 Z344 7),Z6727,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u80 Z1640 80),Z7778,(R u80 Z1640 80),(R u80 Z1640 80)⟩,Z3375,(R (R Z5016 u78 78) u106 106)⟩,⟨⟨(R Z596 u92 92),Z6850,(R Z596 u92 92),(R Z596 u92 92)⟩,(R u71 Z2007 71),Z3763,(R (R Z5356 u100 100) u112 112)⟩,⟨⟨(R u28 (R u20 Z990 20) 28),Z7139,(R u28 (R u20 Z990 20) 28),(R u28 (R u20 Z990 20) 28)⟩,(R (R (R Z2290 u100 100) u106 106) u112 112),(R Z4346 u114 114),(R Z5470 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5675 u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1341,Z7583,Z1341,Z1341⟩,Z2910,(R Z4828 u106 106)⟩,⟨⟨(R u65 Z422 65),Z6758,(R u65 Z422 65),(R u65 Z422 65)⟩,(R (R (R (R Z1759 u100 100) u102 102) u106 106) u114 114),Z3441,(R Z5207 u127 127)⟩,⟨⟨(R (R u80 (R (R Z808 u78 78) u79 79) 80) u112 112),Z6873,(R (R u80 (R (R Z808 u78 78) u79 79) 80) u112 112),(R (R u80 (R (R Z808 u78 78) u79 79) 80) u112 112)⟩,Z2053,Z3839,(R (R Z5381 u106 106) u127 127)⟩,⟨⟨Z1076,Z7218,Z1076,Z1076⟩,(R u121 Z2550 121),(R (R Z4474 u100 100) u106 106),(R (R Z5498 u114 114) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5738 u102 102) u114 114),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u28 (R u20 Z1402 20) 28),Z7609,(R u28 (R u20 Z1402 20) 28),(R u28 (R u20 Z1402 20) 28)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z4856 u102 102)⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z6799,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,Z1819,Z3581,Z5244⟩,⟨⟨(R u20 Z877 20),Z6894,(R u20 Z877 20),(R u20 Z877 20)⟩,Z2189,Z3998,(R Z5419 u100 100)⟩,⟨⟨(R u7 Z1143 7),Z7263,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2660,(R Z4598 u114 114),(R Z5558 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5618 u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1224,Z7495,Z1224,Z1224⟩,(R u62 (R u54 Z2780 54) 62),Z4768⟩,⟨⟨(R u71 Z322 71),(R Z5843 u112 112),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1574,Z7673,Z1574,Z1574⟩,Z3231,(R (R Z4981 u78 78) u106 106)⟩,⟨⟨(R u28 Z554 28),Z6824,(R u28 Z554 28),(R u28 Z554 28)⟩,Z1928,Z3710,Z5327⟩,⟨⟨(R u28 (R u20 Z972 20) 28),Z6988,(R u28 (R u20 Z972 20) 28),(R u28 (R u20 Z972 20) 28)⟩,Z2242,(R Z4290 u114 114),(R (R Z5453 u100 100) u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5654 u100 100) u102 102),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u121 Z1276 121),Z7547,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2852,Z4800⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z6737,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u1 Z1666 1),Z7808,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z3385,(R (R Z5042 u78 78) u114 114)⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z6855,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,(R u71 Z2016 71),Z3780,(R (R Z5362 u100 100) u127 127)⟩,⟨⟨Z1038,Z7158,Z1038,Z1038⟩,Z2407,Z4358,Z5476⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z5687 u100 100) u112 112) u114 114),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1358,Z7587,Z1358,Z1358⟩,(R (R Z2925 u118 118) u128 128),(R Z4837 u127 127)⟩,⟨⟨Z440,Z6762,Z440,Z440⟩,Z1773,Z3447,Z5213⟩,⟨⟨(R u1 Z821 1),Z6878,(R u1 Z821 1),(R u1 Z821 1)⟩,(R (R Z2079 u100 100) u102 102),Z3866,(R Z5389 u127 127)⟩,⟨⟨(R u54 Z1086 54),Z7222,(R u54 Z1086 54),(R u54 Z1086 54)⟩,Z2619,(R (R Z4492 u100 100) u114 114),Z5503⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5751 u102 102) u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R u28 Z1417 28) u60 60),Z7615,(R (R u28 Z1417 28) u60 60),(R (R u28 Z1417 28) u60 60)⟩,(R u57 Z3031 57),(R (R Z4862 u106 106) u114 114)⟩,⟨⟨Z499,Z6804,Z499,Z499⟩,Z1824,Z3612,(R Z5254 u100 100)⟩,⟨⟨(R Z911 u84 84),Z6898,(R Z911 u84 84),(R Z911 u84 84)⟩,Z2207,(R Z4026 u114 114),Z5426⟩,⟨⟨(R u7 Z1149 7),Z7267,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u20 Z2676 20),(R Z4654 u112 112),(R (R Z5587 u100 100) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5622,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1231 u84 84),Z7499,(R Z1231 u84 84),(R Z1231 u84 84)⟩,(R u62 (R u54 Z2787 54) 62),(R Z4778 u114 114)⟩,⟨⟨(R u71 Z329 71),Z6717,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1580,Z7707,Z1580,Z1580⟩,Z3319,(R Z4986 u78 78)⟩,⟨⟨Z576,Z6833,Z576,Z576⟩,(R u7 Z1981 7),Z3716,(R Z5342 u106 106)⟩,⟨⟨(R u28 (R u20 Z978 20) 28),Z7083,(R u28 (R u20 Z978 20) 28),(R u28 (R u20 Z978 20) 28)⟩,Z2247,Z4300,(R (R Z5458 u102 102) u114 114)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5660 u100 100) u102 102),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u28 Z1291 28),Z7564,(R u28 Z1291 28),(R u28 Z1291 28)⟩,Z2864,(R Z4807 u114 114)⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z6743,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u65 Z1700 65),Z7827,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z3412,Z5195⟩,⟨⟨(R u7 Z720 7),Z6859,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u71 Z2022 71),Z3789,(R Z5368 u102 102)⟩,⟨⟨Z1049,Z7185,Z1049,Z1049⟩,(R (R (R Z2477 u16 16) u46 46) u64 64),(R Z4422 u100 100),(R (R Z5488 u112 112) u114 114)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R (R Z5697 u100 100) u114 114) u127 127),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z1388 u92 92),Z7601,(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R u57 Z2945 57),(R (R Z4842 u100 100) u112 112)⟩,⟨⟨Z459,Z6773,Z459,Z459⟩,Z1789,Z3517,Z5219⟩,⟨⟨(R u65 Z845 65),Z6884,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u121 (R u109 Z2121 109) 121),Z3881,(R (R Z5402 u112 112) u127 127)⟩,⟨⟨Z1114,Z7226,Z1114,Z1114⟩,Z2634,(R (R Z4510 u100 100) u127 127),(R Z5511 u106 106)⟩⟩,⟨⟨⟨Z268,(R Z5757 u106 106),Z268,Z268⟩,⟨Z1485,Z7621,Z1485,Z1485⟩,(R u124 (R u121 Z3046 121) 124),(R Z4886 u112 112)⟩,⟨⟨Z518,Z6810,Z518,Z518⟩,Z1831,Z3644,(R Z5300 u114 114)⟩,⟨⟨(R (R Z916 u84 84) u114 114),Z6909,(R (R Z916 u84 84) u114 114),(R (R Z916 u84 84) u114 114)⟩,Z2217,(R Z4046 u127 127),(R Z5433 u106 106)⟩,⟨⟨(R u71 Z1165 71),Z7284,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R (R (R Z2715 u84 84) u100 100) u114 114),(R Z4684 u114 114),(R (R Z5592 u100 100) u114 114)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15457 ok15457)
