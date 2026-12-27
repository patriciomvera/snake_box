import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1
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
private def s25721 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1080966172666970123) (lf 90117) (lf 90117)) (node (lf 106113677861009) (lf 9150539929242110165056) (lf 106113677861009) (lf 106113677861009)) (lf 14295867589) (lf 7584194605)) (node (node (lf 95118293049477) (lf 6715425574329711493144) (lf 95118293049477) (lf 95118293049477)) (node (lf 127555161325704) (lf 7305793433487435923464) (lf 127555161325704) (lf 127555161325704)) (lf 1695823) (lf 208914994790460)) (node (node (lf 1220629) (lf 8264979100320919928860) (lf 1220629) (lf 1220629)) (node (lf 16174817457) (lf 8781397857995132813332) (lf 16174817457) (lf 16174817457)) (lf 135804653068439) (lf 3277113)) (node (node (lf 87971199090824) (lf 8486367063997741006900) (lf 87971199090824) (lf 87971199090824)) (lf 102816351084699) (lf 122610245099727) (lf 3539325))) (node (node (node (lf 1597575) (lf 1116998268757737483) (lf 1597575) (lf 1597575)) (node (lf 12013838499) (lf 8855446073854818779212) (lf 12013838499) (lf 12013838499)) (lf 1035945575395639430) (lf 62129856913457)) (node (node (lf 647199) (lf 9150404799263056248856) (lf 647199) (lf 647199)) (node (lf 90673421238059478307651596) (lf 7305577262904345001996) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 14966972619) (lf 3162383)) (node (node (lf 6641530511650192507012) (lf 8855446047466539712540) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12550824099) (lf 6493974574551758274586) (lf 12550824099) (lf 12550824099)) (lf 712729) (lf 3260743)) (node (node (lf 18143888236565) (lf 8855446060660679245876) (lf 18143888236565) (lf 18143888236565)) (lf 1564735) (lf 123709957996704) (lf 1008889885857349643))) (node (node (node (lf 11074117765) (lf 1117010364392734806) (lf 11074117765) (lf 11074117765)) (node (lf 1482917) (lf 8855419057754612645974) (lf 1482917) (lf 1482917)) (lf 565257) (lf 958563)) (node (node (lf 7600842271574581133446) (lf 9150503878454858579992) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 4228243499) (lf 8559982881516640485388) (lf 4228243499) (lf 4228243499)) (lf 132506252353743) (lf 3375389)) (node (node (lf 118208171548823) (lf 9150422824656682041388) (lf 118208171548823) (lf 118208171548823)) (node (lf 105015642841255) (lf 8191246185913173721150) (lf 105015642841255) (lf 105015642841255)) (lf 1558297154224209946) (lf 3440987)) (node (node (lf 2080595991) (lf 8265060179407863906358) (lf 2080595991) (lf 2080595991)) (lf 864796144299262110) (lf 131407277777063) (lf 954862086109429812))) (node (node (node (lf 10268778629) (lf 1117019159478976523) (lf 10268778629) (lf 10268778629)) (node (lf 127005875364007) (lf 747672312786239496) (lf 127005875364007) (lf 127005875364007)) (lf 8043708269824413548682) (lf 974935)) (node (node (lf 14027071633) (lf 7084324429206577840156) (lf 14027071633) (lf 14027071633)) (node (lf 62125695688749) (lf 7453376395475658784780) (lf 62125695688749) (lf 62125695688749)) (lf 14430134467) (lf 3195179)) (node (node (lf 2214797333) (lf 7527091336166825705524) (lf 2214797333) (lf 2214797333)) (lf 8120705079) (lf 1843357) (lf 3408241)) (node (node (lf 1318945) (lf 7822284280641524072506) (lf 1318945) (lf 1318945)) (lf 4765294659) (lf 8121098345) (lf 981884783385329718)))) (node (node (node (node (lf 286731) (lf 954868683179196480) (lf 286731) (lf 286731)) (node (lf 7084274890716363292816) (lf 8486511185782886891584) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 1630279) (lf 7449927759)) (node (node (lf 7526974222789667537028) (lf 7822230218754297856024) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 10994520702000933650442) (lf 8560181037701221892104) (lf 10994520702000933650442) (lf 10994520702000933650442)) (lf 7449747535) (lf 210014640521278)) (node (node (lf 46732801187861) (lf 8265006121918684200988) (lf 46732801187861) (lf 46732801187861)) (node (lf 3691421747) (lf 7453232285785140805654) (lf 3691421747) (lf 3691421747)) (lf 1108007568553951382) (lf 3440955)) (node (node (lf 50031738724379) (lf 9150503893848021368884) (lf 50031738724379) (lf 50031738724379)) (lf 102816283967642) (lf 1008928926708908190) (lf 3441023))) (node (node (node (lf 1335443) (lf 1117004865827602443) (lf 1335443) (lf 1335443)) (node (lf 801734203301724323) (lf 8043744303011894837332) (lf 801734203301724323) (lf 801734203301724323)) (lf 7047012421) (lf 13577312605488510992432)) (node (node (lf 1187975) (lf 8486340027006813945880) (lf 1187975) (lf 1187975)) (node (lf 95119232770189) (lf 8559955859918876213260) (lf 95119232770189) (lf 95119232770189)) (lf 16040845519) (lf 3293455)) (node (node (lf 7822230220957683957892) (lf 6715425585324827770924) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3557072917) (lf 8191120065332397817882) (lf 3557072917) (lf 3557072917)) (lf 6510256153) (lf 3244363)) (node (node (lf 10478020867438799962132) (lf 9150666023434607001652) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 4228341815) (lf 1900708) (lf 1116976279800709144))) (node (node (node (lf 13221798021) (lf 1080983764853276683) (lf 13221798021) (lf 13221798021)) (node (lf 12148056197) (lf 9150593984532266614870) (lf 12148056197) (lf 12148056197)) (lf 7047094281) (lf 679987)) (node (node (lf 5435957257) (lf 8265105198911463276568) (lf 5435957257) (lf 5435957257)) (node (lf 7449600047) (lf 7010483400919983849484) (lf 7449600047) (lf 7449600047)) (lf 1080987069898670284) (lf 3522845)) (node (node (lf 6715326495144419672198) (lf 9150503889449974857772) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 135802505322663) (lf 8781695118660283990078) (lf 135802505322663) (lf 135802505322663)) (lf 14698504347) (lf 3318163)) (node (node (lf 6375596055) (lf 8265096208204882935862) (lf 6375596055) (lf 6375596055)) (lf 4362592305) (lf 135805726941351) (lf 1008905281637974068))) (node (node (node (lf 106507) (lf 6641530511643681980440) (lf 106507) (lf 106507)) (node (lf 15637733541) (lf 891789699885613068) (lf 15637733541) (lf 15637733541)) (lf 12249124497688531386436) (lf 16712130743)) (node (node (lf 1543675923) (lf 6715425576528734748700) (lf 1543675923) (lf 1543675923)) (node (lf 11216124826914795126800) (lf 8191264172823892541452) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 117112149942421) (lf 3178801)) (node (node (lf 2214797321) (lf 8264961099116549947444) (lf 2214797321) (lf 2214797321)) (lf 8120606745) (lf 1008926177527169180) (lf 3359091)) (node (node (lf 87046200935750735069642768) (lf 9150539925943575281722) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 13624713411) (lf 16175145191) (lf 1035927978913873974)))) (node (node (node (node (lf 548899) (lf 981890277923356683) (lf 548899) (lf 548899)) (node (lf 8265006124671624741008) (lf 9150620994035402981440) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 56630687883331) (lf 16175194287)) (node (node (lf 253969) (lf 8855247886883911794712) (lf 253969) (lf 253969)) (node (lf 12550791339) (lf 5682263784414951669772) (lf 12550791339) (lf 12550791339)) (lf 6375989319) (lf 3252619)) (node (node (lf 117110136283283) (lf 8265096193911231774748) (lf 117110136283283) (lf 117110136283283)) (node (lf 3959873587) (lf 7453340372176197894166) (lf 3959873587) (lf 3959873587)) (lf 6510272597) (lf 3244351)) (node (node (lf 102814874558611) (lf 8486457135990288580660) (lf 102814874558611) (lf 102814874558611)) (lf 4094124077) (lf 6510338129) (lf 819738704125280280))) (node (node (node (lf 1089541) (lf 1117009264881107028) (lf 1089541) (lf 1089541)) (node (lf 11611185315) (lf 8486484175180238897236) (lf 11611185315) (lf 11611185315)) (lf 5436399625) (lf 132507192074417)) (node (node (lf 1433739) (lf 7822284261949826400280) (lf 1433739) (lf 1433739)) (node (lf 95119165653132) (lf 7453160222693544607756) (lf 95119165653132) (lf 95119165653132)) (lf 62128917192783) (lf 3227927)) (node (node (lf 84022336846697872777953286) (lf 8264952087519248678956) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12148162708) (lf 7453340380972290916390) (lf 12148162708) (lf 12148162708)) (lf 991329) (lf 3490125)) (node (node (lf 88521223397517) (lf 7527136373262611120182) (lf 88521223397517) (lf 88521223397517)) (lf 106115691405471) (lf 1892455) (lf 1116978478555529244))) (node (node (node (lf 581639) (lf 1035951068658057312) (lf 581639) (lf 581639)) (node (lf 10847144912192639614982) (lf 8486511200076538052698) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 12175202411205714526218) (lf 1728691)) (node (node (lf 9731940489) (lf 8486511163792654336024) (lf 9731940489) (lf 9731940489)) (node (lf 16040468655) (lf 7010528436916257636364) (lf 16040468655) (lf 16040468655)) (lf 1080987069898653840) (lf 3293473)) (node (node (lf 1253401) (lf 8855401020266358947884) (lf 1253401) (lf 1253401)) (node (lf 1107989974220161190) (lf 8191291226307494019142) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 120410684874907) (lf 3228003)) (node (node (lf 12819112095) (lf 8265123229802647207990) (lf 12819112095) (lf 12819112095)) (lf 11806208975238779502624) (lf 1108016365787996326) (lf 1116991672963498036))) (node (node (node (lf 1155211) (lf 8264843990133075312664) (lf 1155211) (lf 1155211)) (node (lf 11879620745) (lf 5460866824533992112136) (lf 11879620745) (lf 11879620745)) (lf 12249124497688531337228) (lf 1117028512710705334)) (node (node (lf 12013707411) (lf 8264952078723155656732) (lf 12013707411) (lf 12013707411)) (node (lf 16174686383) (lf 8781650055176219508748) (lf 16174686383) (lf 16174686383)) (lf 6376054855) (lf 3309873)) (node (node (lf 84122774184073) (lf 7084387492795500675124) (lf 84122774184073) (lf 84122774184073)) (lf 1531963) (lf 53332690001999) (lf 3187075)) (node (node (lf 106113677910169) (lf 9150593969139103825978) (lf 106113677910169) (lf 106113677910169)) (lf 14161633475) (lf 2040041) (lf 1116992771199516683)))) (node (node (node (node (lf 1335429) (lf 1080969471201902599) (lf 1335429) (lf 1335429)) (node (lf 2886000675) (lf 9150548943038434689100) (lf 2886000675) (lf 2886000675)) (lf 127008023044291) (lf 16040911023)) (node (node (lf 253963) (lf 7527091320773662916632) (lf 253963) (lf 253963)) (node (lf 26941055131685) (lf 6272559594774731063308) (lf 26941055131685) (lf 26941055131685)) (lf 14027448519) (lf 3178761)) (node (node (lf 117108257235077) (lf 9150548916650155622428) (lf 117108257235077) (lf 117108257235077)) (node (lf 12148170899) (lf 7674737329858134196246) (lf 12148170899) (lf 12148170899)) (lf 794711) (lf 3375425)) (node (node (lf 8043618172539944263818) (lf 9150548929844295155764) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 4362575901) (lf 1585320401457250336) (lf 954846692946640920))) (node (node (node (lf 10000343173) (lf 981902372551442443) (lf 10000343173) (lf 10000343173)) (node (lf 12148121765) (lf 9150593983432754987092) (lf 12148121765) (lf 12148121765)) (lf 663621) (lf 132507124957360)) (node (node (lf 1695879) (lf 8855301930079440338968) (lf 1695879) (lf 1695879)) (node (lf 3288719399) (lf 7010456379322219577356) (lf 3288719399) (lf 3288719399)) (lf 7584096337) (lf 3195163)) (node (node (lf 84023517546408279781031942) (lf 7527091331768779194412) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4228309031) (lf 8560181054193896308774) (lf 4228309031) (lf 4228309031)) (lf 1794139) (lf 3424597)) (node (node (lf 2214846491) (lf 8265006136212335362102) (lf 2214846491) (lf 2214846491)) (lf 105015911309471) (lf 61029808136231) (lf 819754097288069172))) (node (node (node (lf 1630343) (lf 1117015860944044039) (lf 1630343) (lf 1630343)) (node (lf 12282355879) (lf 9150666044325327929434) (lf 12282355879) (lf 12282355879)) (lf 13758980291) (lf 958517)) (node (node (lf 10805715081) (lf 9150620972045170425880) (lf 10805715081) (lf 10805715081)) (node (lf 12819226791) (lf 8781415867995595816972) (lf 12819226791) (lf 12819226791)) (lf 14430150867) (lf 3260711)) (node (node (lf 2214797335) (lf 9150593961442522431532) (lf 2214797335) (lf 2214797335)) (node (lf 4362526773) (lf 8781695128555888640080) (lf 4362526773) (lf 4362526773)) (lf 1794253) (lf 3285391)) (node (node (lf 14966579355) (lf 8855446061760190873654) (lf 14966579355) (lf 14966579355)) (lf 12953567392) (lf 1908841) (lf 918834384642424843))) (node (node (node (lf 1155085) (lf 7084324427007554584600) (lf 1155085) (lf 1155085)) (node (lf 96768164659336) (lf 5903633718300100444168) (lf 96768164659336) (lf 96768164659336)) (lf 112713566560397) (lf 2040054)) (node (node (lf 14161207443) (lf 8264961085922410414108) (lf 14161207443) (lf 14161207443)) (node (lf 16174686381) (lf 7010456383720266088468) (lf 16174686381) (lf 16174686381)) (lf 122609976631495) (lf 3522869)) (node (node (lf 720660063086346376) (lf 7822284277342989189172) (lf 720660063086346376) (lf 720660063086346376)) (lf 11584834534455803985946) (lf 105784551419033653416149022) (lf 3416479)) (node (node (lf 106113677893785) (lf 9150503900445091135552) (lf 106113677893785) (lf 106113677893785)) (lf 5704884293) (lf 1949866) (lf 918836583665713163))))) (node (node (node (node (node (lf 155653) (lf 1116994971229945914) (lf 155653) (lf 155653)) (node (lf 123705863905425) (lf 8265105220901695832128) (lf 123705863905425) (lf 123705863905425)) (lf 13758931077) (lf 7315497005)) (node (node (lf 112711552835717) (lf 6862999526919656341528) (lf 112711552835717) (lf 112711552835717)) (node (lf 1400875) (lf 7674728314962298044424) (lf 1400875) (lf 1400875)) (lf 5436465227) (lf 7449862207)) (node (node (lf 29139004497941) (lf 9150422815860589019164) (lf 29139004497941) (lf 29139004497941)) (node (lf 16174686353) (lf 7010456384819777716246) (lf 16174686353) (lf 16174686353)) (lf 135804116066455) (lf 3309881)) (node (node (lf 1269787) (lf 8855301945472603127860) (lf 1269787) (lf 1269787)) (lf 104466155454634) (lf 122610245099679) (lf 3359103))) (node (node (node (lf 1204363) (lf 981896874993221643) (lf 1204363) (lf 1204363)) (node (lf 11476983971) (lf 9150593979034708475980) (lf 11476983971) (lf 11476983971)) (lf 1035945575865442438) (lf 62129856716849)) (node (node (lf 647215) (lf 7084387477402337886232) (lf 647215) (lf 647215)) (node (lf 90673421238057828838834188) (lf 7453151215494289850380) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 16040714443) (lf 3211535)) (node (node (lf 7822122132367603810436) (lf 9150593952646429409308) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12550824083) (lf 7010483408616565243930) (lf 12550824083) (lf 12550824083)) (lf 8120885273) (lf 3293511)) (node (node (lf 18143888236557) (lf 9150593965840568942644) (lf 18143888236557) (lf 18143888236557)) (lf 35738356244535) (lf 1594330349826490402) (lf 1035911486507892760))) (node (node (node (lf 13221601413) (lf 1117010363385823243) (lf 13221601413) (lf 13221601413)) (node (lf 1351813) (lf 9150566962934502342742) (lf 1351813) (lf 1351813)) (lf 7046995977) (lf 958547)) (node (node (lf 1187857) (lf 7896161310237346398232) (lf 1187857) (lf 1187857)) (node (lf 7449468971) (lf 8781343810401557757964) (lf 7449468971) (lf 7449468971)) (lf 132506252353741) (lf 3391773)) (node (node (lf 118209782161559) (lf 8265006130714777223212) (lf 118209782161559) (lf 118209782161559)) (node (lf 105015642841239) (lf 8560181067388035842110) (lf 105015642841239) (lf 105015642841239)) (lf 1558295504352788506) (lf 3473755)) (node (node (lf 4228112411) (lf 9150503894947532996662) (lf 4228112411) (lf 4228112411)) (lf 864796144030826654) (lf 135805324288199) (lf 954862082686615563))) (node (node (node (lf 10268844169) (lf 1117019160754192486) (lf 10268844169) (lf 10268844169)) (node (lf 8486322024707295297670) (lf 666609718516678668) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1679437) (lf 974903)) (node (node (lf 14027202705) (lf 8043555121041219354652) (lf 14027202705) (lf 14027202705)) (node (lf 62126769446957) (lf 7674737324360576057356) (lf 62126769446957) (lf 62126769446957)) (lf 14430134419) (lf 3375405)) (node (node (lf 1677893641) (lf 7822239241346715402292) (lf 1677893641) (lf 1677893641)) (lf 8120623129) (lf 1745101) (lf 3441009)) (node (node (lf 18143888220177) (lf 7896071256936496496698) (lf 18143888220177) (lf 18143888220177)) (lf 5033730115) (lf 16175145191) (lf 981884780365135883)))) (node (node (node (node (lf 548875) (lf 954868679756480523) (lf 548875) (lf 548875)) (node (lf 8264866511433774596240) (lf 8855446067257749012544) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 5839118407) (lf 13503521126143398363182)) (node (node (lf 7527046286980976582794) (lf 7896017195049270280216) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11745468587) (lf 8560226073697495678984) (lf 11745468587) (lf 11745468587)) (lf 5302214727) (lf 210014103650366)) (node (node (lf 99516071190675) (lf 9150449837458353291292) (lf 99516071190675) (lf 99516071190675)) (node (lf 3959857203) (lf 8560036930209727168534) (lf 3959857203) (lf 3959857203)) (lf 1108003719927611542) (lf 3506491)) (node (node (lf 50031738740763) (lf 7896161325630509187124) (lf 50031738740763) (lf 50031738740763)) (lf 855786745484361882) (lf 1008928926440472734) (lf 3506559))) (node (node (node (lf 1597587) (lf 963886877550231636) (lf 1597587) (lf 1597587)) (node (lf 1351717) (lf 8265105231896812109908) (lf 1351717) (lf 1351717)) (lf 4765294601) (lf 13577312605488510795824)) (node (node (lf 1302673) (lf 8855274908481676066840) (lf 1302673) (lf 1302673)) (node (lf 97318390243469) (lf 8781316788803793485836) (lf 97318390243469) (lf 97318390243469)) (lf 1712209) (lf 3326223)) (node (node (lf 7822230220957885309060) (lf 6862999537914772619308) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 93091568025196665124454420) (lf 8191147090228696973344) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 991317) (lf 3342667)) (node (node (lf 10478020867438799962124) (lf 7822257256844736544822) (lf 10478020867438799962124) (lf 10478020867438799962124)) (lf 96111964126363120197550110) (lf 15570862244) (lf 819740903148535836))) (node (node (node (lf 73735) (lf 1117012563415990362) (lf 73735) (lf 73735)) (node (lf 1368103) (lf 8855473100950141190230) (lf 1368103) (lf 1368103)) (lf 860169) (lf 13651122103079349665842)) (node (node (lf 3288604689) (lf 9150548914451132366872) (lf 3288604689) (lf 3288604689)) (node (lf 11879702699) (lf 7305631306099873546252) (lf 11879702699) (lf 11879702699)) (lf 1008921229322190992) (lf 3178785)) (node (node (lf 7895918115861830975622) (lf 8265096202707324796972) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 135802505322647) (lf 7674737355146901635140) (lf 135802505322647) (lf 135802505322647)) (lf 122610245066955) (lf 3342687)) (node (node (lf 6375858207) (lf 9150539923744552026166) (lf 6375858207) (lf 6375858207)) (lf 4362592289) (lf 131407143297191) (lf 1080962874132037643))) (node (node (node (lf 221195) (lf 6715317487938654404632) (lf 221195) (lf 221195)) (node (lf 11879637129) (lf 936825696159399948) (lf 11879637129) (lf 11879637129)) (lf 12248998395249496195084) (lf 16577781975)) (node (node (lf 1812127763) (lf 6862999529118679597084) (lf 1812127763) (lf 1812127763)) (node (lf 11216124835161333678096) (lf 8781559983183671934988) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 14295802005) (lf 3211569)) (node (node (lf 270361) (lf 8486322028001467220020) (lf 270361) (lf 270361)) (lf 8120705049) (lf 1826911) (lf 3424627)) (node (node (lf 87046201075363972919820304) (lf 9150548933142830039098) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 14161584323) (lf 16712016103) (lf 1080963973643681803)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008911876090232839) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8265006124671490523280) (lf 9150666030031676768320) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 56630687948871) (lf 132507192058063)) (node (node (lf 385041) (lf 9150395792063801491480) (lf 385041) (lf 385041)) (node (lf 12550758563) (lf 5903624713299868942348) (lf 12550758563) (lf 12550758563)) (lf 7449731143) (lf 3318163)) (node (node (lf 99516339658901) (lf 9150539909450900865052) (lf 99516339658901) (lf 99516339658901)) (node (lf 12282405043) (lf 7674701301061115166742) (lf 12282405043) (lf 12282405043)) (lf 712789) (lf 3277119)) (node (node (lf 120409073868947) (lf 8855392017465150701620) (lf 120409073868947) (lf 120409073868947)) (lf 4094124061) (lf 6510338081) (lf 864774695634010119))) (node (node (node (lf 2483101701) (lf 1117009263874179083) (lf 2483101701) (lf 2483101701)) (node (lf 1351843) (lf 9150566961834990714964) (lf 1351843) (lf 1351843)) (lf 860231) (lf 132507191877809)) (node (node (lf 1695883) (lf 7896071238244798824472) (lf 1695883) (lf 1695883)) (node (lf 96768634421388) (lf 8191029985643268849676) (lf 96768634421388) (lf 96768634421388)) (lf 6510223437) (lf 3277079)) (node (node (lf 84023517438318590189256710) (lf 9150395803058917769260) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 99517749035156) (lf 8560145025396877279270) (lf 99517749035156) (lf 99517749035156)) (lf 794649) (lf 3178833)) (node (node (lf 10537361549) (lf 7822284278442500816950) (lf 10537361549) (lf 10537361549)) (lf 106115691372719) (lf 61029942616135) (lf 1116978477548142603))) (node (node (node (lf 1122439) (lf 1035951066443415563) (lf 1122439) (lf 1122439)) (node (lf 10847144912193109417990) (lf 8855446081551400173658) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 12175256455500821782538) (lf 16510501042)) (node (node (lf 10805715085) (lf 8855446045267516456984) (lf 10805715085) (lf 10805715085)) (node (lf 11745452199) (lf 7305676342096147333132) (lf 11745452199) (lf 11745452199)) (lf 5839167571) (lf 3162407)) (node (node (lf 1677910037) (lf 9150548925446248644652) (lf 1677910037) (lf 1677910037)) (node (lf 1107989974220161174) (lf 8560226107782356140102) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 999919527894007962) (lf 3359079)) (node (node (lf 14966595743) (lf 8855419040162426601526) (lf 14966595743) (lf 14966595743)) (lf 106115691323553) (lf 1071984270166769830) (lf 837769595309211702))) (node (node (node (lf 1269899) (lf 9150287705672744402968) (lf 1269899) (lf 1269899)) (node (lf 15637815461) (lf 5534689829625983565832) (lf 15637815461) (lf 15637815461)) (lf 114912724082885) (lf 2039929)) (node (node (lf 14161191059) (lf 9150395794262824747036) (lf 14161191059) (lf 14161191059)) (node (lf 132504104607919) (lf 5903633724897170210836) (lf 132504104607919) (lf 132504104607919)) (lf 6376054807) (lf 3375413)) (node (node (lf 88520954929289) (lf 8264979113515059462196) (lf 88520954929289) (lf 88520954929289)) (lf 34638576050203) (lf 6510338135) (lf 3219847)) (node (node (lf 123705863954585) (lf 9150620990736868098106) (lf 123705863954585) (lf 123705863954585)) (lf 945866985711370435) (lf 16712081641) (lf 1116992772475125814)))) (node (node (node (node (lf 1597573) (lf 1080969471201902603) (lf 1597573) (lf 1597573)) (node (lf 3422904355) (lf 8265123241897275113548) (lf 3422904355) (lf 3422904355)) (lf 127008023109831) (lf 1080995317645164718)) (node (node (lf 385035) (lf 7822239225953552613400) (lf 385035) (lf 385035)) (node (lf 26941055082509) (lf 6493920523659648335884) (lf 26941055082509) (lf 26941055082509)) (lf 14966989007) (lf 3227913)) (node (node (lf 117110136316053) (lf 8486484144393913319452) (lf 117110136316053) (lf 117110136316053)) (node (lf 12550856883) (lf 8560181045397803286550) (lf 12550856883) (lf 12550856883)) (lf 8120967255) (lf 3547567)) (node (node (lf 8043618171440365453450) (lf 8855419039062914973748) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 4094074925) (lf 15101321425) (lf 963853892201398296))) (node (node (node (lf 11074084997) (lf 1008923973335646294) (lf 11074084997) (lf 11074084997)) (node (lf 11611185285) (lf 9150621005030519259220) (lf 11611185285) (lf 11611185285)) (lf 7047094341) (lf 132507124760752)) (node (node (lf 1433759) (lf 9150449835259330035736) (lf 1433759) (lf 1433759)) (node (lf 4228259887) (lf 7305604284502109274124) (lf 4228259887) (lf 4228259887)) (lf 7583965201) (lf 3244315)) (node (node (lf 100615582834835) (lf 7896026213243641315372) (lf 100615582834835) (lf 100615582834835)) (node (lf 4228309015) (lf 8191291208715307974694) (lf 4228309015) (lf 4228309015)) (lf 52232909840411) (lf 3490133)) (node (node (lf 2214846487) (lf 8486367065097252634678) (lf 2214846487) (lf 2214846487)) (lf 7084410014100092207262) (lf 108203214782563847118798886) (lf 819754091852234763))) (node (node (node (lf 1122313) (lf 1117015861950873696) (lf 1122313) (lf 1122313)) (node (lf 15503581351) (lf 9150621011627589025888) (lf 15503581351) (lf 15503581351)) (lf 14698520779) (lf 991351)) (node (node (lf 11879456905) (lf 9150666008041444212760) (lf 11879456905) (lf 11879456905)) (node (lf 16040452263) (lf 7305766414088694906892) (lf 16040452263) (lf 16040452263)) (lf 14295916739) (lf 3309863)) (node (node (lf 1677910025) (lf 9150620983040286703660) (lf 1677910025) (lf 1677910025)) (lf 3691421721) (lf 1794205) (lf 3309935)) (node (node (lf 12819095703) (lf 9150593966940080570422) (lf 12819095703) (lf 12819095703)) (lf 106115624206496) (lf 66528037642343) (lf 954863182198259723))) (node (node (node (lf 42334217805837) (lf 7527046284777389129752) (lf 42334217805837) (lf 42334217805837)) (node (lf 127555161342116) (lf 6124994647185017716744) (lf 127555161342116) (lf 127555161342116)) (lf 14027432133) (lf 16712122600)) (node (node (lf 12013756563) (lf 9150404801462079504412) (lf 12013756563) (lf 12013756563)) (node (lf 106114751766673) (lf 6272613642368306118676) (lf 106114751766673) (lf 106114751766673)) (lf 118211661586583) (lf 3178809)) (node (node (lf 87971199107220) (lf 7896071253637961613364) (lf 87971199107220) (lf 87971199107220)) (lf 11584825526706189451290) (lf 123710025195735) (lf 3441021)) (node (node (lf 123705863938201) (lf 7896161332227578953792) (lf 123705863938201) (lf 123705863938201)) (lf 46734412128261) (lf 1654954) (lf 963872583899070522))))) (node (node (node (node (node (lf 286725) (lf 1116994970222805003) (lf 286725) (lf 286725)) (node (lf 123708011454617) (lf 9150548936441364922432) (lf 123708011454617) (lf 123708011454617)) (lf 14295801989) (lf 1957999)) (node (node (lf 112711552966797) (lf 7084360455804573614104) (lf 112711552966797) (lf 112711552966797)) (node (lf 90067113590792198824411146) (lf 7674737322161552801800) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 5436465223) (lf 210014640652382)) (node (node (lf 46731190542357) (lf 7896071240443822080028) (lf 46731190542357) (lf 46731190542357)) (node (lf 132504104607889) (lf 7010510428015306260502) (lf 132504104607889) (lf 132504104607889)) (lf 1108007568553951430) (lf 3359035)) (node (node (lf 32437673631771) (lf 9150449850652492824628) (lf 32437673631771) (lf 32437673631771)) (lf 104466155454618) (lf 1008928926708973774) (lf 3383707))) (node (node (node (lf 1335435) (lf 1008918473160097803) (lf 1335435) (lf 1335435)) (node (lf 12013854883) (lf 9150621000632472748108) (lf 12013854883) (lf 12013854883)) (lf 8486466157489704943750) (lf 62129454063665)) (node (node (lf 81605370723245044590002182) (lf 7527109335172172431384) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 90673421238059478307602444) (lf 7674512144379207122956) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 14966972615) (lf 3244303)) (node (node (lf 7822230220957885309074) (lf 9150620974244193681436) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 6863008549520194945170) (lf 7010510430214329516058) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 794709) (lf 3342663)) (node (node (lf 15944730714125) (lf 8855473082258443518004) (lf 15944730714125) (lf 15944730714125)) (lf 4362592315) (lf 15637979301) (lf 1116976279532273688))) (node (node (node (lf 11074183301) (lf 1008926169741606923) (lf 11074183301) (lf 11074183301)) (node (lf 12148121765) (lf 8486511197877514797142) (lf 12148121765) (lf 12148121765)) (lf 860241) (lf 974947)) (node (node (lf 2214731785) (lf 8265096191712208519192) (lf 2214731785) (lf 2214731785)) (node (lf 4228243495) (lf 6272613637970259607564) (lf 4228243495) (lf 4228243495)) (lf 123709085556881) (lf 3473693)) (node (node (lf 118209782145171) (lf 9150449846254446313516) (lf 118209782145171) (lf 118209782145171)) (node (lf 100617327796375) (lf 8781541996272953114686) (lf 100617327796375) (lf 100617327796375)) (lf 12765570287405265141786) (lf 3490139)) (node (node (lf 6375596059) (lf 7896161326730020814902) (lf 6375596059) (lf 6375596059)) (lf 860289795624386718) (lf 128108608413863) (lf 963869285364187188))) (node (node (node (lf 684626317392527492) (lf 1117024657037197323) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11879637157) (lf 720652914045222924) (lf 11879637157) (lf 11879637157)) (lf 44535388921925) (lf 16712130791)) (node (node (lf 7674638256168252833928) (lf 8264916049926136627228) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11215908654132681342992) (lf 8191246158425383026700) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 14698569875) (lf 3457325)) (node (node (lf 204821) (lf 7896026217641687826484) (lf 204821) (lf 204821)) (lf 4362510361) (lf 1745053) (lf 3457393)) (node (node (lf 53330676293661) (lf 9150449853951027707962) (lf 53330676293661) (lf 53330676293661)) (lf 5033746499) (lf 16712016103) (lf 1008906381149601846)))) (node (node (node (node (lf 286739) (lf 963875882433953856) (lf 286739) (lf 286739)) (node (lf 8265006124671624773784) (lf 9150593972437638709312) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 6912860231) (lf 16175194343)) (node (node (lf 7527046286980775231620) (lf 8264952076524132401176) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11611234467) (lf 8560289124092278980616) (lf 11611234467) (lf 11611234467)) (lf 6375989323) (lf 3187075)) (node (node (lf 117108257235091) (lf 8265060165114212745244) (lf 117108257235091) (lf 117108257235091)) (node (lf 3557187619) (lf 8781397859094644441110) (lf 3557187619) (lf 3557187619)) (lf 1108007568553853078) (lf 3522875)) (node (node (lf 85232590957989897410068490) (lf 8043735278220454035508) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 4362575931) (lf 1004422578034032798) (lf 702645114081869848))) (node (node (node (lf 1597603) (lf 1008922873824018516) (lf 1597603) (lf 1597603)) (node (lf 29140078338083) (lf 8855401042256591503444) (lf 29140078338083) (lf 29140078338083)) (lf 663623) (lf 13577312604388730732592)) (node (node (lf 1433745) (lf 9150422813661565763608) (lf 1433745) (lf 1433745)) (node (lf 96768634470564) (lf 6272568601973985820684) (lf 96768634470564) (lf 96768634470564)) (lf 6510223439) (lf 3162391)) (node (node (lf 1237015) (lf 7084360466799689891884) (lf 1237015) (lf 1237015)) (node (lf 99517816152213) (lf 8191210140623480274976) (lf 99517816152213) (lf 99517816152213)) (lf 696345) (lf 3375437)) (node (node (lf 10478020865789331144716) (lf 8264979114614571089974) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 106115691405495) (lf 1605796) (lf 963856091224653852))) (node (node (node (lf 188423) (lf 1117012562409111563) (lf 188423) (lf 188423)) (node (lf 10846928735012479320070) (lf 9150621006130030886998) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 1663051) (lf 2023635)) (node (node (lf 5436088337) (lf 8486484142194890063896) (lf 5436088337) (lf 5436088337)) (node (lf 11879702695) (lf 7674584201973245181964) (lf 11879702695) (lf 11879702695)) (lf 1080978823360118928) (lf 3244321)) (node (node (lf 7896026205551489900678) (lf 9150539918246993887276) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 135801968320663) (lf 8560181070686570725444) (lf 135801968320663) (lf 135801968320663)) (lf 122610245066907) (lf 3408225)) (node (node (lf 10805829787) (lf 8265105215404137693238) (lf 10805829787) (lf 10805829787)) (lf 35738356162593) (lf 135805189808295) (lf 1116991672695062580))) (node (node (node (lf 352267) (lf 6862891440528599253016) (lf 352267) (lf 352267)) (node (lf 15637815463) (lf 999876090942701580) (lf 15637815463) (lf 15637815463)) (lf 12249124497688531386380) (lf 16577781943)) (node (node (lf 10134659219) (lf 7084360458003596869660) (lf 10134659219) (lf 10134659219)) (node (lf 11879702701) (lf 8191291194421656813580) (lf 11879702701) (lf 11879702701)) (lf 117112082825364) (lf 3244337)) (node (node (lf 204809) (lf 8855256909476329340980) (lf 204809) (lf 204809)) (lf 1405158271735988248) (lf 6510338139) (lf 3252619)) (node (node (lf 87046201075363972919787536) (lf 9150566947541339553850) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 13624729795) (lf 16712081641) (lf 1116992771199516679)))) (node (node (node (node (lf 1106053) (lf 1008911876090232843) (lf 1106053) (lf 1106053)) (node (lf 2617548835) (lf 9150539935839179931724) (lf 2617548835) (lf 2617548835)) (lf 98531217821735768159698950) (lf 132507192058031)) (node (node (lf 647185) (lf 6863008534118911098904) (lf 647185) (lf 647185)) (node (lf 6862972516324592599178) (lf 6051198665889813790732) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 7449862223) (lf 3482023)) (node (node (lf 117108525703317) (lf 8265105201110486532124) (lf 117108525703317) (lf 117108525703317)) (node (lf 12550840499) (lf 8560145016600784257046) (lf 12550840499) (lf 12550840499)) (lf 8120885333) (lf 3309887)) (node (node (lf 6862900449933387776138) (lf 9150539922645040398388) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 4362575925) (lf 53332689952801) (lf 864774700399067160))) (node (node (node (lf 4630585349) (lf 1117009265149542484) (lf 4630585349) (lf 4630585349)) (node (lf 11611185315) (lf 8486511196778003169364) (lf 11611185315) (lf 11611185315)) (lf 581641) (lf 132506789224625)) (node (node (lf 1302663) (lf 8265006119719660945432) (lf 1302663) (lf 1302663)) (node (lf 1433647) (lf 8781325796003048243212) (lf 1433647) (lf 1433647)) (lf 7583965261) (lf 3293463)) (node (node (lf 84023517546404981246148614) (lf 6863008545114027376684) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12148048020) (lf 8781505954281794551846) (lf 12148048020) (lf 12148048020)) (lf 8120967193) (lf 3342673)) (node (node (lf 720662262378037388) (lf 7896071254737473241142) (lf 720662262378037388) (lf 720662262378037388)) (lf 106115691372703) (lf 61029942616103) (lf 819749693805658123))) (node (node (node (lf 1237127) (lf 1080987064931844192) (lf 1237127) (lf 1237127)) (node (lf 88859811120685952352403462) (lf 9150593986731289870426) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 12175256455500754599946) (lf 991349)) (node (node (lf 11879456909) (lf 9150593950447406153752) (lf 11879456909) (lf 11879456909)) (node (lf 12819226795) (lf 7453250294686092181516) (lf 12819226795) (lf 12819226795)) (lf 6107603027) (lf 3211559)) (node (node (lf 18143619768329) (lf 9150566939844758159404) (lf 18143619768329) (lf 18143619768329)) (node (lf 1107986125593821334) (lf 8560289158177139441734) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 1843419) (lf 3424615)) (node (node (lf 10671579287) (lf 9150566945342316298294) (lf 10671579287) (lf 10671579287)) (lf 106115624206496) (lf 1108013067185733798) (lf 864791193073483830))) (node (node (node (lf 1400971) (lf 6641602569237720039448) (lf 1400971) (lf 1400971)) (node (lf 15637717129) (lf 5903624711100845686792) (lf 15637717129) (lf 15637717129)) (lf 114912724082829) (lf 991337)) (node (node (lf 10403111059) (lf 6863008536317934354460) (lf 10403111059) (lf 10403111059)) (node (lf 12953460909) (lf 6272568606372032331796) (lf 12953460909) (lf 12953460909)) (lf 5839052823) (lf 3391797)) (node (node (lf 88520954912905) (lf 9150422829054728552500) (lf 88520954912905) (lf 88520954912905)) (lf 11584834534455804051498) (lf 6376087639) (lf 3375485)) (node (node (lf 123708011454623) (lf 9150666026733141884986) (lf 123708011454623) (lf 123708011454623)) (lf 1613893) (lf 16040681643) (lf 864793392096739386)))) (node (node (node (node (lf 1204359) (lf 1116998268757737479) (lf 1204359) (lf 1204359)) (node (lf 11208532131) (lf 9150566957436944203852) (lf 11208532131) (lf 11208532131)) (lf 963883583311200390) (lf 1974385)) (node (node (lf 647179) (lf 7896026202248525037592) (lf 647179) (lf 647179)) (node (lf 59926403915789) (lf 7010429357724455305228) (lf 59926403915789) (lf 59926403915789)) (lf 16040730831) (lf 3260681)) (node (node (lf 99516339626117) (lf 9150566931048665137180) (lf 99516339626117) (lf 99516339626117)) (node (lf 12282388643) (lf 8191291199919214952470) (lf 12282388643) (lf 12282388643)) (lf 6510272537) (lf 3211591)) (node (node (lf 8043618172539877081226) (lf 9150566944242804670516) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 4094074909) (lf 123710025113761) (lf 1008889885857349639))) (node (node (node (lf 13221568645) (lf 1008923970718318603) (lf 13221568645) (lf 13221568645)) (node (lf 1417381) (lf 9150666041026793046100) (lf 1417381) (lf 1417381)) (lf 5436383241) (lf 132506722107568)) (node (node (lf 1695903) (lf 8265060162915189489688) (lf 1695903) (lf 1695903)) (node (lf 7449485359) (lf 7453178237092054122508) (lf 7449485359) (lf 7449485359)) (lf 101553901350691461298487312) (lf 3277083)) (node (node (lf 118207768879251) (lf 8264961094718503436332) (lf 118207768879251) (lf 118207768879251)) (node (lf 3691307031) (lf 8191210149419573297200) (lf 3691307031) (lf 3691307031)) (lf 1558297154224275530) (lf 3359067)) (node (node (lf 4228128799) (lf 8855301946572114755638) (lf 4228128799) (lf 4228128799)) (lf 864796144299327662) (lf 108203214782563847118569510) (lf 864790093561856052))) (node (node (node (lf 9739988966106397196292) (lf 1117015860944044043) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15503646887) (lf 9150666047623862812768) (lf 15503646887) (lf 15503646887)) (lf 14698537163) (lf 8121147495)) (node (node (lf 14026940553) (lf 6641602571436743295004) (lf 14026940553) (lf 14026940553)) (node (lf 16040583343) (lf 7453340366678639755276) (lf 16040583343) (lf 16040583343)) (lf 14295916691) (lf 3326247)) (node (node (lf 1677910025) (lf 9150666019036560490540) (lf 1677910025) (lf 1677910025)) (lf 8120623157) (lf 1843413) (lf 3342703)) (node (node (lf 14966579351) (lf 9150620988537844842550) (lf 14966579351) (lf 14966579351)) (lf 12953452704) (lf 7584161895) (lf 963870384875814966))) (node (node (node (lf 95118293082253) (lf 8264916047727113371672) (lf 95118293082253) (lf 95118293082253)) (node (lf 127554490237064) (lf 7010438362724686807048) (lf 127554490237064) (lf 127554490237064)) (lf 114912724033677) (lf 2040040)) (node (node (lf 14161240211) (lf 7084387479601361141788) (lf 14161240211) (lf 14161240211)) (node (lf 132504104607917) (lf 6493974571253223391252) (lf 132504104607917) (lf 132504104607917)) (lf 135804653068487) (lf 3211577)) (node (node (lf 84122707067016) (lf 8043645206227906461748) (lf 84122707067016) (lf 84122707067016)) (lf 105015911276715) (lf 123710025162959) (lf 3473789)) (node (node (lf 106113677893777) (lf 8265096213702441074752) (lf 106113677893777) (lf 106113677893777)) (lf 13758931139) (lf 15973564586) (lf 963872580610506763))))) (node (node (node (node (node (lf 155659) (lf 918839882200645643) (lf 155659) (lf 155659)) (node (lf 123708011454609) (lf 9150566950839874437184) (lf 123708011454609) (lf 123708011454609)) (lf 954875284410613892) (lf 7584211047)) (node (node (lf 6346382602072256233604) (lf 7527082313574408159256) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 10994466657705893576714) (lf 8191246156226359771144) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 6376005711) (lf 210014640652350)) (node (node (lf 46732801155093) (lf 8043645193033766928412) (lf 46732801155093) (lf 46732801155093)) (node (lf 8855301943827497320592) (lf 7305658333195195957270) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 999917328870719638) (lf 3391803)) (node (node (lf 32437539397651) (lf 8265060178308352278580) (lf 32437539397651) (lf 32437539397651)) (lf 104466155389082) (lf 1008928926708973726) (lf 3408255))) (node (node (node (lf 1597579) (lf 1035940071326973963) (lf 1597579) (lf 1597579)) (node (lf 12013887651) (lf 9150666036628746534988) (lf 12013887651) (lf 12013887651)) (lf 581701) (lf 13577312605488510992464)) (node (node (lf 1187979) (lf 7896044216647034552344) (lf 1187979) (lf 1187979)) (node (lf 97318390292645) (lf 8191020978444014092300) (lf 97318390292645) (lf 97318390292645)) (lf 16040714439) (lf 3260687)) (node (node (lf 7822230218758660702340) (lf 9150666010240467468316) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1482805) (lf 7674611231267590848538) (lf 1482805) (lf 1482805)) (lf 8120967253) (lf 3195211)) (node (node (lf 18143888187405) (lf 9150620987438333214772) (lf 18143888187405) (lf 18143888187405)) (lf 4362592311) (lf 1900740) (lf 1116976278524854283))) (node (node (node (lf 13221666949) (lf 1035947767908483083) (lf 13221666949) (lf 13221666949)) (node (lf 11611185285) (lf 8855446079352376918102) (lf 11611185285) (lf 11611185285)) (lf 663561) (lf 974899)) (node (node (lf 3288473609) (lf 9150539907251877609496) (lf 3288473609) (lf 3288473609)) (node (lf 7449468967) (lf 6493974566855176880140) (lf 7449468967) (lf 7449468967)) (lf 132506252353681) (lf 3490077)) (node (node (lf 118209782210711) (lf 8265060173910305767468) (lf 118209782210711) (lf 118209782210711)) (node (lf 105015642742935) (lf 8191291221909447508030) (lf 105015642742935) (lf 105015642742935)) (lf 14967070923) (lf 3539291)) (node (node (lf 4228112407) (lf 8043735279319965663286) (lf 4228112407) (lf 4228112407)) (lf 1581121) (lf 135805726941383) (lf 981883680853491723))) (node (node (node (lf 1138699) (lf 6346382606463792283672) (lf 1138699) (lf 1138699)) (node (lf 11208532105) (lf 792710508083281932) (lf 11208532105) (lf 11208532105)) (lf 44535388921869) (lf 16712130775)) (node (node (lf 1204243) (lf 9150359765465805717532) (lf 1204243) (lf 1204243)) (node (lf 11216124835161333678124) (lf 8781541968785162420236) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 12544308434414017740820) (lf 3522861)) (node (node (lf 2214797321) (lf 8043600170231632674868) (lf 2214797321) (lf 2214797321)) (lf 8120705077) (lf 1679517) (lf 3482023)) (node (node (lf 87045020344130017658339344) (lf 9150503897146556252218) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 13356277955) (lf 1908967) (lf 1008906378532012043)))) (node (node (node (node (lf 548883) (lf 963875879145439243) (lf 548883) (lf 548883)) (node (lf 8265006124671624773776) (lf 8855473088855513284672) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 6912925767) (lf 16175194319)) (node (node (lf 139275) (lf 8486313005409049673752) (lf 139275) (lf 139275)) (node (lf 12550774955) (lf 5534689831825006821388) (lf 12550774955) (lf 12550774955)) (lf 7449731147) (lf 3195139)) (node (node (lf 99516339626131) (lf 9150503880653881835548) (lf 99516339626131) (lf 99516339626131)) (node (lf 3557187603) (lf 7305766419586253045782) (lf 3557187603) (lf 3557187603)) (lf 9076798001593970114710) (lf 3162431)) (node (node (lf 87421711769747) (lf 8265096207105371308084) (lf 87421711769747) (lf 87421711769747)) (lf 4094124085) (lf 1843297) (lf 810731504870522904))) (node (node (node (lf 7158066364012550996100) (lf 1035944469373550603) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 29140078338053) (lf 9150548947436481200212) (lf 29140078338053) (lf 29140078338053)) (lf 7047094343) (lf 132507192074449)) (node (node (lf 1695889) (lf 7527136356769936703512) (lf 1695889) (lf 1695889)) (node (lf 96768634470540) (lf 7010438364923710062604) (lf 96768634470540) (lf 96768634470540)) (lf 7583965263) (lf 3211543)) (node (node (lf 30238650343447) (lf 8043591158634331406380) (lf 30238650343447) (lf 30238650343447)) (node (lf 12148162724) (lf 7305766428382346068006) (lf 12148162724) (lf 12148162724)) (lf 8120868889) (lf 3457357)) (node (node (lf 10478020867438799912972) (lf 9150422830154240180278) (lf 10478020867438799912972) (lf 10478020867438799912972)) (lf 106115691405487) (lf 15570862244) (lf 1008892087766876188))) (node (node (node (lf 319495) (lf 1117012563684425818) (lf 319495) (lf 319495)) (node (lf 10847144907794593103878) (lf 9150666042126304673878) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 99739700883462732043010058) (lf 2023603)) (node (node (lf 5436219409) (lf 9150566928849641881624) (lf 5436219409) (lf 5436219409)) (node (lf 12819243183) (lf 8191102043237306908684) (lf 12819243183) (lf 12819243183)) (lf 1080987069898670224) (lf 3277089)) (node (node (lf 7896026205551422750854) (lf 8265105209906579554348) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 855784546461073558) (lf 8560226106682844512324) (lf 855784546461073558) (lf 855784546461073558)) (lf 122610245001371) (lf 3514795)) (node (node (lf 10805829783) (lf 9150548930943806783542) (lf 10805829783) (lf 10805829783)) (lf 4362477601) (lf 1108016365787996358) (lf 1116991671687872523))) (node (node (node (lf 614411) (lf 7084252369413516525592) (lf 614411) (lf 614411)) (node (lf 15637733513) (lf 1044957167193227358) (lf 15637733513) (lf 15637733513)) (lf 12249124496039062568972) (lf 16577650871)) (node (node (lf 10403094675) (lf 8043591149838238384156) (lf 10403094675) (lf 10403094675)) (node (lf 12953460911) (lf 8560226075896518934540) (lf 12953460911) (lf 12953460911)) (lf 1761367) (lf 3260721)) (node (node (lf 88520954929301) (lf 9150404814656219037748) (lf 88520954929301) (lf 88520954929301)) (lf 1405189058732671000) (lf 53332690034719) (lf 3449251)) (node (node (lf 88521357631641) (lf 8855446063959214129210) (lf 88521357631641) (lf 88521357631641)) (lf 14161600707) (lf 1974505) (lf 1116992772206690358)))) (node (node (node (node (lf 1204357) (lf 1035933476472012864) (lf 1204357) (lf 1204357)) (node (lf 2885984291) (lf 8265105227498765598796) (lf 2885984291) (lf 2885984291)) (lf 118211393151171) (lf 16040911055)) (node (node (lf 90119) (lf 7084369463003828371480) (lf 90119) (lf 90119)) (node (lf 1417261) (lf 6124985642184786214924) (lf 1417261) (lf 1417261)) (lf 14027448523) (lf 3383707)) (node (node (lf 99516071190661) (lf 8855401011470265925660) (lf 99516071190661) (lf 99516071190661)) (node (lf 12148170915) (lf 8781505945485701529622) (lf 12148170915) (lf 12148170915)) (lf 5839167513) (lf 3350935)) (node (node (lf 8043492070650799079562) (lf 8265105214304626065460) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 4362575917) (lf 6510223393) (lf 864774695634010123))) (node (node (node (lf 9463472261) (lf 981902375571374166) (lf 9463472261) (lf 9463472261)) (node (lf 12148056227) (lf 8855446078252865290324) (lf 12148056227) (lf 12148056227)) (lf 7047012361) (lf 132507124957392)) (node (node (lf 1433735) (lf 8486367048604578218008) (lf 1433735) (lf 1433735)) (node (lf 3288719403) (lf 6272586616372495335436) (lf 3288719403) (lf 3288719403)) (lf 62128917192781) (lf 3326231)) (node (node (lf 84023517546408279848181766) (lf 7084369473998944649260) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1499191) (lf 7674737338654227218470) (lf 1499191) (lf 1499191)) (lf 991257) (lf 3391829)) (node (node (lf 1302559) (lf 8043645207327418089526) (lf 1302559) (lf 1302559)) (lf 105015911309487) (lf 57731273252903) (lf 1116987273641295883))) (node (node (node (lf 1368199) (lf 1080987063388209163) (lf 1368199) (lf 1368199)) (node (lf 12282290339) (lf 9150621008329054142554) (lf 12282290339) (lf 12282290339)) (lf 13893214411) (lf 958549)) (node (node (lf 14026940557) (lf 8855473066865280729112) (lf 14026940557) (lf 14026940557)) (node (lf 16040452267) (lf 8191120057635816423436) (lf 16040452267) (lf 16040452267)) (lf 6107619411) (lf 3227943)) (node (node (lf 2214797335) (lf 8855446056262632734764) (lf 2214797335) (lf 2214797335)) (node (lf 1107989974220062870) (lf 8781650092559614853200) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 1794261) (lf 3244399)) (node (node (lf 12819095707) (lf 8486511180285328752694) (lf 12819095707) (lf 12819095707)) (lf 12953567408) (lf 1108016365720617126) (lf 864791188308672523))) (node (node (node (lf 1663115) (lf 6715389545532692463640) (lf 1663115) (lf 1663115)) (node (lf 15637815433) (lf 6272559592575707807752) (lf 15637815433) (lf 15637815433)) (lf 13758980293) (lf 16712122600)) (node (node (lf 12013723795) (lf 8043600157037493141532) (lf 12013723795) (lf 12013723795)) (node (lf 11879686289) (lf 6272586620770541846548) (lf 11879686289) (lf 11879686289)) (lf 52232641372183) (lf 3424565)) (node (node (lf 720660063086346376) (lf 7527136372163099492404) (lf 720660063086346376) (lf 720660063086346376)) (lf 11584834534455804051482) (lf 6376087631) (lf 3391869)) (node (node (lf 88521223381137) (lf 8265060184905422045248) (lf 88521223381137) (lf 88521223381137)) (lf 46734412128323) (lf 1949898) (lf 864793392365174842)))) (node (node (node (node (lf 1335431) (lf 1116998269764829248) (lf 1335431) (lf 1335431)) (node (lf 11476967587) (lf 8486511192379956658252) (lf 11476967587) (lf 11476967587)) (lf 1035941177349128326) (lf 62129856913489)) (node (node (lf 385055) (lf 8264961083723387158552) (lf 385055) (lf 385055)) (node (lf 90673421238059478307651620) (lf 7231790286609372577804) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 13893198023) (lf 3293449)) (node (node (lf 117110136283269) (lf 8486511165991677591580) (lf 117110136283269) (lf 117110136283269)) (node (lf 12282388627) (lf 6272613645666841002010) (lf 12282388627) (lf 12282388627)) (lf 991319) (lf 3227975)) (node (node (lf 1286173) (lf 8486511179185817124916) (lf 1286173) (lf 1286173)) (lf 4094009373) (lf 15101206689) (lf 1008889888475185176))) (node (node (node (lf 10000375941) (lf 1035945568885194763) (lf 10000375941) (lf 10000375941)) (node (lf 12148056197) (lf 8486484176279750525014) (lf 12148056197) (lf 12148056197)) (lf 860229) (lf 974965)) (node (node (lf 1695919) (lf 8855355973274968883224) (lf 1695919) (lf 1695919)) (node (lf 3154468903) (lf 8191048000041778364428) (lf 3154468903) (lf 3154468903)) (lf 123709085573325) (lf 3326235)) (node (node (lf 100615985504407) (lf 9150404810258172526636) (lf 100615985504407) (lf 100615985504407)) (node (lf 34638307581975) (lf 7674737351848366751806) (lf 34638307581975) (lf 34638307581975)) (lf 1558297154224275482) (lf 3391835)) (node (node (lf 6375612447) (lf 9150449851752004452406) (lf 6375612447) (lf 6375612447)) (lf 864796144299327646) (lf 131407277777095) (lf 864790088797028363))) (node (node (node (lf 9731907717) (lf 1080990361923141643) (lf 9731907717) (lf 9731907717)) (node (lf 127005875298467) (lf 9150666050922397696102) (lf 127005875298467) (lf 127005875298467)) (lf 14698504387) (lf 974951)) (node (node (lf 11879587985) (lf 6715389547731715719196) (lf 11879587985) (lf 11879587985)) (node (lf 1450033) (lf 8191210129628363997196) (lf 1450033) (lf 1450033)) (lf 14698602707) (lf 3162411)) (node (node (lf 204823) (lf 7084369478396991160372) (lf 204823) (lf 204823)) (lf 4362526745) (lf 1843405) (lf 3375473)) (node (node (lf 14966841503) (lf 9150666024534118629430) (lf 14966841503) (lf 14966841503)) (lf 1597507) (lf 8121032807) (lf 963870381587218443))) (node (node (node (lf 112711552868493) (lf 9150359763266782461976) (lf 112711552868493) (lf 112711552868493)) (node (lf 127555161342088) (lf 8191210127429340741640) (lf 127555161342088) (lf 127555161342088)) (lf 13758931085) (lf 892989)) (node (node (lf 7748434236364146507923) (lf 7896044218846057807900) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953460881) (lf 7010483405318030360596) (lf 12953460881) (lf 12953460881)) (lf 122609976533143) (lf 3227961)) (node (node (lf 87971199107208) (lf 8265006135112823734324) (lf 87971199107208) (lf 87971199107208)) (lf 105015911211163) (lf 123710025162911) (lf 3506557)) (node (node (lf 123708011454621) (lf 8486457142587358347328) (lf 123708011454621) (lf 123708011454621)) (lf 14295802051) (lf 7584194637) (lf 981886979388424203))))))
set_option maxRecDepth 524288 in
private def p25721 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa5603a829496ef01d45bb441f80b2107a0a4c0550291053602a814c829f01540a7408980e20222045c0710115052e02a814a96d701cc5b5419780e6065a0cac0730329066e039819a88430164210442380b2108a20ec05908392e861f68ba096cb015c5b24c49806e03440324c2985ba30d25f6cc2900b905be0e7805502de2fb2372c7670dc9302602a81cf02e60522399c2bb01960f3417246e186721b5a350cc090dc112f60e1804f067e3122052c0a5090e165435087710d961ccc0f682e30979314e00e802b083d109602c84248e2b1d2438a46d7858a013c0e186d718a5308e19e86da96130ce419d8b088e571c5c39541e9819601bc611859703d21a82643c07303b231d2642c1cf0181320e09d80fe985f30bc1444c81807a2e1a631c04f18c531fe06c8064814b033c24380a498fb17745e046a78d4e0292611c483184531ee027833f17f931e60718c778932030263ac0e318e7126c0604c7185e2030236bc6d70e2131be0258bdc98db01b46124c6b89de1632155c0570555310662081ec98d30f9422a4bfd97fa02925f0c2bf17c1319e0718c648e3b1c74393c7730e4d319603a82cb0181318e19c825497ff02945ff813298c3015c16680c098bf0cfc36d4c5d867e3092355c6ab0149316e0258155026531661f485a698af0a641724c4382aa310a62ac6a101492f8e5f1824e989f012c6274c5386e60eaa628c69b0dd9313e019805c989b055406282b90db52fae1e682ea8db7012c60587490db60934006800517d5302e025869f0d6a302a5fecbfd04a51c4e3ac871297df02945f781ec9897300435d46a380260294351868e8e4b1c5c3924c299852079a624c0eb02610a161b98284988f075c16783c0988b01b414247078ef21c1a621c04b018a06ec0f381311883300436642ab8b8a108a043c07101aa0aac0434c3f83c20f6261ec3a107b130ee3c3873f8ef21cfa354c6a901491cde3bc87368e0b044c19846978d2e1c1236bc76d0dae2f8261cc1d7078930de18883a906ed1dd63ba8680986b12740604c3389521622608c0d1182130c61438c2f814a1a8c37046df8ee21b7a616c2190b720952615c76d0dad30a6366869b8eda1a6a613c15503cd309602680a517fe04e2611c0cf014930863c2870496f302f41e247698dc23024174464b8c961a045bc8768983f1e0c3444c1d8caa2f3c3c1c68116f21e0a3bdc77b0d01021e020808698371b5460cc7730dc12ff65fe86d6982f07fc1ee4c0d809e303260ac5ef0c71304e11e82ac982301c401b80868d4b1a94052471f8eda1c7a607c6db0e921c8a606c219049d1ac61f284f708291a460ad8bdc82eb00e40ba468d809a031c0ad80a50d421a9434686910d321ac4605c05d000604c2604c7730dd5301e03b8c05892e0302601cbff01491bc637880a498031db43584bdf81960f3c5ef4bff8d622ff63b686a48de31a9c5d781308d271a4c37846ad8ee21ab25fdc04d006603140aa8bdd80ba02945ee86988d7b1d6435e4bf987ea16b25fbc1c102610196029806497eb0f3c17246d38ee21b4a35cc7730d711a8e3b986a283d31a3436581e897e7013c1e7824d03ce1b4c3b886ca97e3079c0528bef97ba1b2a0ccc07303312fb607681488d671acc3ac86d897d704c402e8be98d5a1dc434c4be78d261b6a5f2c2d906a92f8e36d80a50d261aa20cec07303392f8610c824c833b03d40ce4bdf85ca02943748bdd8ee21a825edc0ab015a0f123b2c6290d2b1a543b24bd984820cba1dfc07303390ef61df80bb07790896112865297af0c045e64bd580c605fa5e9c14306a92f460c481a8979f196c34446f58ef21bd25e6c1e107b92f1e18983308b331a042cc8bc70eed1c6633486788d2f1a5c38c4bcb8cce19e25e4c6630d112f1e3bc874c8ed71dac32547398ede1ce25e2c0fb0ca51cf63a2874f0e151bde3c2873c860b1dbc37b42f3860a0bcc0604bc385aa0a525e0c6850c4e13463c187850ebd132626480af09a12efe00b802b080d0886110821f07112ef627f84f901fd2eee19680f1024114361f6850c977303b40904bb795122a2c2198a84976b0ba45d9c6d30ee21ba2387c7710e1d082e05780bd04152a26222842d15112ec602c841f0cd610720bac05301b205d403247218e422ebe3ac86b2975b107c5d5c5c30ca52ea618a832e974f074c2c44ba5816602e40174ba38442194a5d0c059093e10725cfc6670b092e7625480c08cf7199433d4b9b890612f25ccc02b07d604a41968652972f15b42cc4b9581b2073c0b9820a842702a405a820e841b084c055820c97270b4430d450d80ee127c23045078a1a19342834b918a12141c3358b8e970b01dc1f48b84971f12642c3c05907ce107a2c2c587017a16125c6c1d30b3a2e2e24d85889713014c24c841e970f014c06e8064970b11cc24b84609707126420e4b8189c2138c3288b7f865e08de1248237005d2df629e8b7b8d021cf45bcc7850ee92dde111829496eb0a7c5b9c6810dca1d9c3be4b718ca2193412e835496df172c5b24b6d8f0a1e0a5b5c0fd032d28b65168a370a2a291a516c51b0a4e28b226ec4db09ba00ba5b4c60105c618b25b3c31107460e341ba4b6584460b4c1314b6389ae14f25b0c5ff08d1280e28f85311405273628f853113992d7e502851914192d761718601053d2d6e25a84b91445) (q (ReplayFast.packedGroup 6 0x13843294d93857e09526c8c1c70271363e20280450b59363626c8d8b8cde194a6c4c1d11a5936161cf8d849b0f16a42d38049104d3616301807b1b071a3c39784709b0319bc2824d7f863204441994d7d8ada14f26bdcbb70eb535e604282ae9aef010c0464d7587ae0b7c3144af980e201d457c4d73840a0f62586cb1706722c326b8c4b50c4d35be102817a9adb0c046b5c20507b935a65b686869acf046c6854d658c1a18e2562c5d9034f09042d441a38d021b240d641a180ea069c0d081a3034a2bea0d0c1a700e201d454c81a11589358e34786950c4d35863b2868e95ef0c041eb41a780e201d40398ab7163e069c57b4d5f80ee17ea6aec7830d0d3546038807505fa0aba591c68f0d2a18aa57cc23905612b2657c8d5115fe06945644af995f22c8a6adc5ff0eed3566120827c9aaf15b429f4d5580ee354e03a85fa95f32be40d38ab89aa306840d18a9c844f089c329471d89160f9420a871d08a9353e24783e50b7210526a6c0eb17fd352e037848d0e35352616281cb0d49351e08b83349a8b075c1bf81949a87197c3434d4181be34fe0e880c09a7b037c0e980c09a77129c2114d3985960a9c69bc21f052934ce02a8d3288cf119c2328a9e82bb05745474d35987614fa699c0590a0d34c607080d315492c0615c82bd160134be2e582629a5b01d416a80c081d303a40758a909a5703ec1df4bff809a2ffa694c049005d349e33686529a4b0bec03f82ae9a470adc17286a11889348615b821705320a1a68fc62305d5211e24f8846980706ec60181369a3b075c1bf82d5077530fe1d08c3e9a37081468b4d1983f2345e17a83dc9a0b19a4676412b81de0652092c12b002e0492430c245065d217e16a83c290a70e3468b484787da107a41fc6570d1d11d623a84c8905f1a3c34a862c904f0fa420345ed8bda16a23a1c5ed0cf911ae235882f1a0a21842898bcb107d11ae682886100d601bc0348557108e158c2ae882710a612cc2a087430e5e11b423585ff07ea217c2f685a68a8b15d42a24d17874a0de268ac24506693416682853110a5344e0a18d118cde143a687c66f06a5343626c84ec9a17090419a4d0996e60a8a683c5a90b4e01241f584069a0b14ac2ae882e9a070c4c1994d01880216b267fc66f02860d4a67ec28f071107fe0ff83d899f719bc0a185088a8315b42a04cf986020f7267bc2d5078133d625b85ff08d933ce17182a099e304240d64cef85fa0f72676c5ed0ced33ae14785f899d31d142a14ce7851e0e0a672c30b06f52cc617a83d6962301ac0348399035707940d54b0996222c2419e8b3099c7126c26380c099c313542a14c3985aa0dfc61c4cdf809e1c8c38f8be70d4a3376004824e99b7010c0444cb381c232ca66cc1d301c231ca390c04d09ee1ac4390813899af0aec1e683aa99ab0aec1e686a90e2a0eaa01bc03701112c465848b1099a703d46044cd1867604c2667c0fb062a06523b4c299042e1da2666c4f30271171e2e3865299970fbc3294c2f80da0b041b98c2e99932fec2034cc787a607441e04cc5894e107a661c313065d33062528424997f01540ed80c0997b07740a44cbb867a04c265cc33d17c132de19c8be0990b01546424cb5817e132a659c59d041d32c61d880c0995f0b3c0ef8c74973b077c5ce4cad824604ac078832e9957183c0604ca981da053a653c049080d30a60ed8055185132962d8841e9947052c015841c9943005c0324c9f895231a264ec3e70839326e15c85b50c42182a5cec2dd1739325e2528c9699331acc1294c9789fe108a64ac3710789324e19e8bf699230c2c1ba4c8f89fe1072646c4990995322e1f38406976b0ae42da8621176a093a63cc4f7027131a616e861a98b70f9c2124c55894e161a626c2dd094e03023b4c2b70ed20a1a616c371078e0eea5fec03b18fd2fee1f5865297e701745f48bf697d71e0c3424be381c2132a5dbc7310eed2eb601d8064973305545fb4357852e1cca1a7c34f0c9e0d5a5b0c67506dd029606780a496bf032c5f94b5d809e2f8a544c04f17f91e1602c8bac8f03011c5cc477f83762fea142c06d05091df615d8bea8ef301bc634477380a230b2358c48d0d611dc62ec8bb68edf280c5af476d80b231e23b5c1bb18b51d9e0dd8c4c8ebb111c544405d80960172126c04f04990a1e0368286831b01ac0c6445180de114220ac05108290946027825084ab013c12a424f809e093a129c04f04a504e60268138826701340994135809a04d209bc04d026d04c60268130889f01bc227445380de114a3adc4b716c10cae32c832a89cf195c273428980da0a2222ac06f08a91d661cb8b5c8eab1dbc3b547518ede1d523a7c7790ea11b0e3bc86c28b471db42d146ff8eda1bfa38dc77118a91c3638d870c8df31c6c37c46e78e361b9a364c71b0d911d163a787448e771d3c39d47318e9e1cc2363c74f0d8d1cbe3b3872e8ea71e143a947178e2e1d723a5c7170e951cd638b87348e931d243ad47038e921c0a380c7590e011b3e3ac86ce80271dcc00946818f021a023bbc77f0d011d463bb86808d1f1df434045a38ea2168a009c68f00252fb6062804b17d932261b981c305820eaa5f0c04f17c12fde075804d17ed0aae24c82aa978701d45e14bbb808a2eea5c1c0591705118603b8460811b01c40464b6f80ae2dba131c05704c5) (ReplayFast.packedGroup 6 0x9fa761c89312de0d7c4c24ec18bc217744d34ebf8a6614644454ebd870a0e1c03a8eb69d7701cc03a8386919314dc28f88c89d7312d46c14eb786420c8c0174eb59d6a0f1c746835906ca228275ace8d137e0d6c45d4e9d872a3a72759c35b0f493ac619086529d5f19b412e85e70ba1274e1ae89d29bf30eb46fc467b8aea19ea756c49d099d26e672b835d06ce26e2755c5d50ba23aa6253841c9d4f0d744e3453d89ae14f2752c4b700f611b2751c3ad07b13a862b68c1e9d3f1b243404e9d8736250a74dca0706ca233a74cc39b11cd3a5e4ea83a7140d3a561ca839b1289395e72b8a0c9d2715d42b68a4895832b045034e9186d6223a747c931072e25fa746c36706ba0da444b4e8b888a10fc2198b4a9d130d6c4e141ab80f606aa743c2330b513a162f185a69d070d6449f4e818cd6194a73fc36312bd0e2e18d838a9cfb135473dc4d31485399673288dd072e23b2470c395073a0e6c4704e7989ee2a9a73bc36711f539d61d68af69ce717bc31e4e71845616a2737c66719d939b617983dc98e30c0c6384e6b8082023233bc64f0ced39a61f886529ccf17bc31b446f80f611ba732c39f073224b2731c4ab0c79398618d83ad0709397e03d8d089cbb01ec3bb873108dd396e1f48e598bde169a725c4070b593906020808892c7258c4ca8e4b1401258e72089629cab39541954e2786ce389a72bc35913b5395632484e69ca70d644e14e518bc616a231dc4970c75393e1d083d69c9b19ac2e74e4b86b2272a713c35911f52b061ac89d4957701a40358ac31576389c23585b30be22b022ebc66b0bad22d61b488b48a7b15d429e4e1f8cc215d460f4e099c12387c724c81f06ba1f52723c1d7078139161ca838f13c9390e1b38369116139061b3835d136526de1ae89b69c7f0bd41594e3d89c200ba71dc23d0b5938e61b089809c6f198c1d3868692c725e41b089629c6338c44bf496786c2259a0f7c1ef0181283e1b38a0e9c6b0d4c0ea80f5032d38ce11585ac97f308ac5fc4e3186c225a2717c39d072a242a716c8f307322612713c5e51c4d38ae2f285a69c53197c30386849c4f19942e74d7d89aa35f2712c02f06461dc627186528ebb1dc43ae4e238aea2912710c3050e8118ee251863a9be337c40bf4ce5871e339270fc3671c3b0d643f74e1b8806386612385ac9c2f249c0848a3c9c2b195432b89949c27181c6a14e07871e0e744804c03809a300a4b8ce0712e20e4c4764aff85fa0f5a57ecafd07922bfa4b6c98312da0d844d44e11839a083a707c3a107b52206449888506c2220247ec38f073a0e5447e4e0d8cae0e7408481a29c17149c28889989c131ef43e683610f71381e1cc838d11d530be0e18c2e9b3b0aec6ce4d1f819e347a6a4c04f1a912fd60658bf48e4307243904bd187262f426cdc1c51b3533360e48ccc9a830b3c6a04cd1838e33422a2c4d70a890a1616082848efb032c3be4e0589161de23b9c2c30ee51ac602886b087c7120c1f14ddf83b2377a6e7c1d91b9d37262ae8dc89a5f0b6c6974e03874e2f22659c1d3196538061c78e008a9b07642a64b7785a62dda700c06b00da33926ffc2d7018137f616f83da9bf72dcc1504df986360d4233dc6610d0917ae2f5867a9bef0cf46f74df58ca20d526f9c315070937c60a68ca903011cce14c87329bdf08541264ded895237ae0ef85889b2708646c94de9871e0e344424d4d808a04a2482c38d07262412545c36b06ce220a539c39d073e24ca0b2c16514e51dc66a687708ebb35343ae8a8a9a9b10d46a6454d81fa1532232c6b3026d034610a82c5049900de0688036889f0f9c5c143e387c611942274de787120f126f2c5bf1989378e16283391511154607e8551077d37860b380c500b9377e250854f0b11377622c85f69bb708741314dd9851e0ab2625cc4b0319375e28b851d0a4628e26eac03d00c920b66ea882d0a3620aa6eac5270a2a20ea6d5c5b91b5506c60d880889ba708546d84dd1833e35126e7c54f032d37360dd80cb17fd372e19b8d1c9b93015402c8507017202d42ab85889b8f07246e2c4f70265370e19f87669b831944327850e9b7f031c15c871b17fe1a64001805c9b7b08645ae4c0d857e3032007c00f08293536223844b16a52d561628c5e951b2a4c0dd8a8e950f1ab409847e9838235322f9c5f30be219dc3f48a8694eb01540298a74950f01640298a8d16aa11245434a8d886210bc5464dbb8cce19da6dcc17f02fa044c1094b3b817202d402c80550b1636ec2c4479f8f3e1484299883a8f3f1e7c28c879a963b136428547e9817202d4333858a8be719e46dc80b901521994334867d0be6133c59d8b1d0fd136ee26f850a9b7302e405a8bcb0b1529e60af8a7894eb058c53a816115e7055c5394a7580aa058c029815394f2054c53a416382ce058c0ad8af296af09543598138967716c405c80b70152016402b84cf0c362cec5a885b916ad2c7602b8055163936de33486769b6b09142d64b1d96760cf458e4db38bea173a66bc1bd19ad36c615c8b5c9847056c6114daf86360e126d6c2151b570b1c1274da9824e15940904da780360084013802d09ba13b26d2cba5083d368e439886f06ce21a26d0c4791b3f0fa42304bf1837a0f2c5f8454d8a9a0efa6cec3c905d5366e29d818c9b33070407581389b2f01340e486a89b2b))) (q (q (ReplayFast.packedGroup 6 0x5fa0fbc1f710b61f9441d88550f9229ec3378ec894f707dc42d8a7b10aa1f24328805700aa0d547644b0d82fe2c2e0be81f9025129ee3f2883b00b2015428548558fca20ec02c805510aa2f64328850a90ab193c5ec485186262f623f2c1f70a3e216a0fbc5f30ad61f940fb8d3310751f96586805900ae01540298a7b160e10dc2f88b0a83ef2c342f980b7016a016402b805309ee1c643f2833b165e07dc2f8885104fe2ce41e185dd06022152586cb0d0e321f92586c33d163617c46db87e500ae014c13f80b9016e02d4054805900aa0ce47cf84cf060218cc1e185d3161a2c542d988509f3f17c402c80530eb92c6e2f88db70fca015c029827f016e02d402c805516360ce458783c30bd60c0442885dd10a93e7617e863883ef016402b81f69f370b7c1eb4e6589de20b4418851110b538b67178e2c9a3f0af468f48e191c23992052c1bf01491bc602686f099ab06f466a4b5f85722d7a7ccc33901a13e5e15d86a90d2636727cac6d90d3a0174002824e8fd301ac3f44f93820205da7c8c047080d3e3e0708c349f1b17bc2d44d3d85a234f27c5c2ef07a93e262b68bc899f317bc0d3856719f13e1e0a2850b1eaa14227c2c66d04ba05141aa4f839e621dc27c0c64d0c9e03fa772c4031dc933e62f78cf91ee308f42d44cf98aca33e27b6c66d04ba3aaa761c3ff0b4d33e62f78cf91b0e3cf275acf6d140133e62b08cf89c6326e47184cf99efe17bc00c85a70b52361c20385f70bf60f9c67c8a2b1f023dc45b2827f1f0622067618eb511013e0e0318f329f0309c4319875c9eff17bc7bec2430b513dee2028ee48453095c1144f138cb63c4a7bcc5c90ca53dde26a84e68043005401084068033361c00c4c8b8bde394412e8f730486322a7bac1df07813dce33685d4965b3b4c5964cf986023ccc0fe8cf89e5b3a4c7968a549ee30c6c1244f6f805e064475e4d9586363c02124c66f1b2908de12482369edb144c50249fb8a5627ea7b5c60d0bf13da632386889ecf39442f1860d1e9e17e45bb8f1680333d3c00c4bb789662edc2344f5980ee3d627b2c3a506ed3d8e7988d8a9e2f174c78b8ba09b17137c6c54ecf9e2e3b3a7b0c2cb05a217e27afc2cb05293bde0558ef69acb178c6b24f5d83aa03d40a44f5b83ae0efa7acc3e9005d392e1f4863b08c100662fb8f3b003200b47254f579cb61182648c38f19210fc61f884609da714c47694f0b81563c2a70ac6591c293c4e3308f1296772cec6994f55894a107a7a9c4f70fd13d462838a2a9e9f17dc2fd821f1e753d361898d8a9cf7117c2fb44c5898a39ec5194f3d8c1a17da799c63d1e6618e211bc2371e6e3cf2797c66d1e62194a793cf271e5d3d2e1f38da49e930f9c79b4f479e7617da464c53111913d1650083a513d13d0e1aa8f4181f2194a79fc0ad01560f0279ec10f06611dc633787709e7717ec79cc61105293cde18b8319005d3cc618e8f309e3f015c05b8f1e9e6b2564292894c9e373c6c2fc4f33893a132a798c31f005d36fe0278dbe9e5f27941d489be9e5b15cc5214ee18292141a763cee11d8e14cc51c4d7f9afe0ccc18b802e9e5719bc271831f0ca52cae76b836716553ca60a1834e9db7044c19a4ed98ca20d4259eced716560d9c1ac8b2d9db6272a595cb2b140214945064b2b8a563b624f0c9e107920f3c59649e1967a0f2c59549b393c20ea44d94f27874e0e944d74f258a761c72791c1471a2103c607880f30ca507de2f286650ba907be0fb81ee9e3717ec2518f1b0b4e0fa42b3855b08c13c6e2fd84a3047a0ab43188f1a985f08646174f21874a384a78fc055016a0f041a74f1d8afe051c2874f1b8b520ab42f38b929e2b156c2b3828f0bf217ec251846107d238ea658c3af19613a3678a852d1d193c6629b8888918714ac29b88c293f7147c4fd4f178cd6174278aca2f0a42231a746c513119532f62858cbd0a0939fe74688818ce622041b58e7e9e27197c5264f11815a02ac1e14f0f87ce1082753c27f175a09ea4c6cea713193c361b289949a6b19842ba84d71a6a1a12785c0af0b191e0e1d387831c25131626a84d7145d12fe26284bf01813c261b587bc9e0f0d9446a4f058a3e265a324c36b111914fe324853e9e070dac43a4ec39d6a3b0a741ce8312893a6e74d899c8eab0c2433187549ca7394c4fc4f018cde2f4a72bc56d119d26de72b89a292cf26dc1b38966936f26dc4be4e539ca62622560cac1133935a66b4875e9d3b198426b85751a6a1a22747ce9d1d1d15162ba85451876380a50bc575142d29062b6857314813bfe1718dfa9dfb332c2124efb8a12142c25285889df312d42344ef7817a132a591c2e3072e2c8a77ac31517b13bce1718d609de32dec774485f8712217c1c24eef85c618a2345c74f0f0e1a2a776c35914093bae0fc8cf89dd3135429f4ee7803200b42034d5789aa355a772c5ef048616ba771c3fd0b593a5674a8985072e24ca770c52d1d8d3b7e11985ac9dbb198c3434edb8a4a276a76cc53113f93b5e76a89a30a4a265276ac5310a56263a769c52b13913b1e46a8525118d220675a8880945728ac29285311d8d3b4675b83829d970d743c84dd79456149429888c71bae28ba515ca2b0a563b2a515ca2b0a3e28e2767c41d0ba53b3602a805302f93b2e2898a489d930d743f24ec78a3228ba762c05300ae) (ReplayFast.packedGroup 6 0xf862dc83e1092610527f2c4ff1d8f1a0c5534977860618f406e8280918b3b1c457c52b0a6e14c446244f9915e13e41b4836513f113e64bb836b1311089627c84fd044929e60b68a78984f03146134fe39bb60a027f0ca01121604244c24fdf8a06194a687cf311a1d3f760a3866f0a113f6e2e58d3a9bd337a44518395110522be460888706ce22ba7ecc155026d3f5e24a871a9f67011c0944b218712075c1c14afb83e616820b1cf6102c3184431c415382c605840a94af589b23a02563c20507a929de1208b168fe717642d4478d873601ec08481ae83430d6c3f9407180e201cc0da8075034229da2fec07700ea17f2351c2f51f6511c603d8470834b198c6ae41a180ea068457d8af502aa1e320c3cac7034a2c820c2c185030e1a8a7eac5550b153f4e086813d02f9064e015828f064633ac2fd83890946064c2304e19880a38626ecc28f1bb23f461588fcf81aa02226b0c6550bb635827e6c39f0e9d3f2e19e8bce9f9316540df81ec9f8f128c6344fc5894e32127e1c27707b9175e13685d688fb11f466d4fc19246042451c482d905a2102083c913020e23ca7dfc1f903010bc6178825904fd34f669e86369f7b198c1d483931ab93eee17b82b29f7303c40174fb784561d627dac03f01193ece11e82b29f073e0c0174d3d895234f27d8c4a9094217da628cc51189d3ebe26c8fad8cde050c2854fab8aaa15840cb4fa989b233ea1bac3a906220dd27d3c14302f93e9619c8fa09f4701d416b8f8e9f430b141294ed98c9a3b627cfc49908453e4e12e827a9f17195c3a74f3b81ba2e0c01380c107663e2a784c6cf0ddd1036028840d0e353b367b08c74844f089c14a4ecb8942367a75ec539032d3ace1138bc298a331441724e4f8d9e07b2703c0f9029d37e603d887e95e70c441bb416182c207840b18af29aeb0d1c1ea4d2380da01ac55b4c41842e0a646914bcf83762f3a60ac1bb02ae2f3e620813097730adc1754b0b867a2c2a5c5c1dd171517962f285a896b300e45dc4b0d893e0fb421249b1801600445ae49618c02182a48fcc4904f1245648a89b106ce258248ac36106ba25da488c14302fd243608d833492131ebc7988f008cef090433b832e9203096c06048719e6e00bc08583308f5f10642ea46f587421d846ba41f7922207dc12088f083ef24444848df91202381c486892103ee1d0c49146878b4e3cec239801883ef08ac1ae836911f221c40fb87af0616196c1808d7b0bde2e5431e8605093a24541d083b30d0e3e3c060878701ba1bd413f832b068e3e4a48ac3d51f1e0964586490d9c0e1ebc0fb861d1c3a248c1ae836911f221c45e78c15047a08cc12188e50c02393c1d08eb304b2099412e8d7b07aa247c10085db0182147c48a866f19fe050c3288f310b4e105c1fe850f0992243425484b516b13ace491836910e20d7447c87af03ee0d3c794813b005e3b0c5154e4f8cb619646ae4c158c0a181c48f825d0cda17425e7cbcf0bce247a5e7c27512020c2c703822b179e1e1c37a832b020205f40a18c14979f09cc5e74df99bf2248c70ec5f10cf937e6484835d06d223e443883ad063633fc60a463b8c76183c2fb4db78c1e17e26bdc1f118e70ed41ea4c0584960d42488cc73180a24444914c7987423e6a488c5ad0f5e07dc28f852b122a244426c840507fe194c7988f3711f20d744784c73980a248c3278bd911e20d7447c866f182b147c48a4c058be216a25e7ce4f1c252e561808c14962f179c2d44b0d869e0f545ca827e94f717ac2f88db716ca09ea42dc0491eb120de02a8ebd01ea00ba3fdc9dd14220d644d347e5839a01cc0708c048f9307340ca45878b8a161a3e0c0dd00a6077c63947ad80ea0b4c06045f3839231e229ac4b70b3114761ad87ee824f084c0fb805500a6049c0be85350f5a14743d28b0d0be51eb633c88408a6b0154029817d0a3614d43cd46c38bfe35ea093c1f70d86049c2b985f31cc9049e00e80150d86049c09481f704261f143e487c100aa014c3d647c980aa014c2f988410f5b0d9c3e4880c8d87084c2ab8b170be61f943e28841106e040402b805500a60d9c1ae8369101a1f743cd834f1bf204540bf83a10ff61eb40f08bcf17a21b0c3c347e58a3207da3e0c67914f5084e10986670be607dc334885b0f8219cc75985731d99084e3f287cd0f823acc0fb805500a63b2c1098e1d108214740bf87a49d973b2c2b28e649d9b0d643e24ecb8f823acc3e688411c3b19bc70e4eb383ee207c2f986671d653b265d387949d6715cc4064ba786d23c2259cc44d0bed1f060fb85310f812c6e1ae83690f212156185838f06ed1f063e081f710aa1f343e285730be52c2e19d8b2e90ab215458587c11cca2102585c7c103ee2c2c2f94b1783ee15cc2b68836961719a442d80b500aa014c00e801506b62c345858df0961b15cc3cd4b0580b2015c02a8b17160a16e458748558f82215253dc573108121560fb885503ee17cc2b9856d0aae20da42dc5730fb9215628c88408f8302e402a80530cce19bc3e087e50f9a1fbc1ad87a502fe34cc2ab8ba68fcb14c40fb47c18cce07dc3f287cd0a4e1f0241dc01d002a2c323f2c7e5107619bc02a805310aa05fc76548558cde0154029801d002a2c2c765483b86d21f9633786670fde1f947668eb28fcb0154029801d002a04a409387c983f2)) (q (ReplayFast.packedGroup 6 0x12641f38ece98ff00f463f4735819e1c8e554856f887e2a7a1f1c2190572033c5548d5501b2014c0a88173151e0cf439a824d01821b6416e8701153a0f245b040cf819e2a841f1856f1539033e7ff80d904ea2a540678a9d04ee2a6c19c8f9907921b645d7870119462aac6f2801b00ca05cc3914ca384ea2a540678a9d1f321b643808baf04ee2a6c1e4833919461c8e3918a8e994709d454a80cf153a3e6461586ed04ee2a6c1e48d1f154a12640e781731fca328a391ca9d02be071c1b7851f026d15be137856f152d0f8e3918aab19322a5c1f18d21893a400a64cc26f15523264650c4331541326602980d903a2355416c80c1093231362228aa49767326409b40cf819e0f8a5cdc84715451cd615b81b703a607440e681cf154e2a745488a8f07920dcc19d80e907561c446008ccc84a7129c06c805300ea362416b8a9d0182321416281b703a607345478aa7067e03a466686b50e2a1a4c5f38def152a087c1388a9b0792094c1d585b106e2186c14a861d052e0b9a2b7c275152a3e6436c8baf0daa306413b8a9b06721c8c555856f153201d416b8735017a07340e78ffd204a2a4239ac0531f46400a2b7c2751a422a52233cd5501810f8e02980d91b122a6413a8a9504ee2a6c15f821504962ecc12686d518323482067cfff093e1264252848100a603640e88c4d155640041638275152a0854125804f154601bc5538aa5019e188c6508a9f08ce2ecc12686d50dba30ac39387350d4a0f8c2b78b9a99432a5410a824b01b237540b98bb3151e09345f38d96989b0b746f284a7004e0302604cd550b6e16d45508c4d15552ece19b80d9152e0cf45478c0902e6328212ac1c7009a0cfc5ab86a5184a30ac006825496af001c0048b5685d3188c06782b505b20b5454b8a991fde2a546068bb305d1366615a82cd059e2a5c54e8219067e09543598d98a06f0a0c30c85f8a06718743119031899e2a92817c1bb037a2a3c1a38a9ca053172c5508f4114e203748014f418b9640a2241c0f71e810b0606d8a710066037c54980e3154a030c05681bb02aa40bc54b82c1090612148188aa31542098c586833709de01745f48fd88583030c06d8a7101be2a4c8178a9702aa06ec019806d015e02b481b8aa12066098c19b805d0efe1a6416086ad153a04dc1a0834909de3bf281bc0db14e2038c81ac431154940ce01680af083d40c62418485090e2a8c5508aa7044a2c32817c1bb057e308a816c15102aa31160a48a8e985b0adc14c8c51185a3112815c6ad20560cdc1a38a8f02b604da815cb6f16ca40a655085c1204f10dc55450259b322a3a810c1df1faa163268ec37f0a9a077c16a83c5068213f61a4865283d30dfc02c81df094a34b406181e91536036c53884fd178b308c54b44fd85ee2dda0f4c37f0a9a077c0f48aa31742153c27e8bc5077d07a6810837f0a9a12940ef8d2d01860134241806f0d4e1b3c03a81590b2e07a40f6819f078e351468e801700563cba810c04d108e3d54551802b1a8a05640cf81e89bef13bc1639023204216d455482751bee2a52811c6d9175e0cf409b5021858e0cf4129501f801a093a80ec05301b6030280dc3712033067c0ca4ffb837a0aec38d4bf1879606f403682c10d4e2fc4389819f19120eac548837103293cee79d8a711ff6405e21a8aa09ff7050c24084231e7629c480b8aab091e3fec55150178b7e40562258aa89ff7050c21a8ffa98cf0ae415f8a9b18ce2a6279dc14302e640545528f3b153a0d0c1a590171542124c7f682dd1555405e6658b82a02b050c242848315422e845514f3b9e7603740c04f3b83022a4c0a1813b027e01540a88337014212041e58da71542122c248849315462a9c555807701820b6c16b82d1152e2a6454d821916be1b5c0cf8dcf1521369e79d8b83089e3e7c6d389fb0bd63ad2694cbfb1a51404e02b8c4f00ba2a54018821d006a00bc5fd8a9ea0230d1c54b500f9bde09d454a500d85723ffa805c3cf03d9402614c8a98a00f10b46984e79973a39e27f6c4911fda2a9a802c5f51545003e0078a971602303e21a8a70960309bc7f8400f82be0ae419e800f1bde2aac36c86d3175e1a646cc8135026e2a440018091038e0724039805d153a2a9c2168a7105ba1f0455247238c0a401c5808a8f04ee2a6c39181511ffe003e15e84930b720cf412986d90dba2ebc392800f02691c8e80280d91baa2a7c803803b152a3ffc1f085b90e462f9c6d64b019556401c06c81731baa2a7c2168aa504ea2e1c54a801704ee09bc6048a9b152e2c0419b83e1181e37ba803c4ef09ea2a3c0e781730296005c802cb87200710b4552500184ee2a6a7ffc26f152d3ff606c8053190a030454781d31cf10ba614c82e8885310a454f4ffb97422a827fcc04f0d562d74395801108a93fde1388a949b7b01b46de4ff580da01bc54c8aa3092e34b27f9c2751fe310cc5544fef885e2aa4218827514e1357e0ef849b00a603746968d5f17393fb6245848515462a9403b87c09fd70ae402786a90e92182a62fca8f02ba317a7f4c43114e13f9e17583cf152510360ed840d0292005c2168435154a2e1c538440d80d6076c02a843514e205cc549842d086606e45528aa901ba09d424d82771a5a2a541378a9b15320a6454b82b901962fd4606840d0dd1187e6aa861f0c422a9454d82cf0ed9) (ReplayFast.packedGroup 6 0xf2454981d1153922162e486ad036e221437686ef0d361b3c2088a71019e2a4c0f68c5716ee2a8262bc797153a340c62b8aa69a0707740ec8a8f01d2334262bc0cf0b262a4a5bbc18516ee172c5558609151e076c0ee8d1e96ef02f405d8263005a107a442c2df030a22145bb8aa11a062a5414085c516ca2a6415b8c569a0708741348d2f1552104c5554b77910a29c42e486ad0f2e2a7415d82e516ee334e134902696ef29c416f85c90e1e06140db8a95050208b414c833b15322a3c5b281dd0b821cd455348858b921ab40c280cf04de099c5498aa9152a104c555879315322dbc55080510f2e2a742fa8aa300de122c7fd4797836e076c0eb81df151e03a46e28aa68b9306140db86990d961ba42088a71019e09ac1338a9315362a541e780cb03da163c2e48b6515321e4e15b829917e917261378aa904d62a6c0678a93079e032c2098aab0b62172c2e48aa10f261df45dc8a9d1532076c0eb81df1b662a3c5488aa7154613dc7924793817a02ac30e86252061104e15e8cd28823112c554826d04d22a6c54a80c7189d061612e818514e210441348aa908862a7c22484370f2e2a92208c18514e2097419b8a950066104c54d826d1552221434c86ad08221e4a442c05d0192110c21b8aa510df2a7c3cbcb8f15411e4e54e8185152a104c54d826d155229c401983370d5a073454983cb1bc21a743808b60839b073c0e68a8f17ee2a42209c18514e200cc19b81b7018e017434c870f0d5a10441168a9c882307440ed81d715263b3c547422d818e0f2415d8c5107560a5c14c8410830b097419b80cf04de09ac0c28a8f18e605ec116441195320dc45bb422d819e2a4c54d83cf155206dc11684ef026e1ad4381836f0bbe22da116c0cf15262a6c1e780bd045a2a440eb81d907aa2a9c45984f7045f108c550422d819e2a4c1e78bf70d6a1c0c5b0418584ce340c12e8337019e2a4c1358a9b079e032c54a81b7017a076c0ea8d75068a0d340a3813f153a2a440da8793110a22cc4378efd0f2e22dc15d8aa1082610445ef8cd5045a08bc0c24e7982b629c26cbd0011551326e0ee81df03a62a3c0758a928eff059c54981cf02b91a8654781cf02ce2a4a304c60903a2075c0ef8a9315222a9c350806b02aa30245384609953a0b2430480cf04de09ac5498aa91536055c1e6862101960cec17586ed18022fdc54886831cf1182654e8a710c1201ac0008007011e2a440e68a9302aa017434c86ad19a11826538815b153a182454981d31d8d18265388a9d059204b40f080eb155209b41348a9b02ee0f5454a83cd0efe326c30488b68d43075c0ef8a91154e01ac3508c09892a09bc1358aa915360af431080cb079e365c34982ea8d43077c553849503ae2a4403581b7017a29c406282c31ea6302455042c3857a0b0c3504d8986762a7264dca7101d61dfc55484930b8a2a82075ca9d067603ac5558a71018a06dc64d8a9500662fcc02e8a910d3207643568aa71fb213bc27b8fdb1541326e0758aab14e2326c6c44ecf97322a4273cc1d9154d36765388a9d079a0aec0628897152a314414c8a9916de362621b8aa081d729c406280eb1522076468fcec71539326e44b833714e203140f0812d153a06dc2e5826515360f540bb8c0b079a22dc349870306de176c6ce40eb953a0b0c64d8aa1092603aa64dc6051936088c2fc4c9b953a0b0c53880eb091e2a8c64d8a9500660cec5f94cd38c420baa64dc3ed017a02d46aa8a71112e110c54f80491eb23cc4637c7710839225e0f0812d153a099454d83d502ee0f3419d889681d703ac03581b706761bc2161c0bd015602d42ec8a7101260b0c16482bd15322a7454d8d8903b6075c0ef8a93151e03a4553815504ca2a54019805d0d321ab43b58dc709de2a8464e85aa981301ac3f48c6f09de00d464e8a9e804b01646aa80c11a5a0ad416c82cf15322a5c54d82191812093c36e87171935007e012801f19a6172c8148e791541334e277802d199a13d45504ccd894e1092160c2c315560adc54d90290581328e0ed814e9943355415a876d154209ac64cc43714e1321606f8c8498ff03240b38fc88d432aa42b7c26d153510ce137842f1551094e19d8215058a093436c8c2b175e1a94003813081b30fd411585aa819f033c129826701b216ba142c33b151d0366129826b1536099c54a80d9154231fc0b98a8f001f13d400740d984a603641358a9a81b303640678aa91aaa094c219856f155605cc63f8c99153a188435083c905091a865548a9f09320b9e21d8aa4850b094c1338a9519322a7415d81cf1aaa036402980c10f5a096454c8cd30532085c54882e70d420a122b7c2db1f8910ce1298c99153a033c5548d5501b22a3c2198aa703a612946308a9b0ade094c02980d903a6355406082db1556318454d8c99153a1bfc37686fb0d5a074c0e3833b0792057c68f8137154a13bc626c59d0b1510ce1298c99153a2a3c21987358d062aaa219c4330d6a1c0c1298c99153a033c554826b153615be19d83c902be2d82219c25319322a746aa80d900a60b6c25380c1039a03a419d8ccc84a7033c55482530add0f8e5d685aa84a7033c5548c4d019e2aa46508433093a31fc0b98a8f02a22a5c6aa8253171e113c54c85b109de0f8c6069023153606dc81b876c8867033c5548735088a10cc5528aa1171e)))) (q (q (ReplayFast.packedGroup 6 0xf3c27f8da7029d06de1f38a9f08722a920c2c0c507ce2a7c17380c507de00ac25280cf1526014c00f8185151e325c27f814f1b4e349c1e583431539061606280dd00360194067812d02f503162528053003e3d540628a970b8a2aa46aa8445154a037448040c5830a031455284a5019e2a4c00f8d55036e0ad415c901d153506de7aa85b1094a107427784ff151e06ec06c8a9d019236f43f48a9903d22a420c2c0cf1526129420e84ff151e06ec2778f550b62028c19e8bb281b30cfc2328fa0818b033c54984a5083a13fc54781bb09de3d542d88053003e03740628aab1abe2a746aa833f018204dc16b86b5153203365f38d92818b033c5498a8f037637da00fc1b7003e2a5c0628aa50192073453880cf1526033455381dd03be07645478a9d152203a4162833f00d6036437884ad030903660668aa703ba2a3c0e68a71019e03460ac8a92819b073453880c5154a03240688aa1003e2a5c0db80bd0156121c06c8151175a019454a801b007a107c54f85b1087603346e98d9681b3031455281cd14e2033c5498595090e032400f8a97009e06dc06c8a8f03b6075454e8a91058a01ac35386cf079607b206cc0c5154a121c0e68a71019e2a4c06480d11542007c54b80bd039e075c54e82c5067e03642d88423108e13bc551806f1805073e00f8a97039a29c40e782b9153609c454a82151522031455280cf1526165424380d1154206dc05e833d19261ad435b8be70e9609442d88423108e13bc551853b0af1073e548806b01d2031455284870192007c54b81b7067a1bc20e6c0c5088e2a920c2c3cb179d036600f8a97018a2a9406480cd036e0b1463d40cd818a2a9406480d11542007c54b80bd00de01ac04d8aa315220fb40ea81d7151e2a7412a84ef0839032606480cd0309034680180c581b2073454d80c514e2007c54b80d1151e076c54e8f991fed03460628a71019e03640e68a9b01a22aa400f8a97015604b419e817b04e22a5410a8251039e006c03240d9818a29c40678a93003e2a5c0db80bd0db22ebc380871303a22a3c0ab80d919260cf45538a91026204dc0eb80e709de13dc54e834f15420b141e583ab08462e0c1b68371005a0fbc3418327064a171c55541d183b62a7436c870101a22aa40628a71019e2a4c00f8a9703a232040a8833907962d820e8c0d10e4507360628a71019e2a4c06580d11552007c54b81b7017a02ac0e884cf0b1e0b0c0a881cd07c612f454e83cd03da1b3437f83391f4a176c1b744bd82a2163c0678a930196007c54b81db03ae2a3c07483cf1f950f8e0a880cf1526032c0db86d90d9e402a161c0ab01a203145388c8107c5073e2d885b7039d074630e81cc839f2e2455041cd803e031453880d1039a0b7c13d41cd819e2a4c065801f152e0ae40db80ab175a05441e782eb0dda1bbc60086cf03da03642c98aa681b3077c6818a9c81a3031453880cf1526007c54b827715360ae406580c514e209d454a80cf1526007c54b80d102ae2a3c0ed81d503ba073454e8a91154e30ac03581cf1a91034600f8a9705862a9c0e780d900d6001c54881d503ae2a3c54e80d1067e0742161c2c303ba2a3a161c1d91522077c54e801f152e0cfc25e81d18d6607420e7c491039e2a820e8c01f152e03148078a7081b303145388275152a007c54b804f036e1a9c3548baf17ce073406c8a8e839b007c54b81db153a0ce46f740d9818a29c413a8a95003e2a5c02781b701a203a40eb82531539034600f8a97036e32ea062c01f152e034454e81db03ae0b0c5478a91018a2ebc64940c588962aa40688a9d03be2a9c16181d703a22a4c06280d91542073c548806b003e2a5c02781b70d3a313c54a81cd0d4d073e24a848d1556189455141cd803e2a5c15c85c881b3034454e81d7152201ac0e88a93018a077c55381db151e03a4161844b1552007c54b81b7092213dc6e38dbf175e2a6c34e8c4f04e62a52068c44b1552007c54b81b7017a02ac16280d1151e07540ee81cf15222a9c549806b018a073406c8a9b0c6a0f2c35086cb03da163c26746a1803e2a5c02781b71a961c6c551849509222aac550862587da379206cc1cd01a22a3c0e78a93018a0754548806b03ba2a9c2258aa9036e02f405583cd01b207b42c784cf003e2a5c162804f036e1874317877d15563f5c37440d9839a034454781cf152603140ea8a9100d60774553801f152e0b1402781b70d961b3c38d8f95092216c406c8aa0839b1a84068c77f003e2a5c19f82c5036e03440e68a93018a308a068c6b517ce007c54b833f08962aa40db8b5501a2031c54a85c984e62a6a208c633099d0b0e0e881db1526055454740eb8aba361a06cc48d1735007e00f80d91526033c0e7815d14e1036600f81b703c203ac538826f04d6055c5548a9b151e0f3c06581db03aa077454e83d515222a9c03580d9154a121c3128f970c7a206206cc0eb14e2099c137801f02a2320454f80d9152903ae0b3801f836e17243568797153609b41358aa914e2007c64d804b08222a74553869d0d361b3c4428a93018a0f2c0f680eb18fe163c5478aa503aa2a440358b770c662aac16184950d492dde05e80ab099d22160e7828503991e5e44286098196031c0c2ca93019e29c200fc5c90d5a06140db81db03ae1e5c54780e9154218240998aab003e34ba442c885079e) (q (ReplayFast.packedGroup 6 0x194a1f2c023003a007c06580c10186080c54e80c7152e03d454882c901ce122c1f28aa7081a06e422ad00715251036027806b15121aa419b8be708190f96027806b038a2a2435383370d7a0f141b88d9a83c70d2c6f341b5893e129c2fb40cb87ca031c07a80f90192120c55284990936125c5508553181e2a440648aa5092e2a8c24d8aa70a76126455580cf152606d40658a9b03c609dc2e941e3819e2a4c0658a9b152e03245528499154216e448d81e304e223340e88a9487cb03d454883e5038a094655384a5093609421f2c3e5093e125c12843e581ea2a4403582c90902031c54b804f0d561cac2fb8481094e12a42518aa1154e11545514203818e2a5c02780f5152201ac16481c30406120c1f28481094e12a425186ab15422a9c551872b08ab14ec3bc43e58406120c07a8a910386031c54b806b01f203dc164801f07ca16c42e38aa10e462a6422a85f5154e2a8c248853b1ff11c8e164821906e63034380c6d50ddf306414444558ca619ac7ea877087cb008c00e801f0182080c24180f51522031c54b80f901ee00ac38083e50e462a8a1f2c02b04061d2c3778aa1090603d4548806b0592070c0638a97009e03dc07c8023003a007c06087010d561cac1f2801f08aa14e432987718a0216323a5c203090603d4548806b0592070c0638a97009e00ac07b80f90046007400f80c10e021aac3958aa70e962a8c29d865308aa0f94550850319991d2e5488723809e17d46178a988e031c04553849115423f7c6664701803e1bbc5508485154a186c26386530a02162a377c4ff1999120e00e8023003e030c06480c1093a2a92101c01d0046007c5558203018603240608aa509363b1a101caab01ea2a440e180c7152e013c03582c90406120c35486a517ce1c7c37784ef1fca2a842dc84150022318a377cec7018e2a5c07a8a9100d6070c241802b1982189655085b91bc5120e07b80f5092a124c2478aa715422a8c5de8b0c84072aac0638a97009e03d4015801f090619ac336814d040612242498aa517062a82101caab1522070c03582c90d4e1af43678683154e3ec40a881c301ce0074011801f018216342c585390b1e080c0c68a93074a07b22e6c0f70ca515e607b80f5005612542448493154e2a945508bbd170512b62198fe8818f031c07b80f9069a194a063c0f901ee00a413180c7154210262e68652818f03e407b802904c63de407a8a91059215e40e68a71018e10240e28aa7093640d2063c0c7153609b481344099ef207345388aab0926014403584ad0c490736555849300a2102403580cf039a09bc5498a9b155206e41e780cb0d521a4c2094579803a008c00f80c10af229c421980dd154915e6011801d003e030406180f901ee00a41318f791556124c02880f5152201ac16484ad0af218963128bdc8d7f2aa41348a948af3008c00e801f018206e454984311a6112b600f81511d02053217dc4f502710b2601182b5003a007c1648aab00520bec2bc82630c2e03042e08aa9095a2a8421786a1954a037464c4579863e0cdc2568aa105f6024c2bc8a9b05762a741a383490ca62a3c07e8a910d4229c413782670b511a860ad8bf30c4b00cc6698a948af3007c13585788b932a6c135826d204e29c2164c2bd1536181425682fb056a00a400f82c904c607342bcc26d14e22aa4650844915490b2615e8a9b05922a7417d8093066e0c7c1a383490ca62a3c07e8a9104ca09ac54a8a710066056c5f944ad85f615e455582c9095a2a722bcc02b005234bc2e5831f0af112b601182b5003a007c2568aa3093e030415e8a9b0b920bfc78845c9895a2a8c24f802b063e31ba2bcc771199912f600e802301ba31da256c2fb089a00ac2328aab0b963312232c6050bed0bee54b82bf15320b1454e82fb06fe00ac011801d002e3adc2328029095a2a9c81084e31c4a140407f44ad952e0afc54c82c7155617d455182c5153a0bec1bf8a9106e20ae454d802308ca00746a08a9308762a94051809f01ce00ac2ca853b1b361afc395874b08aa15e41f284ef1d522a8217dca9705722a6c00f8023056a11941628a9d003a030415f8a9900522f0c17d8cf688cb007454b843b154a0ae454d82c5153a0b1c5558093056a039c00f84a9154e11941e28cc707820cdc18f8a93078e16547a1834b182a2a3a232c2c71556128c55184a715420f942548aa7057e2a641628a9d0146039c1b8837f152214ec6cd86bf0e56115221dc2c71556007c24e8c66884701340279011151d0fbe0aa81bb01ce000c074901917d90f8e54981bb19a204c454e83371e210db60e3804d01921a64003871b058a0aec54b8a9b04d629c413681b6868700cc173c26515290b0e253801f05a2355480e41d1952e08545508dab0dba30ac39281d1058613c455342c382a20614128caa503d310b455041d189260b1c2dc8151009e105400581d1154e061480141d1819e2a4c0df86a501962a6c13b8ff0839f0b4461a41cd84ee09ac2e941b788922aa20c2c0c515423fc48008275152a037424d80c51542033c54980cb201a09bc54b83cf030a2aac6af862f153a133c0de8f990b1e393c36c4185819e2a4c1e782150196014c00f8dab0db230ac36786ed0f260bac54c90331a5a163c54e81bd03d903160678a9300a6007c25280c50056006c0c28aa904ee2a6c0db8b8702f6) (ReplayFast.packedGroup 6 0x39c00f80bf05ba0b5c54e8a99067e0dcc06383e5031a124429c8aa70b1a138c28541cd82662a5c0088a8f0382034455082c90b72124c0f182fb153618240e6833f050a2a7217dc1e301a22a840998a970b72004454782cb153213d46cc41e381a22a840998a970b72004454781e3067a04d20f1c011151e04cc54b833d039b0344550849300222a3c0e082c900d604cc54b85b9151104d60688aa100222a3c073801d0046007c06180c901822a9424d8497154e1c84551413381a22a840088a8f01ce00740118029003e04cc09a80c3019218245528a9b059a31840e78c7504c6125c5558aa7066e09b45518aa90b661c8209ac183026604d40088a8f039a0b6454e833b07c907360358011151e07041648183026604d40688aa101ce00a4131833705f504d60688aa1002200740118029003e1204249849115562a9c16d826301820c7c07f84e509c63c2a099c183026a0b641a58011151e070403580d11542013416481e3155604cc0e6849304d229c438d8a950d32056c62741e388122a9409a82d901a22a8400e8023003e170424e81e31551102606884ad15410d2e06880110c12120c54d826d026504d609a8aa9069618242b7434b80222a3c54e81351552170455580f501a22a84249834a87cb03445508011151e0d2e03581c101ce0b2417dc4f5184904d654e818301a22a84008801d0046007c2ec813305b604d4240848503c71a840604135802203440c185d902660b6c2418a8f038201ac550804d0592039c3538baf01ea0bea099cf810b9d0346068813301ea2a72099c011151e0134099813503c62a5c1a58a9103820b2403583e50d521d242e28aa90b962aac2d8801f0c3e182a1f2c13503c62a5c12d801d0046007c06180c901821264552434b81f603f420442f380220cf45474285859e0b5454d8a990c1236f20f1c011151e0cf4068413381a2004454781e31b1204cc5388481003a008c00f8285018234b416e85f8850b03740628aa5090e2a9a0f1c13314e2033c549801102ae2a3a099c011151e056c04a80a1090204d42d88011151e0b24073802b083a13bc0f1813284072a746968a9883870044547801d0046007c0e14135805604d420f41c3995e038c54e8c61067e2a5a09ac0d1066e00445478029017e098c19e8a9681a303442528aa700222a3c24081c909322a9406480e70592127c551806f0de20544057801700ca39e2068c011151e0b240158017003e107420f84ef0b620344552813514e2033c25e80dd152601940dd825b02a22ecc54b413583862a6c304802b083e16c420e80110592057409a81e3975e3e5454b85c52029070e0688aa5003a008c00f80e3039e31942fc40d180222a3c0e18aa701a207162238a7081a3033c06880c483870324015841f0b62107427184ef00222a3c16480e70392121c612806b16ae2a4454b80fb081105362c38aa8826b004454780e709de057409a40f98d66364a07ac0110509032e204841e818f1aec6158219004b0cfc1264011818e004455582db152e0b7454e82d7153232dc063801115560b6c54b80f515220b7454e82d715320dcc10c82c90e010046063801115360b3c16582cd153a2a6454b80250daa032c2d883391b25032e01286d5018e004454d82cd152e0b3c54e82cb1532032c55083390ee5032e06380bf18a5009607a8a91018e004454d82cf153a0b2c54c8373059a2a5c10c82c90ddd00460128aa100222a5c06380bf0056096c20f402580222a5c0128a71009603d454880c705b22a741698a9906e61824065806b0592124c35486930792182462084130d7d009607a8a91018e004454b82d9153a0b4c54c8373153a033c54983cd0c1231041338a948023182406580c7017e03d4548806b059200ac0128aa7092a004453880f9154232943048dbd15320b546f18a9c81f318242dc8dd31fe62a52008c0cb009e03d4548806b05921a9438f86a917ce007c07c8aa10b7236ac5448011000a0cdc20a8bdd09de05440a640f9818e02fc07c80f700561e1480a4025805600942448493154a0f945504025809e182406580c701ea2a4403580f901ee0b2401586a917ce009454e80cb01ea2a4403580c7017e00ac6478624804b02fc05682d5153208646d580251541032e06380bf015a03d454880f901ee00ac00e8023014207140dc81c3154e2a4c54e8b9d019e2aac5389017004b007c01284ff15522eac21240c781ea2a4401580cb05e62a8406381c5191e2a9a063c023003a007c06580c104062a4c69881e31556321454d86230912030c0638a9701ea2a44035834b1fd5080e0f18aab0af2080a1f2c4ff17050d2e1798aa1019600ac652420381ea2a440dc80cb05e62a840158ca5018e2a5c02780f5152201ac1648023003a007c06580c101861aa43a482f31542078c5558203153a03e407b802b0c16194c30f85031552170c21242f383c62aac011801d003e032c06080c304062a740638a97009e03d4548806b0592039c2dc8493200e2a4c0dc86a7081a2a2466f8b5d0d7a2a9c19b8011082a15d464a818c83c703e407b865301960f9430d861d003e03d407b80f904062a740f18aa30046007406080c315220b24073834b078a0f0c1b883c705e62a6c17586eb0d72366c553850120410f9600f80f501ee03e41018a9d03c62a8c2d885c707ca2a820f1c5f503c6))) (q (q (ReplayFast.packedGroup 6 0x1d412b8259079e059c19b860900e22a7415d8179052a0a5c5fa8c510dda2a5437f826906de177c554417982ce40bc19b860900220dc418d8cd70e221c5434d8c0b20260d345474071879e059c81781e1066e182402d8011068e0d241a08a8f02ee302c349870306de056454c807120261a6434e86ad0d9e2fdc6138dd1152105661e7860917721e4c2ed86be82733cec0bb4135951e071c62f4133886a110443740fb971e2a7a07aca991a8a2a42073c0e701ea2aa207cc5a504f103d607a80dd093a18bc53880ad0c3616fc80b40f59536127400f80f508ce014c02c901714e103d630482b505ba0b5c16d8a9d15322a5c19c83c917c230ac37682e505322a5413a8a71088210d454f8aa107ce3792073caa90c5e127407180d1899a157c26740cd889629c2063c3bf1521025607181ce804729c404a80a10146031c6aa801f00460b4463a40c780ae2f12011ca9314e22a6c0118481003e033454b80c7153a039c0688ce31e82186a068c33715260f345388023025a0284240801f0b16162406884ef0cde14e426f80e915223f6435786b50d721c54349818d19120dc454c8357044d039e54e83cd14e2055404a80a31b3a225c5548a950b8231445b2900881a3120400f858b0b12377c551848b1542172c112826301ce186a063ca9314e2033454b8481003e008c09680d10b1637b40638ddf1546122c55085cb044a098c63480e782f2155c68288c4818f007c240858b09de008c0aa8095002203a454880c706e21dac1e28baf06820d2434e901281a329c400f8ce31e82327a066c0950142028c61140c7814212042c58ded09de14e4625876a80470b6c16e8a971b862a72008c01f004600740158011151e034455080c71522033424084930922122c2428aab154e2a8c552854f08c22e346ef8a93097e0b6c16882dd02b22a5c54d8a9d030a370c53840cd818e2a440088a8f0592039c00e8023003e03d45538285019a03e455581e30952030407d8aa51a62321c06e8a93153629c40aa8dcc81f703440f440f981a22a8407d8a970b7203d455380cd01f20a140088a8f059200740118133037604d454940cd850a03ec54b80d11542004454782c9039203341668aab0b72095454e82cf05aa2a6c54c82e9181a2a9436e87251a9e0f845518b85153d033605f828501f62a5c07a8aa701a22a840088a8f01ce02440648609154a2a6c0e182d1059604e45558a990d6a16e406642cd850a03ec54b8011151e0b2407382dd05ae2a7454c81c7067e31b20e4c28501f62a5c07a8aa7018e2a440088a8f0592039c2a78aa300de07241668aab05ba2a740e38c5c859b031c54880f5154e153c5518539050a03ec54b80d1154216e438e41c9817e0a1407a8aa700222a3c0738091019218245528a9b038604e4357872703910a160688aa1002213d4547413599b2400a07dc0f5154e03ec1698a9900da0b241668a9b0c120044547804d05b22a740e386ab0e56072405f80e7003e04d45498c6b050907260638a9101a22a8429c854f1c0a2a8a09ac011151e034455084f50269070655185391c0904d60678a7101f60b3454d860900222a3c16c8a9d038e0b4c54c806d0592039c0ae8bfe81f703ec09a8a7101a210cc550413581a22a8421880fb81ea2a9c07c80d115420044547801d0046007c5528cd909362a4c06081bb01ba29c40aa84f501ea2a9c0638a9101a22a840088a8f0592039c5ff806f08562a8c54f854f170903e600e8023003e030c06480c109362a9207ac0d1154203e454b80f50c12172207ac0c7152203d407d8337005203e454b82d904c630e454c806d0b62004454781c901a22a8427b804d0592039c00e8bff0d5612b43928aa50d622a8c0ab87e5152503ee07c8a9701ea0b640088a8f0392034455084f7018e2a4407e80fb0592039c01485f30d6e1c9409a8c25001610542d884fd04c504d60688aa10c12120c09a8a9b05e62aaa07ac0f9152e0344550801d0046007c54e80f50382030c0648609154a2a6c0e782cd155604d4179c5b3039b09b455441c1953a034455080e700222a3c07a81c909ee0b2461281e30e6903e617981c11536034455081cd155616e407c8011151e072427b82c901ce04d45ab8c2481f303445508011151e039c16582cf15322a7419f80f90be507360e08a9b00222a3c0e480d1154213dc0638a910592039c00f82d10906078c5ff8c25039a054419b833f15262a741e980df0776064410441cd83822a6c168848300222a3c0e480d1154213dc16480e7050907060088a8f0392034455084f70592039c30481c114e2033c54981cd1556078c142c15717fd078e036806f200a2a620e6c60900222a3c0e480d1154213dc16485b9026507063048011151e0b240e48c228267337c4d88414818f031c0e68aab02662a5c0088a8f03820b24011801f05a2120c0f1901d184629c20f1c1cd155603446908aa0818f00445478133152e0cf454d80c702662a5c0688aa100222a3c00e8023003e078c54e8285090212147f680c11a6229c43b38a92850b2a6c0f18a9d0c1207345558011151e070403580d115420b240738c2509de13dc55384a92041078e063860902662a5c1f280d115420044547801d0046007c240848501822a9406e8d3114e2370c54940c78c1207345558133152e00440c18f81151e07040688aa10592) (ReplayFast.packedGroup 6 0x4d454e80c91542016400f8487092a12345528aab15460b746034139801e10f4538412f81922a840078a710022007c09c812f029504e60648aa1001e29c4008801f1e76053c097c4ff154e121c24a8aa51556112c073412d866e004400f8151025e3112066c0cd05a6036616d85f8819f3dac06740cd819a02545528057003e1264233404f818a2a6c066804f155218d424c80d0819f11cc26640cd954203260078c0e818b2a9404ac00f0389024e8168a92812301640608027083d01c60e6804f801e0332026c1510291003e6aa80cf1526014c00f800f1536013c0648aa5012a2aac026876d059e2a743418178809b003c54d8271152a09ac54b801f009a2aa46aa8053009e03245528095155616d46d686d90e26024404980db019e2a4c008807118ca407454c82cf153a0ce41e586d707562a441b8819500e7156c1df40719542003c54d8271152a09ac54b801f009a2aa46aa8053009e03245528095155616d46d686dd0e4a004424b849b15462a9c6a786b109de2a3c0e8814a809f003c54d826b152e01345548053009e10ec1638aa515560b0c0ab404f809a2aa46aa801f001e2a6c029804f1556025416181571549013e0268aa91aaa007c0078a9b00e24074240826b152e013c1388a95019e2a4c2da8dad185601cc35281bf04a101ce5548a970b6a1814037846b1546127c2e94071801e2a6c1358a97009a2aa40678a93056a0b4416782cb15562a7454c85b5037a36f4244849502f22a92007c04d155235540678a9300a6007c3048139154a0374007849901820ad40388aab00e6099c5d68a9702a2013c2da83cf038603142098aa70dda1a4c24a8c2b19ba1aa2039c04d155201c455586211aaa014c09c8aa501ba007c00784990182182454a80d9152e1eb403940d9809a2aa431082b50c12033c54985b5042a093c5da8c2b05321bb454c877d05aa2a72038c04d1aaa014c09c8aa501ba007c007849901820b7c16d827b019e2a4c6aa805302722a9406e801f001e126406082dd153a06f41e682db152e0b5c54c8219056a00445d6815106721b841268b5f15221b640cf871300a301c40ca400f82722a9406e86091aaa033c54980530022007c5508051001e0364555849d01820b6c16b82dd152e2a6454e806d043230341e681bd1b621b6424584910d9e2a8c55381eb033e373c3708a9081b3003c5508139154a013455480cf1526188415e8429190205440c28aa7037e056478481ce801f04e45528aa100a20134554858f001e0544640842880a303740268aa91aaa014c00f85b70b662a5c55582db1869003e550800f151e04e455280dd009a3554029801f01b20144036806f08d62a64551849701821eb416b85d281b312440c28aa680a3033c54980d9153a0f3415d805101ba18240268aa91ff61ba40ac84130c3a3ab455540d980a20374304804d155235540678a9300a6007c7fa8c291556188415e849302b21bac37487270e3606fc0dc8aa715222e2c6ef81c0801f182416f80cf15260f3c0e483d501b2099c0078a9481b32a7419d80cf152606ec096804d15522a5c1a785b70fae378c20580d8839304e455282df009a07247f9827a8393007c02980dd1fea35540678a9305b21f040608aa7093a302455541598c12033c7f34157885e2a8209cc04d088a2aa2026c0cf152604e4547804d0376056455280c904ee09bc13a8a9b152e2a540ab900d079e0cf46f786d918562f9c5d786cf0dda04c40e782eb000e12c43544159a00217640738aab02722a3c0678a9301ba055c0c28aa7092a09d454a81bb009a014c00f8609201a09bc54b833d1bde094c6158a9d1fea1a9209cc5d902722a940738aab01ba056455381c304ea2a540678a9300a6007c0b585930392126413b8a9b039e1b44349879315321a0c6968a9c839304e45528aa1039200f42138a9e839f182480541c98bb2039c5558275152a0374032826f03a1056606781591525070e0678a93037e05e6553815982d6061209cc159019e2a4c09c81bf154e13fc0f441598022007c0a58179154a05640f4417982b22a842ec827501ce2a545558b0103a10566008801f029e05440678a9300a6031455381bf02722a9424c8da7079e400209cd0010272403416f80cf152603242558011003e10b455083cf02b2054406281ed154e1684365848702f22e840a78aa31a96108c1ea881282f3033c54983cf02a207b4365900d05be050c0bc871b009e3ffa0bcc06d00d6205454c8a9118720f520acca93019212ac008801f029613fc55385a102d6121c3d0879d17dd04e60678597152501ce3b48a9880e30dc466b405b9532078454d8071153a0f340398179153601c454e83cd02ce40bc0f083370c12012c02d8011003e0f545f8825d0272228c45b8373152206540cf81e70d9a1b4437f869302b20dba039ca9d153201cc548838b06e60f543fb4071856e01b40b3902f03c20cdc304805b00220d1c1a4834100e22a3c0bb868d079e070c809825d0f45070e2408337003e1a6434e86ad0d9e04dc0f684ef0b1e15c42c58aa6831b097454d83cf02ce40bc0f083370c12016c008801f00ea06340e18a9d068e0d241a08a8f02ee404c45b8699075a1ab41f781308387097454d818d08d601d412b8259079e059c81781e10096016c1d082bb02f20f5414a88b7052e05dc79d8bde831b)) (q (ReplayFast.packedGroup 6 0x132001c00105762a7415b8a99057a2aac15c8a97013e013c547804d018602bc053800f14e200442e58b6f06820d2477e815b09de404c8158698800301340288001001e009402680e5000e2a8c549800d1542013c5478a71000a2a5c00186990d5a1b4c5d0884709de16c480f876a800f013c547800f091e123400340039526001454b804f151e003c5388155004a013407280230002003455080c300ba01c40018a9f171e113c2d884ef1f2a2ebc3b54005801e29c40028a9504d24052002c04f151e003c5388155004a2a6c011804d018602b400f8c4f0d321a7c36f869300622a643998005153900c634f8693004a2a6c0118001001a2a8402680c316ca2dbc2e28aab15521884209877d078e3c4454e4025818a0132011c001066e008c54b80a1009e2a3c02680c3001e29c40ae86da80470cdc0068aa10142013c547804d0186003c5388023152a02545528d3101c62a4c0aa8c4f01f6302c02d869901d21a4c356813709de0aac55480251fb62aaa012c04d012a2a940718a9b1a622a4c31084950efa2a9c68e8a9c804701340078a7104ca008c54984471a61008e0078a71031a016a006c04f151e01340078485092612445528d31000f2aac0118aa68003013c547800f14e2056c0498000800b085c6164001800e000454b8005009a030c0078a7100962f7401880350066031c54f40058022007c036806f00d62a645518a9106fe15241df4001801e29c40278a8f02b6001c0278a8f009a030c0078a710096298c0068a9b004a0f1c00086990d3a1a7c06586cf0d262a4c17282eb0376309c300871b073e01ac0d14001809a030c0078a7100ba024c000800481971b4c356804f151e013400881fd1972324c07a4025800e00940028093809a013c54781bb1526014604a8d30800b003454d804f151e013406180af001e29c402586a517ba36fc615800509de093c20785b1045d00960278a8f009a030c0078a7100da01ac04c8a991522372c36d400d809e2a3c02680c3001e29c406f8a930376308a003c04d0186003c538804b009e2a3c54e81c7000e1a946158c010e361b2c34c8051015e01c454f8093152e0cfc5448025019e16c400684311b222a842778c5a812701440278a8f153a071c0078a710096013406180070e361a640388a9f012600c401980c7952a087402680a9014e003c5388011005e0f9c13490271541024e0278a8f153a071c0078a710096013406180070d2101c60078a71006a024a003c051153a013c547804d0152003c538801100da01bc000800715322a8c0388a95043e216c54f80930d321ab40ad8cd081270134061800f14e2004400f843d00ba34c40494071953a003c538804f151e056c0078a71000e013c54781c7009a030c19d80fa80a3013c5478a9d038e013406180a9001e29c40088337018e2a5c066806d00de001c54c8aa30446014454f885b152a01c46988a9302aa03ea038c04d001e12ac03880e5001e29c402680af200e032a07dc13117d2313a028c04d001e29c40288a9b01c610f45524051819a01ac5488007066e013c54781c7009a003c5388011003e04e46988a9302aa0f340988c430d6a067c38a8050819f013c54781c7009a030c0078a710096004400f8aa51a62038c5498a9b17320f3466a8a912036309a066c04f151e071c0078a71066e01c43468a9a81972a84224814c8193087469440c7809e092c1a7404f809a013c062c0e30189013e54d804f152e0ae40078a71009a030c2238aa51a62031c54981330d9e05a42d88f94818f031c0648aa109fe2a9c54d800f14e201340708a9302d206fc2c981ce809f031c02680c3014e003c5388011003e013c0a4866f068a032c55080cd0d32404c0b38454819b032c550800f14e22a6c02790270e1e007c0088149068e2a741348a95001e29c419b804d02da08b481784548197007c008804f02920d14063866f009a02bc27d8ccb0195031e008801f0296013e026800f012a34c40c0404d818a04bc0648aa100b2013c0668a970572003c5388609003e126402680e71aaa030416b8a99018e36f42d8844301f5031e02680c91542016424c801f1aaa030416e8134809b0324550849900b2003c538804f019a2a5c304801f009a04d46968a99018e16c45c78a9f006a033c394869b185601740968be0819f03245508499018e16c420f83df1f3e033c551804d025e11442318c8d02ae2a9c0df859f1525055e27f859d1519031e0678aa3155603245508499003e016402681351a5a2a640668a97043204bc02782b90022303436a86dd18321c9c38b82890c160dc430e84cd08c6114c29c818b018d01360678aa300de03245508499025e016402780cd152e0ae4304801f02ae36f4026820282af003c53885b102650136097804f019a2a5c15c800f14e218240258011003e2d745448005066e0cfc5ee804d151d04d654e8499003e071c0e581bd151e2a9c54984ff1899033e0648aa1108e16c455580cf153a03245508ba1025e013c30480cd152e0ae427782551fca2a3a067c0c91542126402c800f14e2007c6968847019e110454f412f803e0324550805902ae120402780cd152e0ae4304800f14e204bc09a8a9d1a5a17e20abc157154e013c0668a97057218240078a71025e04d454e80c9154201646aa8b9c82af013c0668a97057218240078a71025e) (ReplayFast.packedGroup 6 0x4a21e2c0f904fd0eee5858b0e874702dc054805700a60e8c1e283bb04fe08f418343c58be2207c1e287bd1c923b241e6851f10190f3602b8d951e3d0f161208cc30faa0f140e8881e878b0d8c3ca890d0a5620221ddc05700a609f21d1c3a30ce602dc05a805900aa014c1e688170bbe0f143ea8e490f7a3bd43fa83bb07520f4458a8a7d161e2c14317843116250f461d183cd102e19cc1e28e490f7a1f5477a87f5075202d405b83bb0bbe015c19e85ef16650f161e280b7016a015c02a8355069e0c6c1e043cd878a016402b85e90ba90f2e05a80a900aa014c382820f02fd0f1632783a30ce6016402a8053078a203433787d51c920d8c3de87950e0a05fc6998cb30bde1d721e2c51f074702dc05a805900ae015440f8bcb101a0e8c33286690786205c3ea840f16162c3c19c8b06874733b440f438b85260e221c0c6530702089a1b6c2ff06d90dce592833d16050db610083dc85af17dc2fd82d7044d0d5e49a839f11e90d4e2ff8d7086973ac4712421d843a16a21a4ca5d0a5628da0c3c18715910d0e4fd8eb4867f2dac1c2433b80d201bc55e43338a9612841f8431f923a15d448c42fb83123a7217cc66f0a161944124c2491f050bce0f484ec84ab09540ab42eb9a9a3ecc2d642e988fe336a173c031094633aa172c393071e23ca16dc2d30407080c45c83691305080e1b3820285a7236c509836513510afe5168a5d149e144451e428796ca09e210cc219057e0a1a167c28f055d061e1e583a10792061c57e42cd80a600e47dc42cb89be1422164c2c90596228428a889c8597145c29789ce8593226c4e2852313950b1e49f893306b621fa071c0e3099d0b16036806915a50b0e27884f3161d0b0631885f8857b17fc3ba4229851a08a215cc31f19050ade3638bd103c205ea15ac65f0ada1a22155c2ab0a6614b44c742ab911a149444441678e161b1c3a281670b263ba2152c73d0a810a6620f8f2285132e142fb4285847a0be42d78e73039e0aca13dc57f1fb909ae16e83c0845b0e940c48bd10d822db4610822c84d30a0c2fc424d9516093212ac6190bed094e28683f10a15041e02d82d9034502c60588f31020d094673b88e8847708c411d802e849f2efc7d941078cde2f94687410581620f02081c24f020e04140818994849f231c4398109112509364ba83651159092e78389a2845f0e943ba8c1f1842191c0e0422d9ed20702112cda3044a23cc1b588ec844b368c1b483651215088e2f88f70842f245472940d996ca036413142158a56264a109c3671415080e1b5889083fb141c28483ed093e2ec20f6c3a9179107ae25c84b5143507a60868119005d079e3008eee82e703840b94167873a059a0afc0e302bd0256335809483c705c45ac41df8cd61eba0eac0691a4506760ea819c83a317c433b41cf81ae11f20e6c657176d072618f8f42838f180459141ab872e06aa0e2c6590ea9070e1ce8cf083830e347b241bf8cde3c720a6c14d1d1906f62fb85fb094e37fa0ddc0d319b506e632a8659133906de4b38ac08363034c0d841a983ae34b20d1c64d1be906560ca8435085a109c5414195832a110421c8a84832b2d2c2238a80831b1dd46108af2831706246ab41558c0e05520c2c3c90ec905e61d28e1e82e71274002416d99163a120b5c4011d0905a617a8c1282cf04240d4416592da05944de836713bd05961ac835d1425057e24e841082bb19ac285415b873e01ec5b982a482b317bc7b841578bf617dc16b861a82ab35a4313414d8a3e230a0a5cd3d0c7904e60368c30826f0c2c1c7832a826b09e416c826282670eb418d8cfe826324ec4a98d0512a104be67f831b063e137c689855b108e0f643e48552825b1e1c383873f0a7e0dda07dc0591e9103d60b9834e81e703cc71e40e984022f52073c25907663ca206fc0ef032d00fe01f8088809b091402685ac807719ac12e8bd31e52050c6ca86510a12142c79f84a503be10640608f2f059e018401d8278819f38c44db40cd943a180c4aa40cb8bf60ac42518da081930e8c5b3869707a1031e016829505ae3772062c28f0561028e17e863c81431844655409f9e6e0cca04ac4190b9d00ee022803b02f9024e25a8d6280e700ac00d812080e328fc2b98a5080bb2904529405b8c9a19441a9405180ae0322027c16b14f101361ff840509d635fa025c39f0c06397201ac39f0c06397a019c6050bf100c614785fa804b116c2fd40238cae3bc200fcf2d0d09004611e8b16801f057c0b68164801b049c1098b3a800f121c0e5871a800b0b7469f40038c36128c2fd4001809e2a3c0118d89000e2a5c0278a8f001e29c40028a9302aa000402680c30022007c0018265152a00cc160805d15321a64356800d05fe03a41f14003801e29c4002800100060132011c00f14e20014000804d0046000e54d80e5057a000c5558aa1086e039a011c007152e00040278a8f009a008c54c82c105cd008e0118a9d000e2a5c0278a8f001e29c40028a9302aa01340618011003e0034548834317e5008e02680e3154a001c54b804f151e003c53880051526055400080a3013e030c1a1805d0d320db454340078002004400f82c5057e2a7454c8007152200361bf80731a89001e0278a8f067a000402680a908762a940078a71000a2a4c0aa80c317e600d40198a9f152a16940db400580a2))))) (q (q (q (ReplayFast.packedGroup 6 0x34dc0b6436b801e0c0c51643518bb2169c181866d069b09742ea83e71ed90d262ef89a4868b0bd460b43038cde35542ec85a90b4e3cac7b88e8704d60f4c1ef83eb06360b5a178c3e7001909ae1218233005d05b600185f8827f0ecc1a7411f87fa107a05cc40506a1014629883488033390c135400f801e1574028400f8ce633e42ec828500a235542ec855f0fe6003c31e8e670606099405c860f003202841a28419069d02e63f985d900a2003c31e82650606399c2af8d550cde183c08f8018801f19cc67c805102da157c3f98ac50bb20dac7438d55098e130405c86390b4e00640508bbf049e0c6c1a284470bb2003c09f834d1d4d003e1a78267001d07ce178805881731304562836b1aaa176413883e30172169c1278419001f07cc00784488173051c05c44198ce604fc0a6436b9aaa17640dfc301172a2bdc21a863c82db17643368e8504ba05b41fe81bf1d5507ce0f9817684bf131c2608cbe817319bc26180b8837f176421785d904be19bc20d8d550986131c683844f00b210640df426b91120dac4bc42618c1e367a12fc66d0c2a09842e84051958a014205ccd070a16169c1f3844e80a309ac028825f0172177c21e844a88ab19bc7c3444b8bbe110205ccd550bb20c045ca863d1dee12745f180b884d71764743825f0ce633e46aa826b089603fe7618f7b00ae07a4060802f027603fc229c17b02fa018c708444b80a2097c1358ac5089511461f385a6889f169c65385a88897177c2258367132214944cf444b93fe1494504426b8bb20c041b68f3283af075c13543559c820aba12fc25f06aa2322224c5df111e0d9c45b44479aaa17641ef85a684bf01446aa85d91d0e3b9412f8145005e11161fe85a6888710042d343558ce60d542b18a2a88573e74051817315fd0d56028814304bf35542ec85a707fa100c743800d171e331431b415d8bb2169a028cd550bb219b47428e510092014412f816d00a2057204ac0af017a083a028ce851ca201246aa85d900a2025212fcec31d56097c1a8415d9d0a17641fe8f6c812b025476184d90799025633684071a0e077c04a841902ba1412028cd551d0a394402483fd018217643368d271e5601442158354888322dc1b48980887b0d9c748443b8cb6357221ac17307b9106e309841b0b9d10ce26f85831e4510be306863687730e6447f435180ae0f321a2c3b70772016208fc31b06a20d541db8cbe8223047c088415d8b9605740a383451b1630ca215c4fb1ee503be077819a88530c6c1d68e351cc1084e10989a082b7180c0ad4111822200ba212c3b305de2b1a211c0e900b1107e0608248883b0e647c544159dae0d745964207840e104e17f83dc825b0e4c1d48f890ada062409644118af60b2a206c2f5123e38fa205c1890eea308461b44098c2e186402c43f181c202e21f7c2ff05de01621f2c4b71ac50be617682f700b1082605780bd0411035606a808a801b003417c4249801a0922179c00d05e50d2e006834a8477003411d41e9801a07a2058c00d016106f600681bc82e700340b941a9801a06a20a5c00d02950f8e0068c70809b0034026409f801a027a079c00d01e500ee006803a87c3003448440a1801a02821efc00d1a510f4e006885a800b003400243d1801a343a1e6c00d1e5d0f2e0068e2486bf00347664313801a3b4211bc00d1f1d07be0068870834700347b74127801a07ba091c00d1eb104860068f6281f3003411b40e3801a32c2068c00d1e6d03060068f308173003473640b7801a3ada05ac00d173902a60068b8080b30034060402f801a00ba02bc00d09b9015604282b0808302346bb80410b59014e0068b7e8043083c6f8401d80fa0b3a00ac2830065003670e80150aca007405480b9001a0c04071801500b2014c0ca8567004100762b0801580ae09040688057016a016402a801d002a0cd419781230c9e2c7202bc015003a03440908313016a034402c805700aa02dc3c78b1b034619bc28540b7802a0074068812106d20344054800d00ae01541e58a7501f21ee205ac35f01a202dc093855d01690d7e00a801d01a202dc09083138f9a03443d280a9001a015c02a8a7507a60d3c28e40b79a1602dc06883cc816f034400e80150246157405b40f987a60d3a068c0a901f209cc02c805506260344197890d0ca2193c285835e81f3034402b80531ab10346189800d00aa014c068883a815302a476240d19b92049a054c0f9017202a42f780d0879b14dc28f879a816f049c08d80b687970d8c1ae878e81f3016402b8053032a03e43ae43a383f20f721afce6510590c4e006805500a608140bf40b5816a1e6c28a8798845b14e4230421196922cd42db8b44816b14bc291882a801b003405a8ef51e3d02de3d28521108102d670e83a300aa014c05b80b502fd02de05b836106d61e4205bc7ef06be1e9205ac1e10422003470e83a3016e02d402a8053003a05f40fd810102360c4c699856b0af6065c1e18df307961ec4425822d10050f2e1b087ab0fc208b43e943139c3a0e8c18988410a2620c2189c3610a3e1f72108c00d00aa014c1898db91c3a0e8c05a80a900aa014c108804f0f4a0d843c8431380ae01540d183131e9a0f2c3cf400d9c3a38240068e1d0f9a2e9c3c783cd0a3e1f12006c05300aa38741d1836706ca1e940bf817d003a005400681fb0aba) (q (ReplayFast.packedGroup 6 0x19ac1e543e58b5217bc010867307ca14ac4b143e58ce6008447087f30caa34041988165122a181c2ff855d07ca033a1f5c53114410eee2988956877302540bd4385889a1192038c11d1d9602f4770405d80e2181c02e42c19ebe0b021c1ca1500f625321b9c91913d604b44e74357851a032a10ccbe1183608621a1c3570722121219ac37b19c20cbe1418319889a17ea18bc4770b590b464a9807b1431052e659814a82e305c44a485ff12b9042e300810a858739f42734287880616b212cca2f081e28ea120c4e91e8d08fe09a80bf023900864288020847315d45f541db84ae096409a41cd944e28f40e68a5c83a3253450a807b1225069e146817482e3180c3008a2682ab02842fc40758bf201d473d802e825712a40ab41178a62251a088c5070299043e7ae885f03b60e12085c3971de503e61c18b21078503264238c550bed00b60168f46818f39ac4bb808a80732eb413884c70c79008601085610071027e30388d880733bd401c40778b6a16cc5974039804200e403b809f1aa603e204fc03907ce13ca03bc07707da03e202fc0c7044d00e6010856703a200e2029c0ad015e186a01cc021083600e4010856510c2194418c864f197a375a01cc02119f200e40d3404785a20c1a01cc0210aca1324023827500720cd4197805f021e05c2023c195177e011c2038ee707d60904197864f02a900fe0ca8275007d008677a8020807f3a2c01f8b4f085a2d3201fc439084e2d4a010c111047e02a4085886104723454328864f121a3dc40ac801115f236d40e8809f02ea014c1f483e705062d942fb81570256127405780bd095203bc01f8505056632a416f8277004202a408b8df103c202a41de828706860b0c18b83b90cae14ac27680c9139e28642ff8782862f0c5c1b983bb161214ec518840f14510c5e2398575138d04ae09585f6850f29fc5a08431168d03264f98a11019227720bacfd1055900de01b82868257055c05e84a90256154a0b8c6510c9e0c5c0aa41179e4e14ac4d983a5074e26aa085c24102220cd419783170c9e194408b810b02ab16b409182d6822335541208110815702ec0558306822312241978335022216b209ac29502d9044e32f815481f712dc4174039975a019401c8334815304d40898d5517b2090468580a90c9e05d420981710a1603ec7e185aa882705d401c8412844f11642fd413590a2090409a8d55065e03ec2d6413594ee04d417784fd026a0bd41778d55022609cc5d48335065e02a43278319062e089c65e811709dd13f6120832f04fa0c5c131413589fa090409a44fd9a160904089866b065e0a0413c86510b8a0f740b7850a81f7011c07d44fb87ce2ec212dc847198a17da08ecd9f02ad044e08984fb04b60cd413883dd03f22ff2089c4fb04b6044c08e81750827104c03244fb83a2096c27d8561059913ee0898fbe82e718e41ee817307ad096e12d84f304820cbc19a8d550221119e23388d3096a22f2279c2410b5910ae2158cee89e32e8469d85f689d336dc2304467896612e445f42cd919213a20f5c05d03d612e450b425b84b609041978ba9066a3554328864f062e0b3423382d707d216b2233c241066a096c0ba8d1684b7096c120848884b709046618d55065e0c5c5d484f104f2119c10081f101b2096c02c84cf07ad13c611f8241065e0c5c18c8ba905ea3d7c277c5ad024617ea244c4890b5910ae6a8842a826b0cbc18b813488cf119c1ea4135826a0f5a023c04700920cd2276ca4f0aea2962274c4e90a66146446544e991aa148452444e58802132202eca4100b913762598a2680bb291c2ba805c899f02fc5bc4471896a0fe4238449b81823632246c3c90c51091624d848d12bd03462f385a6813f2be4122809f022e36d41fe80d0813f0914771824515f2386c04f412b999e04aa25fc97d073a241a25ec52b0a3e262a258c5310a3e2912227c44f1316146c4c744ad85060dd2068c0d1065d125e008823d092d126e1ca83971251126643c83691259125e15682b316ca247a142c5ef050912562bf8afa867701ac19d40cb819617e21f0c66f07c107361fc81cc81930e34064449386621fea248cebb106d122e2458f34891f180c752435f9aaa0d7a189cebb0625110e2f38442891b0e6c49b448b8a5614c44a544899a16011c65644858726237a1dcc90507721212243c52b0a6e22c2242c90513c5120629b848080ff01fc7dd44838ca62fec2748f908903147c45940518ce6014223ec673119215740a644738aba2712029c0d100a507be11e82f50501014e0f7802900a5119e6f881db02fd08fe11f8d46885f10bc46e839111d51156490851b122d113e2938515132d112e102818088170e4c2054449830203b40bf444791fa25c213fcfe304fd01c6038856d1c450cc6198835d1c710cc64dd836712d50b66180828104fe376c16c83d6825704ac19840f981f20cbc19a811d01a110d61b389b4885f0e7c1c9892a884b0e846b942379dee08da1aac3550559107e16f8e628837090476d44198a6e14c4469411187fe0c5c08843df824a00021b5c5d507ce3aaa1a8c1430a0d0d26271845481730ffc05c400f8bc2177c00785d91aaa169c1a48ec31d0e02e4181851f14950d262f085d90b520904007836b06a20d221b5c5e106d2177c1b583510bb216a47b8800f11ae283c10284251d46) (ReplayFast.packedGroup 6 0xc7417940058bf217ec2518004816302c41e08f75017a0a62082cfa91f5e12941508deb03a63ca41338910807709740a18f291b2a2dc413d8105007502ee26380bb04bd016e1e0805a85ab181c6b083c901bd009e01382d4832306441c4412b825617da0d1c35103450d4e5a185b9166503e614780f886a30a4c189434988b600c219fc3b9073a0ee41cd88e285cf0a3c67382e71a4a038a13cc28f19d6186407c4197862a0a3c67e8279164200ac0cb42659aca3cf430682651e2d0c1e14185fa85e7095c78042d5916a25fa144c5390a1905560aa835d086905564bd836112c902ee05d82d502a909be1378288825314ac78c4089840a022448882c100c204a2178cd5503790b060158348851718bc343422f871a08ba12ac0bf04a90a264348393110509f66ec801b0aae09e601882e708c109be1ce838f10d9036e1478ceb164210240b640758c0e0d4a038c0dd1e65006600c8011008f01c402e8019007b39442f3833304ba3abc13e80db008d009e1b38648803300642b28074803316b402e8021003201d402e8071004203dc08881fb1dce050c488817b007a3e4401382f0803314ac00c426d86a60e1477c4261887a1102104c51f0a6e12041b3888a80eb0174104802100e201d40a7824f94060d9c19842098aba01d20a7cd55068e16b2065c4d905e502be2fd82610bf101d6010805d01ee01747c680af00e201d42d680c50196155408e82090afa168424e828880eb3cac2d68d550ad2137c6c5831d00ea03246c082b30866160417c40cb8b5a050c337841101960a2c06483511f5a3dd402d41118ce62caa057c111015e22ba088c111015e16b42d4805d00e203247c6824f0cde050c0a78651063634447598c9f0bf1053e0a1866f1e02362c136826f023a02540a7424f8ce628aa088c0af00ba01c40108f8d0ce60f9418d8cff145502be339833f0582093c0a6805d067e0b041278f8d00e20edc18d85ad1dce03246aa86731b16092408e803d015e15f4183827902210b062d68ee70b522f0c16085fb1f8e17e2127c5ad0042093c2d4805d00e203dc6ca826f1f4d0cfe2d68f8d080601c41dd8f8d0b5a19cc0a6831b0cde362c329811d017a0cfa1ddc5ad1dce00842d4805d00e20eec16083e583b63ca407b42c185823d1c2aa8e4a877701c418d802100ba33fc07b434b825206021a3c40507fe126a1a0cfa91f5e3d541ff85ac84f30d1c13c41f583ea31ca199c5e71f250a8626c866f02863bea0a7c17704f20d042414115828605f47d6803d1e950226102814302f5017658b85a90b5a017413b833307ca01c41ff8d55080a03046c688c9011204547df408987ca01c419985ad07fe10146aa80c11b1a01747b082df00421fcc32a8f8d02da0bd41418089029e1d3c34787610dca0d2c1dd83eb054201ec22a405d962e017206fc65508750176199856507ca01c419985ad07fe10146aa80c11b1a23246bd8557004216a47c6811d017e02bc0b68cdb1c7e053c06f81db04f203d41d080890cb619546ae805d183903d607a83d481bf0eb473082930922102c06f826f02f9102e1d6829309220d3a199c3e50b5a01c43398b170192231451581431f5a3d4426f805b066637b42fb43e58aba15842d6807107ca0bd420543e58b5a2efc1f28b171f1a100a205c2b303760f72201cee70aaa08fa1f2ce611d4607d47d5407180e215941f284031da50f96038856508060d741f244038ac201c21f2c0211da90ee6497839f11dd045e1ce874e8113045c044407f8bfe18044a3407180fe01c471f816900220dfe17a8036868714c44ec41f783ee0e741cd886683ef21d41cf8868829f14c40a488e5073623c20a4c39f073a24c2038c0210ce60ee420a85570b5a10141ff8f8d0772053c2d485e71aaa01fc1e380210fe6047405f816d00e205241eb82df04ee3f4c0178293068619541f583bb0a62180c0fb8a5313b2102c4f743438caa045c1a1874f0ec20d2e314862d0c0e14c425a8a1e829313646aa84cf06fe0a4c1a581e9005e04f47c041178bfe180408b407187723e3420c8f8d029e16b41ff84050b52179c0648071005208fc08e80af1baa0ee405f816d16ca1fcc1f2814904f2181c16f86290ebe2db47148e130ad60e842488506829314c429b88d080e3047405e814900e2141c25485f687cb17fc300887b06c624e21a1c42f06ba0d0a1dcc555004201fc0a786730b5a3e342d485e70aba2efc12780c9023a02f42be83b9029204421dcc44b04ee35aa1abc5571455053e0a7802106ad053e2d486731f1a16b403f80210aaa179c08e855d017a093c5df814d029e35ba1abc9cd06ba0cc62988f0481130fac30183ba80ff02241f283310ab201fc2d68b1701920ff470d84011aaa008433980cb06ae0a2c0178e7f167a04f4283857f0afa0162198c5ad011210041dc4175851e032a044c08907ca16b401086731f1a2c5c0ba8555167905d606284470ce604740578cdb05660b7c1988165122a181c2ff8d6081130f9470c85ad07fe35540448175051a00bc2d480211f1a2c5c2ab811d015e336c73f82b304ee3f4a044c0890773008407bc9fb06ce12f2044c5ad07fe0f9470c8d550ce63e3458b86710112155c08e4089817e05b41468057174a194c07880f708fa15741dc4075808602240298074818b376402180c487cb16a42f383e48797))) (q (q (ReplayFast.packedGroup 6 0x13040f940898ac22f2c1d680db0aba022470a8103024a157c0b88115124a249c48780938bba181c0494115822a010400041158706045403d852d11810456296887e820b001c082830103ea2e5473984c70141035660880d51cd60a02082c00701821c642ae8e1501b60eb42af8171020a0446527851314790416102877516da03fc61e8e1281ff2934074c5131475030638c814d0163157400340518bba01d2016c22b05062dd2013c9330c0226a200fc1db027e04d2003c027003e00b4003821300a2027e2f78e870492027a028c01f049e00b60168027003e001c4d0836911a6036c058807f00a102c628f8a46813f17bc7438f8d1e563d3c1e985a68093090c058402d8bde3a1c1808e75172a39cc1458e750aae17bc7618b951d0e3ce42b18240804f14c400fc719003e001c52e809f009200b401340499d0a178c7288049016309740ef80c11f0a09aa013c71919f225642f78e8701d2092c01382491246268c51c81090286283452a839b13e202c41d2818904ce1c2c17582b681d319bc73a8f8d01d2396c27082d681d33cac135409f803e1c640038a5d01ce027c38c835681cf19b474285e30699027e00f87191492001c52e8a5b081e161438c8f2d19f217bc1e88a2b124625647bd8563011a288c03d8ae4803f001c38c801f013e26a401685191331027e00f809f01ce03a4016c5ef1d0e3e3479585a70486362c09083d3063600b2074c71901ce001c4ae839b09be19bc2ac8d8b02e20c6c18e81cc81cf1c64515409f8aae007e0038719003e26a467c809f1dae14cc0738892813f33e4479899d1cea3e345ca89750c0a062469a89991dae14cc0828892804f04147288340803f001c38c801f004e149428c809f19f217bc74380e7145607241608f8d0b4e0bac13584e10229039e2f78e8701fd030e09d84530571027e51e8a4f03920faa013c7191d2a196400382d306c23a6c2b68cf9044a14cc4628563117623040f286030966166200fc0070e32007c2928519013e0c0473a8f8d0bde2e546bd8e73093a030c67c8199004e28aa061c14301ce108a04fc0db147a0fac5274027848608cc76181e900ae0ae4135401f8e3219640038337078e14cc462836f11b621fc2b186ff19f20c047c685ef1e66230437688730456030c0ad8bb90069003e2b18018800f027c003801f004e3a3c127800f126225fc0e4860105aa267a007c01f004e093c747800f06ce250c0e48601141219541658111096a158c4fb401f8e32007c06d80e91dae01fc29b888c81d3187400f80db06d203a4300840910f903a606d80e90c3a102445740e981b6003c03f88d110fa0e6c32a861d0596158c233407f8682155c082401f86621c6400f807f0c0203a200fc01f073628ac06d8557001e19543a787870ec2195430e84b10ac60b2c03a81eb1c51007e28f894e800f027c38c89a312b219641cd8601025e283412582e3003e05740e4800714b507262f3803d04ba090c1f0400792b2268c1cd8601141a0d9419b800682bb18742b18229068e0574417401f92b22924300839b0cb2144c3a78a390f0e155c00f41478cb217740a3401f94921984796801f1c5218147578a5a825f2564300839b0cb204bc1e389590c02217442c861d066e036c3a78a5b0ec21e1c2ee82cb0c0e18a47148e13045212ec25782e10ad60e840e586a90e2a0eac1b8805f03b6096c76c8d80825f28ac32c861d01b6296c2ee82cb0ac608a204fc531013e04bc0a2c66d0bce00f412e85d50392100a097c7191d2a12e415d812f0c7e190432c89851d82269c4998b690226181c0a2876307420e942b9875112ea26642dd831b0cde301215dc61d057504be25c83e51422256c17181c70d0220bc30286e70bb217e42d482831f6d027e06d8719013e04bc3008531126504be2988ec10972269c30381130cbe0e845e0856b0ada15cc4ce8999025e14cc44940db8cda179c757825d1ee6129c19983ef01b60dac2d3433384ba19b42f381c91ee60ccc201c45104d5027e298861d0e32027c15dc60102e203a62b1848a813f1c6415d865909721874292853301d217742018d63013e102612f80e7026604d2201c2f3073604cc43f40e991b228ec07483eb820a0d021f2c4b907c90aee29887190576180428c89528577196425c8a2b0a32159452683b507c9001e303865f0bba0fac32b82cb17d63574347874f09761a5414c8629102620541b782bb000e1bea1f5c98f13fa19640a343d19e1e169a0a2c60718f902c600b802b028a138c05883d087cb177416542498636169c2d4804904910ede51d810912490ed65398e98869f253408488e6828f0e540c240db876a051c1a7401d8636339c1db80db05ee00721e4c38d071e26121d6ca7305e60eb40ff8e9911e50eee0c48854863b113416b4231863a08c214cc7610f0e0a6211cc6610471093612689e487732664465836514090dde46c8a1106ca269a125c24b14190d8643f893306ca25121a8c8c71e1a2802044c0210ac20222172c2e512ea0e7448142f385e624cc1c8897485e70e6c1c78940830b197c303868f030a3572165c6071ac50a663038298854333ec7d6884702550a662468e1284f7268c705899484532d6c26e8a5c8233043408c81e9047603041144231846208a2133c9f113460c2c1bb40e98cde050c07382cb01d216042c1805884bf) (ReplayFast.packedGroup 6 0x47408f85ef05fa028c7ce849d01c6035c167411f9662042a08ec10b166203d44f9810b075e0a3c0b640f5823a297c07a82850215047608e80f5124a0e4c00389dd0cc60ea408f81259aba1a04302870d095a17e208fc0f5124a001c4ee85ff144a156452b812d0abe296a08ec6590042269a07ac0f50216001c4ee835b1a32236208cc66307523a82085c11d0216158c512410b88c6042c08c8007060217bc7398f3301ba0b62085c00713ba042c08c8a5b023a256c52f8601023e289425b80a9134e0c2432c895b124a289403d839f1b061dec1fa83050a32293468681011c660caa08fc563023b28ec08c852514b504662aa8a570abe28944ad810b124a180c05489a70cb20e7c00389dd0aba28ec1db81158ef60c24182873902230cac5fc8f76821715842b28a3b12b602a44d3839b0cb2159c512860314b6001c4ee835b11b23bac52f8d5b0e8a198c083855b14ad041e2b68d7d020b0e145f540ff80f6180c340815b0d920b7c5e681ae81f30a0c18c854281eb02a44d340f3800e258a074c8fb0212272a073c00702aa266477689ce81b714e42c240d3869e24ca064c3b514e623ca063c673018900de00881690d460bd411e8565006d03162b28ed6816f386c1a4828f19d600c41138313016e3f1c67e82e7164209e45b583cc818709c42d440259e2a0a3c2d68175004a031205cc66d01720c6c66440c190d221d40ad8886816323e403d893c815b034c720409f800e19c2049c0210113001c4404083843e0a5469c816080870e7418581890086059c226830706f501d617a849680b717ec12a8d36809319641ce868e808f3e6c31540438212062409b8e2119c100f6675828f1c36089c18980b705ba03e201dc74f0eee1d84398826c807339a4230401f815a32d2003cd550042001a00ec4a10b11003611a85ac800f00ec00f80070106001c021800d068a007c5e58039003a0b6a01cc01103f6011a00ec007008600341a2801f1796012427c85ff002200e42ee80750d2a157470a801d0d1d0036003801f010600f400f80431796001c008800d00b60b6a006c25f0019016e0248007002200f400f8043179613e45e585ff007238b42ae8e15012501260038049003d00f600f8043000e016c01e4083847a0064024c2310111010e00f8007002208f4041809f0086050c71d80b11e2a03242ad811d017a01246c08ecb025502c606483410ad2137c6c085470255027e12f80899c76386c08f4083800e007c11e8719029e231203fcd011189010e008866f0d46016c041814304be01fc7958e3b0192010c203812309c204ac2874083847a0bd40b48a7b118a08f40a7405b8d46020c044825f00b502263518083047a103412b805b823e38ea024c10700b5011e12f8143122205ec03080f30541007e00f803b800e341467c8284803f007c003823d008e00642b1803b1a3603da023c03b008e157438c8110808f001c71d83f5008e007c01d8d1b0e32004411e809f145e26645268a05028e17fc50c8049011227ac79083a50f0e1c1c39b8c9109ce0a0c0848f1b1231027e003801f00761c6468d801d047a16a42ec8e3b008e385400883371d6a03a40c285ff013e144c50a409f81d216a42ec80891d6a0a5c28986071e2609644ca89e91e8a3c843c387890e0e1d4464882190b7902261a4817480931564262401d9c5a007401f40478aba00ea01fc3c91c8a25d201dc719145600ec00f8007046238ec2b28e1907fe015c0178119018500ee00f80070d46158c1188e3b1c320ffc02b802f023204ec15c81b102f5007e00f8561000e08f401d8019003e1c64008803d00720b6c27c83b9096a177401f851306a100fe27c82db0bfe001c11e80191c5a004401c827d049a044c16583a50cb2261201ec6a3040e336c71d403b8abe007a01cc26106ed007e38c82cc800f001c2b08007007200f412f801f0076003201ec01f007a001c2ae80f6803f001c01c8d6d000e15840038039007a036c2ae82051d4601240238233003e04d40ed813b07660bbc07a8d4d030100e60038561007a00e4104803f013e080a01fc007007a00e401f8673009213e41128655003208ac0ad82e30aba121a01fc49906ce3c0a01cc007007a00fc18081f5011200642f78e730072131c08a4089800e00fc18084c31ce500fe0038561000e1554060866f085200f4024801901b608cc795823f026a09ac05680bf04aa0fb4266803e8093157c003403d811202c406385e7009200f2063c0c7013e02c2006c2c10019031e00380b1018e097c1608561001b15740a182eb1f4e0184017800d07ce16b413a85a6818f001c38c80891d2a0b4c1b083770c02177406384f9096a157470a82ca818f0b4c1bb83610ac638541a886070bba042c29688ba816303fc07380ff0162001c38c8e150112157c06381050a262662082ce951c2a031c67c810512a6286448c860307f204243bb873b0aaa0b0a082ce150a26031e67c85ef018e0f44500894d145e09644898a150706041456583cf02b604861158f8c820b052c57285750aaa28ca07fc089028a03fc38c8089016226544d48985134e009c74a8ec11f160a6207fc0b1000e022438c81110e3203fc38c810512a6049450241058e32385474a81210c02157c08281258c02051a090c7190a262532082ca111426024c4fc4089800e041404f8088822b)) (q (ReplayFast.packedGroup 6 0x546037806b0182387442681df106633843a3870d1c0205420f3c0c103b638742b6884c83bf03040ed8e1d039a1e9c6b387cf0cb22134035806f0a8215b43a387450dee1c343c58e01100a15943d9839d0eea001c3f886630d0a181467587b70c06158c41441db9c3a2172060ce1d018107360548016818303042ad87b28397001c3f840c18182054605487ce818301ac03480c1039638340a841cb8f6e180c0b1c5591051030606081518aae20ca060c06b00d2070c3608c211c0220141a4802480eb00840a1401780ea0d6c1b18e1d002d01d60e6807503960da40a880c101ef179c0514075839a001c0e5836902a203042f789df0cbe024c03a80f70c020e6c32c85d90c0e058a0e6c1510be203020e5c151018217c429b8016834f355411d81a7005d072628384fb0a11070655984f515c9058e6ae874f0de9035e1c8816280a717e40b6805301ad06fe0e08679037e04a40e086670a32229a0dfc1c9037e00846f441c9815206fc2b0826e837f157c45281bf0392070404188ab0bfe12d434782cb0e5e1a54454826d07ea38aa0dfc659037d07260e588a90bba072445541cb8bd607020e4c743038322b4003889506ba06fe0108064836f15b434541b187523b720d0c00704a100966aa802483030e5c0c0419b8c0611ba0ccc0071371050e0a189a88327001c0db4187800e2cf20c2c5ff1df106063008cf281f70b7c2ff80fa82e717e41418758828b08f40a2405d8bde10aa025c173009605244d18181047a01720c0c003009505d617a8169047a29ea0b9c0cf0293088c02540cf800e033a025c04b134617c4025867d1345031e3ac801503cd012e0638173133e012c4d085db0c0e24c4300865d0caa23c40a487751aba0b2c003875312d20ce421685bc8097012c72c417381a2012e1fa89310caa031c4788173130e0064115804a82e719cc2008ed6809700d4197804a82730e34340870d045e07044298577043604e20b2c6590736058e300877682c31764165414580060062012c145004904d6010813e825304d44f88021025104d600385f1026904a60038128826b26b4010897306ba19f44f8412992e60d744d640ff85a2246207bc007058d02ee09b8007135d019605d8bcb00ca3afc44640658aba019205dc0650aba04d4449406580ca17c4094889280cb019415540af8bfe11c2050c0e912dd027e00382168107157c7bf85ef0142355431e81730142169c2ae8bbf1a0e15540578e4b0ac2058c6b280830cfa02ec0cd8031013e0e0205dc0070142169c2aa863d098e1584174867d0aba101c2cd859f1aaa16a46b280830ce21e04049817b0176008407b8eb5030e0c7c4f040eb918237e443940a18bde03ac79e85f70c6216a413886330c1e020c2d38c5b0eb9020e6aa8e6f010602842fb860f0c660f8c1808495012502862aa8f570982183c73340838c76020c2aa8f568107359400380831aaa17ec2fb829101fe02842ae8e730c5e169c683827f0afe32040a08b9081ff131c73940839cb23e342aa85a5015e3dc40414017802e157c01080fe82ab17bc0df40178042005c07fc5331345005e0a88093000e008407f82c702ea180c00b82070bb217bc2f389a9014612d408983a103fe060207fc15101bd03060328007018203fc0aa867d13b505560038369004225a20a7c29d0655042e2ac89d4814f2e54180863d1e663bdc24e80a707e103fe29980c18cfa001c45080650a62227a032c0170ac20304032867d10e5030633e801700ca030406ac55f1181030606080d501bf024c03ac00700e9035611180c180ca005c060867d10fd03062b0802100f6019423180d50cfa059a032c673012602a4032835d002e001c2af88990ac2006411e8877045621ac1ce865506ba19cc049800701fe04242ae889a80cb157c00b8561003221a44438673047a07dc43a86030456024c32a80c1006a0b7c14183d7074200cc06f401782c205546dd80070a6e005c0d087d0802f05546dd8093040e06140328017021605546dd81610a6e024c2ae8561189205940a7800702ea01ec35182c6830b14dc0aa8dbb01260584103856103de157c0c0c007058e053c045817500f6059a0bac0071d1226220b3c55d02cb040c1ef416182aa36ec0aec0a9012505560aa867d0aba001c164415586b60d8c33e80210a4226620a7c14f06b60d8c01088f2829f001c47d8369004223a20a6c0dd04fd052e3a087090669051e11e8024828b00c411a82470326117c0174143842a157429889a0827f001c0b2413b860239ca09ac5311119047e0a5811f0446252a08fc007023e0e6c09a411f939204ec08f81471471047e0a28a370bba047a09dc9c9027e263c0a1813b13fa19640a28a370c021a3c3a786950f0e047c3038e1318f218a20a5ca39000e27240a3c35d0269051600389c90042263c3a1814386ba28e209fc13b015227f209dc00713920d6409ac021131d04be4d4838f13e9030e061863c8257113c13d411f8bd628d208ec0070042258a085c44504d616a2001c23d000616a2044c5dd02c9000e11e85ad0006022207ace171351022623f82b2800703d42fb823d0b5a0ff417b827705da0bd470d85f10ace0a1400880211726000c05980bd051a157c017820f0892022207ac23d062d02de78a80b681af3d841aa40a38146001c01084928147218c08580f513e6) (ReplayFast.packedGroup 6 0x21cc0ae8065007a06fc1c7830b118e040c0368555119d01b60c48f770e72052a035c0df00a605742af80eb0082059a034c02511b617fc06a406782ba019401e81bf071e009446d86590b1e015403f88c080a7014c2b388c080ab12dc2ff85ad0b520fd42ec86c3070a358a029c55b119e009446d856111aa00f40df815d00ca0e3c2ff8659000e0464450403d807a230401288db0bfe001c450815d00ca196402985610aaa21cc2ae88cf073a231c081811480a7009446d803d118217fc0ae80650cb2235402a8873022e01243b086e50e5e05740328873073a00f4460802511b617fc0a3805310fe03ac115848f065e0a8a02ac025007a235400388a10cc6236c46085ff02ba019432c8f1510fe0e6c0b287450ab6233c0838565118d014e2ff85ad0b520fd42ec826c807b001c4508663004a236c2af88d50f5202dc43f860102ba01941cd855902ba019432c802511b61ddc3a2874f0f0e233c72b81071c52231c22180a2804b020c46a8025118212cc01288c102ba019432c81591cb221fc67c83f50736180c0758d8280730fd472c40258106158c462401d8cae1a02004c98911e601ec4994005800e0094004800506ce00843dd4009800e00e400280210012007201cc005000e009401c800f0a561f6a01cc0210f76001432a806900da08ac11e87b50c020e6c6844025800a0d7401080050a5614c43e180238aba012a004c00900ce055200ec7cb06ba1faa005c28f016e014a004c151000a001c1ae87d6800b387400e802510ca002400285ff02c5002632c800a800b002441080050f660e6474f801d000a1ecc03580690aae20cc0e1800a803b0024410802510ca2134011801d0f6d008e034806d030200e437b86e2803b00143d980091042213402a8b1110ba008c00287b3001220840358069073201540d68101004a2194033806f0cae33840e187470dee1f3c38682bd178e0074414803d10090156035806f0d821bdc6708833013a157442e40258012208400287b300d601bc041885d16221b0437b80250a822132012c0050f660024410808310ba2c442ac88290d82308400e88050d8a1cbc3728009104200143d9839900de01a403680250f6e180c1518bf9033500e6035806f0072190c2a1401d80122084035806d10a50016002801d039500e61cb806900da00e200ec005001600240028359104100160048561000e00842ad801d00aa2f2c00240398c023bfa002c00700420074002806f00fa00e412287b50f761f7c2b6865909ae2df430185670fb100e61d3803880fb01ac03787e70a8a20f202ac7e306b21f1a01cc06b00de150461d8f888063008400b401d902a15944058bcb0a22203a002c055000a00e419d806900de01b456a8f15003a2b7479f81a8803b01bc01c8069000a00c4575801d0d062ba2018cbcb000a01a403780391e2a0cec0eb8add00aa156c0ce8ab1003a2ba401884f715c232747158d3a80ab156c78a800500720074034806f017e0cec05e83bf01fa34ac0ce8ab115d2391c56e85f7094e2b8432984f70cce00c201cc01d1e2a156c002806900aa02fc05e84a3093e0f0404c8097033a34ac2a884570ca600e43348665010a11ac5b2808f010d015600e8f150ab6001403e809903aa01a4036806703ae2b4405a80551af20be40c7809a816b01b403481d5033a2ab456b850d00720b1427b80308137116411d4099800a075478a8099188e0aba04cc069000a01b456c801d15ae1a0c5684097803a00140358069157e2b0c3418ab880fb17d42b3801d1e2a156c00280690a1a1184015807d033a3d6c01c808500620704047c03100d21a0c57384f7156902160348adf15b62abc27b883d0ada20e203ec005157500762ad8005173e007405e81d903ba0cec2b382530b0900762ad8f15000a00745cf833b1a5615343294031901e0e943fe4005800a3c6c15485ec800b06cc0428297011e025c04c809b00d601bc036855b026600140188815104a211409485ff10a604e4385864319d100c6035806f00d201b4060872d19ea03bc4034005836601f4002881519fa0c6c18a87e706b20522002c06700d601b4018828f08ea17e45938387000a02d458f8595165104ce035806f10ae206c42481330a8215b43a2878b1c061fac18d8daf07120e8415482b50bca11aa0a8c0210f7d03be3fc80ef104504ce035806f00da206c400884901df0a9442940c180d601b461080c11022214c3ff40c18dee0276035806f0a8100e60ce850d0cce37042878039017a1542043cacf15e216e457240099c3a0022011c55d1065002604387b70012157c414860300461ecc1cf806b00de15542ae884d1066338432b8b7a810f008c004855d106602743858087100a157c2aa87b300d601bc034884d19c21d1c36481c3032e1f3a043c0230f660024035806900da0dc41c98e0106f20dec3e783a106221fc42aa8cc3178e03bc1eb8087054e2ada04ec00900d601bc3a28ce10aaa2132011c56100133874004800b80421f3a004c06f00d6030470e884d03be20cc67087450f16079c0e687a702a220140ed884302661fc433186850c0a1d0426a81c503d633ac00580090f6e008c2d187568047027404d806b0736258401141eb81823874034806b00de21340ef883319c21d1c36481c30f661d143c581e71c5233e443241db83b638740ef85111065)))) (q (q (ReplayFast.packedGroup 6 0x4b60678147025a059a10bc167036208560038162842709a46fd42118cb2002453541a186b20682107c1010655083604980d682030c2c1848100841300fc02e81fa8323389c07740e186460642047c08301c2023a103c12d01f9049e0bb819d025a049a102c3590201080e00880a2801f003c7e04093801e024a0ffc00f06e5014e00780528217003c0854009801e00220e8c00f03a101be007806e8143003c0504025801e0092033c00f00cd04be007812e8177003c05d40ff801e03fa069c00f01a503a600780e881eb003c07a40a3801e028a01fc00f007d009e007802683f7003c17941f7801e0d3a064c00f019107d600782e483e7003c70b41ef801e08a20b8c00f02e1040e00781028263003c09841eb801e3c9a0f3c00f1fc1077e0078e9483bb003c74941db801e38ba0ecc00f1c59075e00787ec83ab003c41a41cd801e20720e5c00f06dd071e0078a2e838b003c52741c3801e273a0e0c00f13d506fe0078a488373003c4cc41b7801e27920d9c00f141906a60078a128347003c50a419d801e270a0cbc00f1311064e0078a18831f003c4fc4185801e289a0c0c00f144505de007890e82eb003c4914173801e249a0b4c00f1309059e007897482c7003c4b7415d801e26520aac00f137d054e00789ca82a3003c4a6414b801e25720a4c00f12b1051600789448273003c52e4133801e276a093c00f13cd045e0078940822b003c4fa4101801e26ba07ec00f13d103e6007893e81ef003c4ef40ef801e242a075c00f1205037e007895281af003c49940cf801e23ca066c00f123102e600788fa8163003c48940a7801e28f2028c00f0cc619646ae83a11ae6014204dc0b9001f001c0074093800e3a0a048c659072a1dd203fce1d0042039a03ec3f90309003e0108673001e020c298807d0ac6033c032c0830bde029a00ccd5502a9005e04884171b49003e339800f0aba005c295811c802f008400780930032157403f8561002e081404d82711ad5005e00b806506ba14ac44d40938abe003e010800f06ba037a007c093004219d432a853100fa15942b1804b138223e4264800f016212d42ff839d00822bbc16585e713ad032e2ab803a81270084339814306ba0d0a034c5590075016e2ad803a8087008404f403d843a036201dce1d0076001c065403b8042016c01e8f1500b6010c50e803b0bfe056452c403b933a27b41c781b900b6010c50e823d0fe638ec7c683f50076296202dc03d0ac203ac52c8955012627b41c88043019a287452a84b700d2281c06b868f00aa1cbc02d844d0eb60fd42d385d9059603da06bc0a9037101a652a80eb14b225540218a1d007a01a432b8565146502e60188024812703ac52c89550086033450e84b5012606e44ce839b0172028c06b82ca817303bc1d0895501d6024c4ce839b00860334427803d162e179c119822b0486169c0d180b907fe31644ea8e97146609542fd85f7003a0d6c14186170dce009414f81271bf903be4aa80eb14b2024c4ce839b0372010c0668a1d109e00f458b85e70466090c2d383f501722754331856114aa1b0c1c28d5c812700f418a80a9012503ae67c803c81a30c54049405186b60092021c567007b00f40108e1d032500f60038e1d0196014450e804301d62554010899d13aa24740dc803d01a2158c51981090c020c243bd83051ce20caa068c0cb1c3a179c0518051143a03442af8a5481a3010c0658e1d01d625543008021037200f41f24051819638740758955123a008402181b9007a03bc52a84b70c021a3c6c2869507ea014406880a281df3874065891d008603ac4aa8021133a0594398855d015e28ca075c003002208f40b4837f0d45032e06580210a562632065c55d01960d7407740cb8042037a021c0eb1c3a010c52c80b51c3a020c4ea891d004206e42b4808314aa01744aa8a1d06b6009442785190966290c6c28f8d0bde08cc1fa8ec30195010e075804306ba020c077c53113a103ae0108e1d133603ac4ce40b58bde02d2075c0210106037e298804a807b008401e839d073225f419f8175028a267201ec33f11de00f406f81751239037e00388f706ba23ba049c7050125035e2ee85e1014503561c683a50ada2df4061c385036d002e6aa8f15001503063038eee816b169c23d813a80ff090c03f40a586420e2a03ec52b00f902762ff8534813711241a540998b4e09cc2d6409780ee0842047ccf9041d01de03b8352810f008470e80f280e316a4041827100e2030a042c4db07e501fe143801880fb14c408f40538bde08f44a6822b0042385403e8913023a04ec2d383f500a611ec50a407d804203cc0108eeb002e231a002c0050149004e002801280df054c0bb8024809f0834027406d98421bdc0c480f919c901ae1e3832701cd01a625b8601072e071c34780550c0a1b94115817280cf276c28c89ce80a7361420f815a8087001c4e9403d872a12fa007c23d001d0096012806b11a900960ae8065007a06fc033822b00a601a40818137060a21cc463838f004a236c32c80430ef6233c2ff8559118101a6033822b00a621cc0ae8065007a06fc01288db0cb2158c46080df10fe03ac2ae88d501ae00d43988283063233d2033c06711aa037c03485ad07ea014c0ae8065007a06fc1c7802511b619640368401118203ac75c406d80ce23542d683f500a6) (q (ReplayFast.packedGroup 6 0x15742b1804503de17fc02a804b0cb20e74047882f05be0aca02acbcb004215942ae8563008a07bc264805500160acc32c839d01f50156064821100a901ce5e58021019615942ec855d0ac601140f78007019e05dc05c817302ea19642ff856d0cc62f0402a860503ea33ac06440718b5a15942b18007080a35dc0dd8cdb1f9e0f6c13e8bda809f2f2c0108b170146001c5e5855d0ac601140f7856503b2034401540458bde005c68680170ac62f2c04d807102fa3b0c20280cb1796158c04d85a919f204f4022822d1aaa07940d38f4e808b3b0c059826a805704fc04482cb0226196410940299796026a00bc4eb0b5a13ac2d380170aca0114003816f01da032c27585630aba00a411e8fb50056078c6d485ef04e6050426480e5032a0a24178402b8152046c196810e805300a400b804501da13ac2b1855d0bde3b7c13a84c9009e065200bc4eb0ac615742d685a71b1e067c264801700523b7c13a8195009e00ac12d404f8ac6032c1448da5082e055a014c00709b219ac57a80f117460cb419240178aca032c27585ad005215742b1819f0992363c2d384d9009e02a42f3827504e606541eb83dd07620ebc00b8bbb00e6082c3c24017821a0db400b404f9796067c2b18565019613ac2d6855d0992169c02785e704ea05fc0ca80950512055a027c02504ea013a0cfc4eb1cb100a601483210442087c5908ebc825b0c9c09f412386ea00540d840358d1e0154397822b091e0cbc01a408f811e0602083c0eb021203f2070c1a101dd034609f80c78bfe027a021c043033e00842ff8603043204fc0ac8092818700842b28561030d0276096804a812f33e404b85610aca027204bc0971e2a034204bccf9000e016c2b280c30cae074404b81a902aa180433187750dee041c2b081b2812f33e40e880c70c0201d467c81d1018e001c3008096818f33e400380c7045e03da063c5650186195c34786950dca0744171823b0456090c119829f018e0a0c2ec80e10bf6048c2d3423b8b522c5c2ec82378182028a118cb17014508be1ac807481a303440ef41b58eee1d140da412d825a050a109c163074e05a20f2c02f052617e42fd84a3045907462b085651e2a122a0dac645020d030e2b08cf9010e027678a80070ace07440108e1500b605c40da80c302a2029c0d18153073615b4331809d187e3a82061c1b50ace3c540e880211c2a030c1cd848a8187016c78a81710eee1d14294802503f20f641d080c31af906d62b38f1502e2001c0e880211c2a016c6aa8139029204cc1cd866306b61dd40128b6d03f20e8c1b683d90742038c6ae8e1f1c2606d430281bf0146175c72641d180423b5a0e7c52502b9057e0a5814307363572035c06b037105362ee86288207134c27340dd81b229aa069c0f900f60672024ce1d004215742b081031ae60e846b680f51a36001c050804901a603740648e150cc61a3c6ae872f0c0a089c084855f02ee12d41fc8b3908d101262ae85610042040c68d80d301ba0574058814d0602012434a80f505be032470a855f0346074425a862b0c0a084a0a6c0210aba15846b5810282630a0c0198fbc81bb180404180f481b3050c25a819681ab387404d401f8aba007a04bc35901ed007e27285d9003e0994728401f803e08bc051855d09560fd42ee8021027210040258cf90302056432c8175011f36140a4401f845e1574047840109ca056467c81cf003e00845c78d550bb20fd406480d501ba025c06c814481bb176400f818f01b30c047998007029903562ec8e8719f20084051865902d200241808a691e6610dc2db800701b2037453040978c0633e4051865f095636140778b950602181406a8e0f1ab9023e01083c7045e100404f822f004210042ae84e519f23bdc1e3808f039e05640af809701460fd4098415f8cb2033c00481e514c904c62ee84ab02620c0c05c8d8501f104c62558519019a36140984097874e0cdc1e3822f014615745c785d90802007c77b83c31d0e098c04b849d02be132c06e83c4845f1d0c2ae85630991087610e85f684531dd437b81071afa197c2268f3d0145089e041800b0abe065c06b80cf028612d46c2855d032e0fe40ae41ab8016035c0648027044e00240d5814305c61dd46fd8b6d0506001c0b180331c6d06ae04181aa844f157c0d5c00b0192009c025822703561dd437b80691aae158c0ae41ab819e012c00580d70192009c0cb8e9f0355089e11380690096002c06b80cf004e3f343c3856d042b380c10a42278016035c067804b03ca009c7e680c90d1e1cbc3a68183032e002411384b3172d089e0258027019604ac097803b089a12cc23642258a72162201dc5530075088e22d803a843b117401d421b88be00ea10bc555007504be26f803a81ab007c11b40538e86014a042c3ff01090316104812e8113001c04440b78cae08e203ec74319f1008e6aa80b6801705640a180110046187400540238046155476b8557004700ec03e80c5004501f601d8167004e38540ae84d500fa0174041816901aa012a03ec03b018a012c03e856103e901f60a1815d0006065c013883f0e5e085c30285f7089a01f210bce15004e1d3c3c38216804f086c0a185ff032e000c013421b82b2035c30181970106158c76b4219819e08640a185ff0ace065a10cccf9019d04b625b8196818b0854096858f0189) (ReplayFast.packedGroup 6 0x209c23240198ac2006432c8003064e025c0fd877518421d3c3c38007004e1494014c12302a5009e09181328033025c00bc0fd002b14940944013802e0014009805d0032032400a8e1500062e540138e7500aa011a013c005002601742f78e87172a0a2c09d401999f2004a00ac017000a004c02e8015001e020c0954015802a004c00b820902ba001402e80d71c2a000c0418cf91e9e012c067844d04521a3c111872f032e0fe40cd40159f1a004e0098021028603141ce839b03a205ca009c0150272029c00985110389004e0098147001d004e0098115014e00640b980150272195c00187750dee062c03440198ace004a00bc0a9000900562af8013800e00140018021014e050c009807102720bd432b86810e1a03dc1848663005600540a38114802b0dd414182ad055e0f7402d80ac8027029c0c2865700061ddc39d802102860fe40098115000e03dc33186810e1a0ea41ba801502bd004e04b800f02e6005c0e24005804e04d400380130186006404380ef005205140aa8513000a01fa014c0190026001c0aa80c301de076c32c80030d021c340a381b702620dd2009c0c30032076c32c8327000604740148033028e1a041ac86f9002602ea019c029023a030c00c81db0cb20c9c001800706b2038410680e90ef60b8c0ad830516ea067405d82830216003c01980b700d500a60618019000608ac014822b03b61964193874f0ec208ec10640298032196400180c303b6051c3a78787000e07ac7098230803300640618039005200840b440298042195c06181ab0ad6000c20e802880730084067402f800e070a00ec659003a3574386860504d23242013c00300423854013802f0016077c3a78787018638540d5856b042900be0038cf9004238540138395000600bc34086f902420d640508136805f05640418021005e003c07981990a22039a017c063004f020c013800300423854043802f007e06dc0d980390a2201fc347872f0e9e1e1c1d48119031a07b409781830ad600ec2268069013e1644234402f810e051c007807f010614440d94027800e0552009c10901c100361c681788007003400180230026056409a40138006008c006805d00e2004a011c1710046180c0108065013d008e01080650419005e08481028007005c0ac8002802f005c05a8002802f001c0348017001e000c1de81eb0126020c7b3805f04b6028c7c685ef00a63d3c01e8077089a350c3c3873f1afa0662001c00d00ea0034096800d0ace05cc05380170cfe02a401380f50006003c0a58115061601a426a818900da1b04379814f0359005e2af800d057e020c515400d802e163c515861d1aaa005c04a8099001a01a42b38e1b004602940178f2b0b1e14945968207016102961fe8e3a8133005c2ff85250345025630080170b1e122a021c61d0ace00c41a28042802f02540018095002e18740388030812b180430e81710abe052200bc017012700840134017802e157c0cc4017864e031a006c00d046a0a3400b4013802604e2044c1ef0bba358a039c4c903de103c5714057814a015a038cd1b01a9018e0038204806304e42ff8180801f025c007401980420572007c00f0106003c00c803080ab181457b83a10349013e03d8174808f0c9c06480b902a6011c05a819c808f03e432c86030eee1b1c5eb878c8063013c1938001030d00ae26a81b50c95003e007804f064e04fc003800f01ee0004053804f03e60c9c06486590056085c2af817106b61ddc012873b1ad63ddc1fa80988057003c09c800100271494053400f800e013c00780930002013c193800f01920644002815502a60c9c05086010cb21a3c34a877b0e720c14009822b1caa10fc21c8b68802705541718601002500163008659064e032434786950eea2db40b287310d8e1dec182861d00020c241ac835b039a079c043832b045600c42318013162e0b8414d80a3035e38a4002802a80630c9c057809e80272c5c05186070299003e007804f064e032432c8001008e18040b287750ef61cec5b683050026018c19580310c8e0c24012805517d635742b683a11ae604ca031c601064e032411585ad07ea3ddc58b80a30c0e38a42b6811f00a2054a009c217008e003c1e3804f064e032430081650e76000403186590ef60c14195803106120c3418781d702a6042c0e5819d1caa1bf41fd83f70025018e300861d0cb208ac0348b170b5207bc0b080a2808f003c30e804f064e032400080f90612011c10b848a808f054432c80470eee1dec39d83050221011e0b8855f0915003e0278327019200040fb80010092003c300832701421964331868f0d2a011c02ac6050c0e028c2fe85f70bce3df462c8e870795011e6ae83a10972011a027c02100023854113804b0002073a014c7870429005e15884790bf5000600085a9009e005c0148d0d1aaa0ffc26c806304d604f40bd8055017a3ec428381fd0379015600b80cb1a1a157426c81c903a60892027c017005234346aa83ff1fa609aa022c0d30171000600b80010b4a3432000c5d900e6011400085ac808b2f2c010855d0ac601140f78185032e19641ce804f02e22c5c16580a2809f15742b18bcb0302032c2b2800704fa049a000c0730bb2013c0388bcb002e008402285630aba01540a180011c7e052a000c1ef099201ec0008329159901561fa8bcb0042))) (q (q (ReplayFast.packedGroup 5 0x400c81dd000e005c00280250cb20e3c00e8519027204cc1d481ed05f61e1c0ba80430e9d009628c804a803b003c003800503f6006c00c80170cb2146409c8133029218041d48e1e8037000c000800f025214640e040198196000a00ac565000500460018001006200442ff85190389004600180010a32064a007c0150022003a00ac01b002e07bc00c8017003605c400280970192003c00a85e70b4e0fd400e80030002146407f8d82803b023c0ba40198036025c00b80050031006e0018443001d006632c809d008213241084017801e000c0b58064802b000c00081930a320602007c0030ac6003a009c5630005003e001855d000e019400180010146003c2ee81c50a3204e2007c06503de13240018001001e1084051800500260b7c17a82ff02e2159404580c90422005c039882f0296061403d81728027000c000867100ca07bc264800f0842355406a80a3000a004c05f80bd002a07e401b804102da05c4064821116ca005c2078073166e011419e833916322cfc6518e070b99005e00180010596071200ac00f01aa0f5426780bd017e000c000867102da30e41be82930ca607a402b8e0700c201ba009c0650006003c6aa801307aa31a4065822d0bed004e001800f01aa08040f88059019608b412a400f8006003c0428003000213c2007c3e91c76000c2b2855d0026000422c821b01b60774586801b0146023409d81ef16a2003c576401388b2396c264400f881e03fa002c0031ace026a001c0210026000c0dc851302b9000e002800f000a00840fd801302ce3854001800702c6198c1d48124800b001400980a90015004e00a8019003a045c00282f50026005c0758107064e07d432c8003004a1d3c340822b0f0e1b2471f8079035e07841ea83a11c26080a00ec1470039005600a8297003b003c00e8a2a804b006400b81070cb2000c3bd8305000e083a00ac01901fa005400ec00500e2001c00c801d022e003c013401d864e005c064800500321964001801d03aa03f40a9800f06b6071c0128d7306da01441d080e30c0a387c10e401d80060c9c00b80c90cb21dec39c8305000a012400e800f042e0404088401d80060c9c00b80c90cb21a3c397801d0026144c2af80af0325007600b8019016203ac00785130199006600b8003071e001c00c801d01610066002809b0032109400c838f0cb2000c3ba8c210776085a013c1510a26037a00cc38f0006009c003811f003204ca013c65900060e3c3ba8c210e9e1e1c29280070051007605c80198cc60ea400e4017800a00641a28f15002e006432c838f000a0d14009861d0006159c11e80110d46028c04085ad0112) (ReplayFast.packedGroup 4 0xc000808303ba19ec1c28b628013000c000808303ba036c00c86590372065c004801d14da35dc742400d80361764009800d0006005c32c80970082169c004801f01b9005e00d85d9003200140ef80030002005c1718025004e08e40dc4027803200140ef801b0bb2005c1718025000600043ba835916da19ec01740258c0a16a401685f8802f000c00081c509ae005a00dc019000a077c00180010036028c32f8025004e1964048868f0dee1a5411b81c50a7a15d40824027800600040dc81430aea38a426880c0804b0014001800101ce003404b80130032006c002809f003b000c000808303ba036c04180a3000600042788041081e2b9428c804e8037004c00c800d000a077c0018001003606e42ba801d02860b8c04b80d9001201044178a6714da0844055835e803b000c00081b90aea020c2f1807d01b629bc0d5401b800a077c001800100d615d426b865901222db45be83850cf5006600281df0006000406f801901ad005e2ba8661002d003600281df0006000400681c102ce006633084d70aea196400bcbeb070a2df2006c0050006000407383a505f6003432c8015019d004628c81b2801f0014001800101cd0016001855d000a000c0008017000e003c00c801b003a06e40df81c303fe19641c781190ace004200ec01b0006)) (q (ReplayFast.packedGroup 2 0x134004800b000a000c000876f06b2001c033400980420014004800d0026063a006c0050012000c000807f001a020c008400d801200140ef8145001a0054077400d800a06a40b48659000600342ae81b2801b180c01a40098006032c00180090ac6008a004c013001a01f4007800503be00243ba86f716da) (ReplayFast.packedGroup 0 0xe1d000615746aa80090006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25721 : (runProg 6 (evenMask 217) (s25721,get4 s25721 0) p25721).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1.H3 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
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
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6701 := (m.poolC false [46, 51] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h28 h36 h44 h46 h63 h64 h84 h94 h100 h114 h117 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u108 := (R u44 Z2242 44)
  have u50 := (R u114 Z2560 114)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have u118 := (R u126 (R u117 (R u114 Z2803 114) 117) 126)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have u110 := (R (R u126 (R (R (R (R Z3210 u94 94) u118 118) u122 122) u125 125) 126) u128 128)
  have good : Claims4 f s25721 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4411,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z801,Z5615,Z801,Z801⟩,(R u114 Z1755 114),(R u62 Z2787 62)⟩,⟨⟨Z290,Z4784,Z290,Z290⟩,⟨(R (R u84 Z1022 84) u92 92),Z6856,(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,Z1977,(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64)⟩,⟨⟨Z440,Z4972,Z440,Z440⟩,⟨(R u84 Z1226 84),Z7106,(R u84 Z1226 84),(R u84 Z1226 84)⟩,Z2234,Z3585⟩,⟨⟨(R (R Z598 u92 92) u108 108),Z5347,(R (R Z598 u92 92) u108 108),(R (R Z598 u92 92) u108 108)⟩,Z1490,Z2438,Z3879⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4463,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z845 65),Z5735,(R u65 Z845 65),(R u65 Z845 65)⟩,(R Z1815 u100 100),Z2885⟩,⟨⟨(R u7 Z315 7),Z4811,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1100,Z6894,Z1100,Z1100⟩,(R u71 Z2018 71),Z3382⟩,⟨⟨Z487,Z5039,Z487,Z487⟩,⟨(R u121 Z1279 121),Z7296,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u44 (R u36 Z2251 36) 44),Z3647⟩,⟨⟨Z653,Z5400,Z653,Z653⟩,Z1553,(R (R Z2505 u108 108) u128 128),Z4023⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4614,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u114 (R u84 Z905 84) 114),Z5793,(R u114 (R u84 Z905 84) 114),(R u114 (R u84 Z905 84) 114)⟩,(R u44 (R u36 Z1833 36) 44),(R u57 Z2935 57)⟩,⟨⟨(R u71 Z333 71),Z4857,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1143 7),Z6930,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2064,Z3451⟩,⟨⟨Z526,Z5233,Z526,Z526⟩,⟨Z1378,Z7779,Z1378,Z1378⟩,(R (R Z2319 u46 46) u61 61),Z3737⟩,⟨⟨(R u7 Z716 7),Z5457,(R u7 Z716 7),(R u7 Z716 7)⟩,(R Z1603 u127 127),Z2646,Z4274⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4703,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z961,Z5977,Z961,Z961⟩,Z1919,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨(R u71 Z369 71),Z4924,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1186,Z7016,Z1186,Z1186⟩,(R u121 Z2123 121),Z3519⟩,⟨⟨(R u28 Z558 28),Z5316,(R u28 Z558 28),(R u28 Z558 28)⟩,(R u28 Z1401 28),(R u126 (R u110 Z2390 110) 126),Z3827⟩,⟨⟨Z758,Z5511,Z758,Z758⟩,(R u1 Z1663 1),(R u36 Z2683 36),Z4338⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4430,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z805,Z5633,Z805,Z805⟩,Z1765,(R u63 Z2842 63)⟩,⟨⟨Z295,Z4789,Z295,Z295⟩,⟨(R Z1049 u53 53),Z6867,(R Z1049 u53 53),(R Z1049 u53 53)⟩,(R u7 Z1987 7),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z459,Z4984,Z459,Z459⟩,⟨(R u57 Z1239 57),Z7221,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R Z2238 u108 108),Z3593⟩,⟨⟨Z609,Z5371,Z609,Z609⟩,(R (R Z1498 u94 94) u125 125),(R Z2451 u127 127),Z3883⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4547,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z859 u113 113),Z5753,(R Z859 u113 113),(R Z859 u113 113)⟩,(R u36 Z1821 36),(R Z2900 u64 64)⟩,⟨⟨(R u71 Z319 71),Z4821,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1108,Z6899,Z1108,Z1108⟩,(R u71 Z2023 71),Z3388⟩,⟨⟨Z491,Z5193,Z491,Z491⟩,⟨(R u28 Z1302 28),Z7340,(R u28 Z1302 28),(R u28 Z1302 28)⟩,(R u44 Z2255 44),Z3665⟩,⟨⟨(R Z675 u46 46),Z5415,(R Z675 u46 46),(R Z675 u46 46)⟩,(R u63 Z1566 63),(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),Z4044⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4639,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u114 Z910 114),Z5800,(R u114 Z910 114),(R u114 Z910 114)⟩,(R u36 Z1837 36),(R u57 Z2947 57)⟩,⟨⟨(R u7 Z341 7),Z4869,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1149 7),Z6937,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R Z2077 u100 100),Z3458⟩,⟨⟨Z540,Z5266,Z540,Z540⟩,⟨Z1385,Z7796,Z1385,Z1385⟩,(R u110 Z2330 110),Z3756⟩,⟨⟨(R u7 Z723 7),Z5466,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u28 Z1611 28),Z2657,Z4286⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4735,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1000 84),Z6073,(R u84 Z1000 84),(R u84 Z1000 84)⟩,(R Z1945 u46 46),(R u121 Z3048 121)⟩,⟨⟨(R u1 Z389 1),Z4937,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1205 u20 20),Z7024,(R Z1205 u20 20),(R Z1205 u20 20)⟩,Z2171,Z3545⟩,⟨⟨(R u44 Z564 44),Z5320,(R u44 Z564 44),(R u44 Z564 44)⟩,(R u28 Z1410 28),(R u110 Z2396 110),Z3833⟩,⟨⟨Z780,Z5549,Z780,Z780⟩,(R u65 Z1692 65),(R u84 Z2699 84),Z4350⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4439,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z809,Z5645,Z809,Z809⟩,Z1779,(R u117 Z2855 117)⟩,⟨⟨(R u7 Z304 7),Z4796,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u117 Z1064 117),Z6885,(R u117 Z1064 117),(R u117 Z1064 117)⟩,(R u7 Z1995 7),Z3322⟩,⟨⟨Z476,Z5014,Z476,Z476⟩,⟨(R u57 Z1248 57),Z7259,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u44 Z2243 44),Z3609⟩,⟨⟨Z631,Z5377,Z631,Z631⟩,(R u62 Z1509 62),(R u44 Z2459 44),Z3990⟩⟩,⟨⟨⟨Z35,Z4582,Z35,Z35⟩,⟨(R u84 Z891 84),Z5763,(R u84 Z891 84),(R u84 Z891 84)⟩,(R u36 Z1825 36),Z2911⟩,⟨⟨(R u71 Z325 71),Z4828,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1127 u94 94) u118 118),Z6911,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,Z2038,Z3425⟩,⟨⟨Z514,Z5201,Z514,Z514⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z7599,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,(R u44 (R u36 Z2259 36) 44),Z3677⟩,⟨⟨Z680,Z5432,Z680,Z680⟩,Z1582,Z2613,Z4114⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4654,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z941 u20 20),Z5818,(R Z941 u20 20),(R Z941 u20 20)⟩,(R Z1894 u53 53),(R u121 Z2963 121)⟩,⟨⟨(R u71 Z361 71),Z4884,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1165 71),Z6973,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R Z2082 u100 100),Z3473⟩,⟨⟨Z546,Z5282,Z546,Z546⟩,⟨(R Z1389 u92 92),Z7824,(R Z1389 u92 92),(R Z1389 u92 92)⟩,Z2339,Z3769⟩,⟨⟨(R u71 Z739 71),Z5481,(R u71 Z739 71),(R u71 Z739 71)⟩,(R Z1630 u64 64),(R Z2661 u113 113),Z4308⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4744,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1008 84),Z6713,(R u84 Z1008 84),(R u84 Z1008 84)⟩,(R Z1950 u46 46),(R Z3069 u127 127)⟩,⟨⟨(R u65 Z421 65),Z4945,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1215 84),Z7035,(R u84 Z1215 84),(R u84 Z1215 84)⟩,(R u44 Z2194 44),Z3550⟩,⟨⟨Z574,Z5327,Z574,Z574⟩,Z1447,Z2406,Z3866⟩,⟨⟨Z790,Z5570,Z790,Z790⟩,(R u65 Z1703 65),(R u114 (R u84 Z2707 84) 114),Z4363⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4457,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z823 1),Z5723,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1805,(R u117 Z2864 117)⟩,⟨⟨(R u7 Z308 7),Z4802,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1077,Z6889,Z1077,Z1077⟩,(R u71 Z2010 71),Z3351⟩,⟨⟨Z481,Z5027,Z481,Z481⟩,⟨(R u121 Z1271 121),Z7273,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u44 (R u36 Z2247 36) 44),Z3614⟩,⟨⟨Z649,Z5388,Z649,Z649⟩,(R u62 Z1516 62),(R (R Z2478 u46 46) u64 64),Z4010⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4591,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z901 84),Z5772,(R u84 Z901 84),(R u84 Z901 84)⟩,(R u44 (R u36 Z1829 36) 44),(R (R Z2926 u118 118) u128 128)⟩,⟨⟨(R u71 Z329 71),Z4835,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1135 7),Z6923,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u36 Z2047 36),Z3443⟩,⟨⟨Z519,Z5211,Z519,Z519⟩,⟨(R u28 Z1346 28),Z7616,(R u28 Z1346 28),(R u28 Z1346 28)⟩,Z2295,Z3710⟩,⟨⟨(R u7 Z707 7),Z5436,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1591,Z2632,Z4254⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4665,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z948 84),Z5835,(R u84 Z948 84),(R u84 Z948 84)⟩,(R u117 Z1903 117),(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R u71 Z365 71),Z4896,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1172 71),Z6981,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u121 Z2112 121),Z3503⟩,⟨⟨(R u44 Z553 44),Z5296,(R u44 Z553 44),(R u44 Z553 44)⟩,⟨(R u28 Z1395 28),Z7848,(R u28 Z1395 28),(R u28 Z1395 28)⟩,(R u126 (R u110 Z2382 110) 126),Z3823⟩,⟨⟨(R u71 Z746 71),Z5491,(R u71 Z746 71),(R u71 Z746 71)⟩,(R (R (R Z1655 u92 92) u94 94) u128 128),Z2666,Z4327⟩⟩,⟨⟨⟨Z247,Z4771,Z247,Z247⟩,⟨(R (R u84 Z1017 84) u92 92),Z6749,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,Z1957,(R (R (R (R Z3120 u92 92) u108 108) u122 122) u128 128)⟩,⟨⟨(R u65 Z428 65),Z4959,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1221 84),Z7059,(R u84 Z1221 84),(R u84 Z1221 84)⟩,Z2226,Z3570⟩,⟨⟨(R Z594 u108 108),Z5342,(R Z594 u108 108),(R Z594 u108 108)⟩,(R Z1471 u61 61),Z2423,Z3875⟩,⟨⟨Z796,Z5606,Z796,Z796⟩,(R u36 Z1723 36),(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),Z4379⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4414,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z802,Z5618,Z802,Z802⟩,(R u114 Z1757 114),(R u62 Z2792 62)⟩,⟨⟨Z292,Z4785,Z292,Z292⟩,⟨Z1023,Z6858,Z1023,Z1023⟩,(R u7 Z1981 7),(R u63 Z3231 63)⟩,⟨⟨Z452,Z4977,Z452,Z452⟩,⟨(R u84 Z1227 84),Z7179,(R u84 Z1227 84),(R u84 Z1227 84)⟩,Z2235,Z3586⟩,⟨⟨Z599,Z5349,Z599,Z599⟩,(R (R Z1495 u94 94) u125 125),Z2440,Z3880⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4523,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z849 65),Z5736,(R u65 Z849 65),(R u65 Z849 65)⟩,(R Z1816 u100 100),Z2888⟩,⟨⟨(R u7 Z316 7),Z4813,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1101,Z6895,Z1101,Z1101⟩,(R u71 Z2019 71),Z3384⟩,⟨⟨Z488,Z5040,Z488,Z488⟩,⟨(R u121 Z1280 121),Z7298,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u44 Z2252 44),Z3649⟩,⟨⟨Z654,Z5401,Z654,Z654⟩,Z1554,(R (R Z2530 u50 50) u53 53),Z4032⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4615,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u114 (R u84 Z906 84) 114),Z5794,(R u114 (R u84 Z906 84) 114),(R u114 (R u84 Z906 84) 114)⟩,(R u36 Z1834 36),(R u57 Z2936 57)⟩,⟨⟨Z334,Z4859,Z334,Z334⟩,⟨(R u7 Z1145 7),Z6931,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2070,Z3452⟩,⟨⟨Z529,Z5240,Z529,Z529⟩,⟨Z1379,Z7780,Z1379,Z1379⟩,(R (R Z2320 u46 46) u61 61),Z3738⟩,⟨⟨(R u7 Z719 7),Z5462,(R u7 Z719 7),(R u7 Z719 7)⟩,(R Z1604 u127 127),Z2647,Z4275⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4704,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z969,Z6029,Z969,Z969⟩,Z1924,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨(R u71 Z370 71),Z4929,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1197,Z7017,Z1197,Z1197⟩,(R u121 Z2125 121),Z3527⟩,⟨⟨(R u28 Z560 28),Z5317,(R u28 Z560 28),(R u28 Z560 28)⟩,(R u28 Z1404 28),(R u126 (R u110 Z2391 110) 126),Z3828⟩,⟨⟨Z769,Z5512,Z769,Z769⟩,(R u1 Z1666 1),(R u114 Z2693 114),Z4339⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4431,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z806,Z5635,Z806,Z806⟩,(R u36 Z1770 36),(R Z2848 u53 53)⟩,⟨⟨Z297,Z4790,Z297,Z297⟩,⟨(R u117 Z1053 117),Z6876,(R u117 Z1053 117),(R u117 Z1053 117)⟩,(R u7 Z1990 7),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨Z469,Z4989,Z469,Z469⟩,⟨(R u57 Z1242 57),Z7225,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R Z2239 u108 108),Z3595⟩,⟨⟨Z615,Z5373,Z615,Z615⟩,(R Z1499 u125 125),(R Z2452 u127 127),Z3885⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4554,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z864,Z5754,Z864,Z864⟩,(R u36 Z1822 36),(R Z2902 u64 64)⟩,⟨⟨(R u71 Z320 71),Z4823,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1114,Z6900,Z1114,Z1114⟩,Z2030,Z3390⟩,⟨⟨Z492,Z5194,Z492,Z492⟩,⟨Z1313,Z7441,Z1313,Z1313⟩,(R u44 (R u36 Z2256 36) 44),Z3670⟩,⟨⟨(R Z676 u46 46),Z5421,(R Z676 u46 46),(R Z676 u46 46)⟩,Z1574,(R (R u114 (R Z2610 u113 113) 114) u122 122),Z4062⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4642,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z917,Z5808,Z917,Z917⟩,(R u44 (R u36 Z1838 36) 44),(R (R u57 Z2948 57) u61 61)⟩,⟨⟨(R u7 Z342 7),Z4874,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1158 71),Z6939,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R Z2078 u100 100),Z3469⟩,⟨⟨Z541,Z5270,Z541,Z541⟩,⟨Z1386,Z7798,Z1386,Z1386⟩,Z2332,Z3757⟩,⟨⟨(R u7 Z725 7),Z5471,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u28 Z1612 28),Z2658,Z4303⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4736,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1002 84),Z6081,(R u84 Z1002 84),(R u84 Z1002 84)⟩,(R Z1946 u46 46),(R u121 Z3058 121)⟩,⟨⟨(R u1 Z398 1),Z4938,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1207 u20 20),Z7026,(R Z1207 u20 20),(R Z1207 u20 20)⟩,(R u110 Z2180 110),Z3546⟩,⟨⟨(R u44 (R u28 Z565 28) 44),Z5322,(R u44 (R u28 Z565 28) 44),(R u44 (R u28 Z565 28) 44)⟩,(R u28 Z1413 28),Z2401,Z3837⟩,⟨⟨Z782,Z5557,Z782,Z782⟩,(R u65 Z1694 65),(R u84 Z2701 84),Z4359⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4441,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z810,Z5650,Z810,Z810⟩,Z1782,Z2857⟩,⟨⟨(R u7 Z305 7),Z4797,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u117 Z1067 117),Z6886,(R u117 Z1067 117),(R u117 Z1067 117)⟩,(R u7 Z1996 7),Z3326⟩,⟨⟨Z478,Z5019,Z478,Z478⟩,⟨(R u121 Z1265 121),Z7260,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u44 (R u36 Z2244 36) 44),Z3610⟩,⟨⟨Z644,Z5379,Z644,Z644⟩,(R u62 Z1510 62),(R u44 Z2461 44),Z3997⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4583,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u114 (R u84 Z894 84) 114),Z5766,(R u114 (R u84 Z894 84) 114),(R u114 (R u84 Z894 84) 114)⟩,(R u44 (R u36 Z1826 36) 44),Z2914⟩,⟨⟨(R u71 Z326 71),Z4829,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1128 u94 94) u118 118),Z6914,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,(R u36 Z2041 36),Z3427⟩,⟨⟨Z515,Z5206,Z515,Z515⟩,⟨(R (R Z1339 u94 94) u122 122),Z7603,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,(R u44 (R u36 Z2260 36) 44),Z3689⟩,⟨⟨(R u110 Z687 110),Z5433,(R u110 Z687 110),(R u110 Z687 110)⟩,Z1584,Z2619,Z4115⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4655,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z942 u20 20),Z5820,(R Z942 u20 20),(R Z942 u20 20)⟩,(R Z1895 u53 53),(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125)⟩,⟨⟨(R u71 Z362 71),Z4886,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1167 71),Z6975,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u57 Z2086 57),Z3498⟩,⟨⟨(R u28 Z549 28),Z5283,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R Z1390 u92 92),Z7825,(R Z1390 u92 92),(R Z1390 u92 92)⟩,(R Z2347 u125 125),Z3784⟩,⟨⟨(R u71 Z740 71),Z5485,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1640,(R Z2662 u113 113),Z4314⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4749,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1009 84),Z6731,(R u84 Z1009 84),(R u84 Z1009 84)⟩,Z1951,Z3071⟩,⟨⟨(R u65 Z422 65),Z4950,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1217,Z7038,Z1217,Z1217⟩,(R u44 Z2196 44),Z3563⟩,⟨⟨Z577,Z5333,Z577,Z577⟩,Z1461,(R u63 Z2407 63),Z3868⟩,⟨⟨Z791,Z5579,Z791,Z791⟩,(R Z1706 u113 113),(R u84 Z2710 84),Z4364⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4459,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z828 1),Z5725,(R u1 Z828 1),(R u1 Z828 1)⟩,Z1808,(R Z2876 u127 127)⟩,⟨⟨(R u7 Z309 7),Z4803,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1088,Z6890,Z1088,Z1088⟩,(R u71 Z2012 71),Z3353⟩,⟨⟨Z482,Z5031,Z482,Z482⟩,⟨(R u121 Z1274 121),Z7276,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u44 Z2248 44),Z3620⟩,⟨⟨Z650,Z5394,Z650,Z650⟩,(R u62 Z1518 62),(R u110 Z2482 110),Z4014⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4594,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z902 84),Z5781,(R u84 Z902 84),(R u84 Z902 84)⟩,(R u36 Z1830 36),(R (R Z2928 u118 118) u128 128)⟩,⟨⟨(R u71 Z330 71),Z4836,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1137 7),Z6925,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u36 Z2049 36),Z3445⟩,⟨⟨Z522,Z5213,Z522,Z522⟩,⟨(R u28 Z1347 28),Z7624,(R u28 Z1347 28),(R u28 Z1347 28)⟩,Z2310,Z3713⟩,⟨⟨(R u7 Z710 7),Z5438,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1600,Z2635,Z4255⟩⟩,⟨⟨⟨Z141,Z4666,Z141,Z141⟩,⟨(R u84 Z950 84),Z5845,(R u84 Z950 84),(R u84 Z950 84)⟩,(R u117 Z1905 117),(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨(R u71 Z366 71),Z4901,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1174 71),Z7002,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u121 Z2117 121),Z3505⟩,⟨⟨(R u28 Z554 28),Z5305,(R u28 Z554 28),(R u28 Z554 28)⟩,(R u28 Z1397 28),(R u126 (R u110 Z2384 110) 126),Z3824⟩,⟨⟨(R u71 Z748 71),Z5492,(R u71 Z748 71),(R u71 Z748 71)⟩,(R (R Z1656 u94 94) u128 128),Z2671,Z4331⟩⟩,⟨⟨⟨Z267,Z4773,Z267,Z267⟩,⟨(R (R u84 Z1018 84) u92 92),Z6751,(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,(R u110 Z1961 110),(R (R (R Z3121 u92 92) u108 108) u122 122)⟩,⟨⟨(R u65 Z430 65),Z4964,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1222,Z7070,Z1222,Z1222⟩,Z2230,Z3581⟩,⟨⟨(R (R Z595 u92 92) u108 108),Z5343,(R (R Z595 u92 92) u108 108),(R (R Z595 u92 92) u108 108)⟩,(R Z1472 u61 61),Z2428,Z3876⟩,⟨⟨Z797,Z5608,Z797,Z797⟩,Z1730,(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),Z4386⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4415,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z803,Z5623,Z803,Z803⟩,(R u114 Z1758 114),Z2825⟩,⟨⟨Z293,Z4786,Z293,Z293⟩,⟨Z1044,Z6864,Z1044,Z1044⟩,(R u7 Z1984 7),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z453,Z4982,Z453,Z453⟩,⟨Z1228,Z7218,Z1228,Z1228⟩,(R Z2236 u108 108),Z3589⟩,⟨⟨Z602,Z5350,Z602,Z602⟩,(R (R Z1496 u94 94) u125 125),(R Z2448 u127 127),Z3881⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4527,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z851 65),Z5745,(R u65 Z851 65),(R u65 Z851 65)⟩,Z1817,Z2897⟩,⟨⟨(R u7 Z317 7),Z4815,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1102,Z6896,Z1102,Z1102⟩,(R u71 Z2021 71),Z3385⟩,⟨⟨Z489,Z5049,Z489,Z489⟩,⟨Z1282,Z7323,Z1282,Z1282⟩,(R u44 (R u36 Z2253 36) 44),Z3651⟩,⟨⟨Z657,Z5409,Z657,Z657⟩,(R u63 Z1557 63),(R u114 Z2602 114),Z4042⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4623,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u114 Z908 114),Z5797,(R u114 Z908 114),(R u114 Z908 114)⟩,(R u44 (R u36 Z1835 36) 44),(R u57 Z2939 57)⟩,⟨⟨(R u7 Z339 7),Z4861,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1146 7),Z6934,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2071,Z3455⟩,⟨⟨Z535,Z5245,Z535,Z535⟩,⟨Z1381,Z7781,Z1381,Z1381⟩,(R Z2321 u61 61),Z3739⟩,⟨⟨(R u7 Z720 7),Z5464,(R u7 Z720 7),(R u7 Z720 7)⟩,(R Z1605 u127 127),Z2649,Z4278⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4723,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u84 Z997 84),Z6041,(R u84 Z997 84),(R u84 Z997 84)⟩,Z1925,(R u121 Z3046 121)⟩,⟨⟨Z386,Z4930,Z386,Z386⟩,⟨(R Z1203 u20 20),Z7019,(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R u121 Z2128 121),Z3531⟩,⟨⟨(R u44 (R u28 Z562 28) 44),Z5318,(R u44 (R u28 Z562 28) 44),(R u44 (R u28 Z562 28) 44)⟩,(R u28 Z1406 28),(R u126 (R u110 Z2393 110) 126),Z3829⟩,⟨⟨Z774,Z5519,Z774,Z774⟩,(R u1 Z1672 1),(R u114 Z2694 114),Z4342⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4434,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z807,Z5636,Z807,Z807⟩,(R u36 Z1771 36),(R u117 Z2852 117)⟩,⟨⟨Z298,Z4792,Z298,Z298⟩,⟨(R u117 Z1056 117),Z6881,(R u117 Z1056 117),(R u117 Z1056 117)⟩,(R u7 Z1992 7),Z3318⟩,⟨⟨Z470,Z5005,Z470,Z470⟩,⟨(R u57 Z1244 57),Z7226,(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R Z2240 u108 108),Z3596⟩,⟨⟨Z625,Z5374,Z625,Z625⟩,(R u62 Z1504 62),(R Z2453 u127 127),Z3976⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4562,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z869,Z5758,Z869,Z869⟩,(R u44 (R u36 Z1823 36) 44),(R Z2904 u64 64)⟩,⟨⟨(R u71 Z321 71),Z4824,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1124 u94 94) u118 118),Z6905,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,(R u36 Z2035 36),Z3422⟩,⟨⟨Z493,Z5195,Z493,Z493⟩,⟨Z1322,Z7458,Z1322,Z1322⟩,(R u44 (R u36 Z2257 36) 44),Z3671⟩,⟨⟨(R Z677 u46 46),Z5424,(R Z677 u46 46),(R Z677 u46 46)⟩,Z1580,(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),Z4086⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4643,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z938 u20 20),Z5809,(R Z938 u20 20),(R Z938 u20 20)⟩,Z1871,(R u121 Z2956 121)⟩,⟨⟨(R u7 Z343 7),Z4878,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1161 71),Z6954,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R Z2079 u100 100),Z3471⟩,⟨⟨Z544,Z5275,Z544,Z544⟩,⟨Z1387,Z7801,Z1387,Z1387⟩,Z2334,Z3759⟩,⟨⟨(R u71 Z733 71),Z5474,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1614,Z2659,Z4306⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4737,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1003 84),Z6089,(R u84 Z1003 84),(R u84 Z1003 84)⟩,(R Z1948 u46 46),(R u121 Z3059 121)⟩,⟨⟨(R u65 Z415 65),Z4939,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1209 84),Z7028,(R u84 Z1209 84),(R u84 Z1209 84)⟩,(R (R Z2186 u108 108) u122 122),Z3547⟩,⟨⟨(R u44 (R u28 Z566 28) 44),Z5324,(R u44 (R u28 Z566 28) 44),(R u44 (R u28 Z566 28) 44)⟩,(R u28 (R Z1415 u20 20) 28),(R u63 Z2404 63),Z3854⟩,⟨⟨Z783,Z5564,Z783,Z783⟩,(R u65 Z1698 65),(R u114 Z2703 114),Z4361⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4443,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z814 1),Z5715,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1791,Z2858⟩,⟨⟨(R u7 Z306 7),Z4799,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1070,Z6887,Z1070,Z1070⟩,(R u7 Z1997 7),Z3335⟩,⟨⟨Z479,Z5022,Z479,Z479⟩,⟨(R u121 Z1268 121),Z7263,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u44 Z2245 44),Z3611⟩,⟨⟨Z646,Z5380,Z646,Z646⟩,(R u62 Z1513 62),Z2463,Z3998⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4584,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u114 Z897 114),Z5769,(R u114 Z897 114),(R u114 Z897 114)⟩,(R u44 (R u36 Z1827 36) 44),Z2923⟩,⟨⟨(R u71 Z327 71),Z4831,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1129,Z6916,Z1129,Z1129⟩,(R u36 Z2042 36),Z3428⟩,⟨⟨Z517,Z5208,Z517,Z517⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z7604,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,(R u44 Z2261 44),Z3696⟩,⟨⟨(R Z699 u94 94),Z5434,(R Z699 u94 94),(R Z699 u94 94)⟩,Z1585,Z2620,Z4195⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4662,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z943,Z5821,Z943,Z943⟩,(R Z1897 u53 53),(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u71 Z363 71),Z4887,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1169 71),Z6976,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u57 Z2089 57),Z3500⟩,⟨⟨Z551,Z5290,Z551,Z551⟩,⟨(R Z1391 u92 92),Z7830,(R Z1391 u92 92),(R Z1391 u92 92)⟩,(R u126 (R u110 Z2377 110) 126),Z3787⟩,⟨⟨(R u71 Z742 71),Z5486,(R u71 Z742 71),(R u71 Z742 71)⟩,(R (R Z1653 u92 92) u94 94),(R Z2663 u113 113),Z4318⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4768,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1012 84),Z6733,(R u84 Z1012 84),(R u84 Z1012 84)⟩,Z1954,(R u44 (R u28 Z3091 28) 44)⟩,⟨⟨(R u65 Z424 65),Z4952,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1219 84),Z7041,(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R u44 Z2198 44),Z3564⟩,⟨⟨Z583,Z5338,Z583,Z583⟩,(R Z1469 u61 61),(R u63 Z2413 63),Z3873⟩,⟨⟨Z794,Z5584,Z794,Z794⟩,Z1712,(R u117 Z2761 117),Z4370⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4461,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z840 65),Z5730,(R u65 Z840 65),(R u65 Z840 65)⟩,(R Z1813 u100 100),Z2878⟩,⟨⟨(R u7 Z310 7),Z4804,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1095,Z6892,Z1095,Z1095⟩,(R u71 Z2013 71),Z3355⟩,⟨⟨Z483,Z5034,Z483,Z483⟩,⟨(R u121 Z1276 121),Z7284,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u44 Z2249 44),Z3644⟩,⟨⟨Z651,Z5395,Z651,Z651⟩,(R u62 Z1519 62),Z2489,Z4021⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4595,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u114 (R u84 Z903 84) 114),Z5786,(R u114 (R u84 Z903 84) 114),(R u114 (R u84 Z903 84) 114)⟩,(R u36 Z1831 36),(R (R Z2930 u118 118) u128 128)⟩,⟨⟨(R u71 Z331 71),Z4852,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1139 7),Z6926,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2054,Z3446⟩,⟨⟨Z523,Z5215,Z523,Z523⟩,⟨(R u28 Z1349 28),Z7702,(R u28 Z1349 28),(R u28 Z1349 28)⟩,(R (R Z2316 u46 46) u61 61),Z3733⟩,⟨⟨(R u7 Z713 7),Z5440,(R u7 Z713 7),(R u7 Z713 7)⟩,(R Z1601 u127 127),Z2638,Z4262⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4667,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z952 84),Z5850,(R u84 Z952 84),(R u84 Z952 84)⟩,(R u117 Z1911 117),(R u57 Z3020 57)⟩,⟨⟨(R u71 Z367 71),Z4921,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1175 71),Z7003,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u121 Z2119 121),Z3506⟩,⟨⟨(R u44 Z555 44),Z5310,(R u44 Z555 44),(R u44 Z555 44)⟩,(R u28 Z1398 28),(R u126 (R u110 Z2386 110) 126),Z3825⟩,⟨⟨(R u71 Z749 71),Z5501,(R u71 Z749 71),(R u71 Z749 71)⟩,(R (R (R Z1658 u92 92) u94 94) u128 128),(R u36 Z2672 36),Z4334⟩⟩,⟨⟨⟨Z287,Z4777,Z287,Z287⟩,⟨(R (R u84 Z1020 84) u92 92),Z6755,(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,Z1963,(R (R (R (R Z3123 u92 92) u108 108) u122 122) u128 128)⟩,⟨⟨(R u65 Z431 65),Z4966,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1223,Z7071,Z1223,Z1223⟩,Z2232,Z3582⟩,⟨⟨(R (R Z596 u92 92) u108 108),Z5344,(R (R Z596 u92 92) u108 108),(R (R Z596 u92 92) u108 108)⟩,Z1484,Z2432,Z3877⟩,⟨⟨Z798,Z5610,Z798,Z798⟩,(R u114 Z1744 114),(R (R u117 (R Z2771 u113 113) 117) u125 125),Z4387⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4427,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z804,Z5630,Z804,Z804⟩,(R Z1760 u100 100),(R u63 Z2830 63)⟩,⟨⟨Z294,Z4788,Z294,Z294⟩,⟨(R Z1046 u53 53),Z6866,(R Z1046 u53 53),(R Z1046 u53 53)⟩,(R u7 Z1986 7),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z456,Z4983,Z456,Z456⟩,⟨Z1232,Z7220,Z1232,Z1232⟩,(R Z2237 u108 108),Z3591⟩,⟨⟨Z605,Z5366,Z605,Z605⟩,(R (R Z1497 u94 94) u125 125),(R Z2450 u127 127),Z3882⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4535,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z854 65),Z5750,(R u65 Z854 65),(R u65 Z854 65)⟩,(R u44 (R u36 Z1820 36) 44),(R Z2899 u64 64)⟩,⟨⟨(R u71 Z318 71),Z4817,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1103,Z6898,Z1103,Z1103⟩,(R u71 Z2022 71),Z3386⟩,⟨⟨Z490,Z5054,Z490,Z490⟩,⟨Z1288,Z7338,Z1288,Z1288⟩,(R u44 Z2254 44),Z3663⟩,⟨⟨Z663,Z5410,Z663,Z663⟩,(R u63 Z1560 63),(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),Z4043⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4631,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u114 Z909 114),Z5799,(R u114 Z909 114),(R u114 Z909 114)⟩,(R u44 (R u36 Z1836 36) 44),(R u57 Z2941 57)⟩,⟨⟨(R u7 Z340 7),Z4866,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1148 7),Z6935,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2076,Z3456⟩,⟨⟨Z538,Z5261,Z538,Z538⟩,⟨Z1384,Z7788,Z1384,Z1384⟩,(R u110 Z2323 110),Z3741⟩,⟨⟨(R u7 Z722 7),Z5465,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1606,Z2656,Z4283⟩⟩,⟨⟨⟨Z194,Z4734,Z194,Z194⟩,⟨(R u84 Z999 84),Z6057,(R u84 Z999 84),(R u84 Z999 84)⟩,Z1928,(R u121 Z3047 121)⟩,⟨⟨Z387,Z4935,Z387,Z387⟩,⟨(R Z1204 u20 20),Z7021,(R Z1204 u20 20),(R Z1204 u20 20)⟩,(R Z2161 u46 46),Z3534⟩,⟨⟨(R u28 Z563 28),Z5319,(R u28 Z563 28),(R u28 Z563 28)⟩,(R u28 Z1407 28),(R u126 (R u110 Z2394 110) 126),Z3830⟩,⟨⟨Z779,Z5540,Z779,Z779⟩,(R u65 Z1689 65),(R u114 (R u84 Z2696 84) 114),Z4343⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4435,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z808,Z5644,Z808,Z808⟩,(R u36 Z1773 36),(R u117 Z2854 117)⟩,⟨⟨(R u7 Z302 7),Z4794,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u117 Z1058 117),Z6884,(R u117 Z1058 117),(R u117 Z1058 117)⟩,(R u7 Z1993 7),Z3319⟩,⟨⟨Z472,Z5010,Z472,Z472⟩,⟨(R u57 Z1245 57),Z7258,(R u57 Z1245 57),(R u57 Z1245 57)⟩,Z2241,Z3606⟩,⟨⟨Z626,Z5375,Z626,Z626⟩,(R u62 Z1507 62),Z2454,Z3986⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4571,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z881,Z5759,Z881,Z881⟩,(R u36 Z1824 36),Z2910⟩,⟨⟨(R u71 Z322 71),Z4827,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1126 u94 94) u118 118),Z6908,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,(R u36 Z2036 36),Z3424⟩,⟨⟨Z499,Z5200,Z499,Z499⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),Z7598,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,(R u44 Z2258 44),Z3675⟩,⟨⟨(R Z678 u46 46),Z5429,(R Z678 u46 46),(R Z678 u46 46)⟩,Z1581,(R (R (R u114 Z2612 114) u118 118) u122 122),Z4096⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4644,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z940 u20 20),Z5814,(R Z940 u20 20),(R Z940 u20 20)⟩,Z1893,(R u121 Z2957 121)⟩,⟨⟨(R u7 Z344 7),Z4881,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1163 71),Z6968,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R Z2081 u100 100),Z3472⟩,⟨⟨Z545,Z5278,Z545,Z545⟩,⟨(R Z1388 u92 92),Z7810,(R Z1388 u92 92),(R Z1388 u92 92)⟩,Z2336,Z3763⟩,⟨⟨(R u71 Z736 71),Z5479,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u28 Z1623 28),(R Z2660 u113 113),Z4307⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4738,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1006 84),Z6701,(R u84 Z1006 84),(R u84 Z1006 84)⟩,(R Z1949 u46 46),(R u121 Z3060 121)⟩,⟨⟨(R u65 Z418 65),Z4944,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1213 84),Z7029,(R u84 Z1213 84),(R u84 Z1213 84)⟩,Z2189,Z3548⟩,⟨⟨Z573,Z5325,Z573,Z573⟩,(R u28 (R Z1419 u20 20) 28),Z2405,Z3861⟩,⟨⟨Z785,Z5569,Z785,Z785⟩,(R u65 Z1700 65),(R u114 (R u84 Z2705 84) 114),Z4362⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4450,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z817 1),Z5718,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1802,(R u117 Z2863 117)⟩,⟨⟨(R u7 Z307 7),Z4800,(R u7 Z307 7),(R u7 Z307 7)⟩,⟨Z1076,Z6888,Z1076,Z1076⟩,(R u71 Z2007 71),Z3341⟩,⟨⟨Z480,Z5026,Z480,Z480⟩,⟨(R u121 Z1270 121),Z7264,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u44 Z2246 44),Z3613⟩,⟨⟨Z647,Z5383,Z647,Z647⟩,(R u62 Z1515 62),(R u44 Z2472 44),Z3999⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4590,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u114 Z899 114),Z5771,(R u114 Z899 114),(R u114 Z899 114)⟩,(R u36 Z1828 36),(R (R Z2925 u118 118) u128 128)⟩,⟨⟨(R u71 Z328 71),Z4833,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1132 7),Z6920,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2044,Z3430⟩,⟨⟨Z518,Z5209,Z518,Z518⟩,⟨Z1341,Z7613,Z1341,Z1341⟩,(R u44 (R u36 Z2262 36) 44),Z3708⟩,⟨⟨Z705,Z5435,Z705,Z705⟩,Z1590,Z2623,Z4247⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4663,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z945 84),Z5830,(R u84 Z945 84),(R u84 Z945 84)⟩,(R u117 Z1900 117),(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u71 Z364 71),Z4895,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1171 71),Z6979,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u57 Z2095 57),Z3501⟩,⟨⟨(R u28 Z552 28),Z5295,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R Z1392 u92 92),Z7847,(R Z1392 u92 92),(R Z1392 u92 92)⟩,(R u126 (R u110 Z2380 110) 126),Z3821⟩,⟨⟨(R u71 Z745 71),Z5489,(R u71 Z745 71),(R u71 Z745 71)⟩,(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z2665 u113 113),Z4319⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4769,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1015 84),Z6736,(R u84 Z1015 84),(R u84 Z1015 84)⟩,(R u110 Z1955 110),(R (R (R Z3119 u92 92) u122 122) u128 128)⟩,⟨⟨(R u65 Z427 65),Z4958,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1220 84),Z7056,(R u84 Z1220 84),(R u84 Z1220 84)⟩,Z2207,Z3566⟩,⟨⟨(R Z593 u92 92),Z5341,(R Z593 u92 92),(R Z593 u92 92)⟩,(R Z1470 u61 61),(R u63 Z2415 63),Z3874⟩,⟨⟨Z795,Z5601,Z795,Z795⟩,Z1717,(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),Z4372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4462,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z843 65),Z5733,(R u65 Z843 65),(R u65 Z843 65)⟩,(R Z1814 u100 100),Z2884⟩,⟨⟨(R u7 Z314 7),Z4806,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1098,Z6893,Z1098,Z1098⟩,(R u71 Z2016 71),Z3357⟩,⟨⟨Z486,Z5037,Z486,Z486⟩,⟨(R u121 Z1277 121),Z7295,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u44 (R u36 Z2250 36) 44),Z3645⟩,⟨⟨Z652,Z5398,Z652,Z652⟩,(R u62 Z1520 62),(R u110 Z2495 110),Z4022⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4603,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z904 84),Z5791,(R u84 Z904 84),(R u84 Z904 84)⟩,(R u44 (R u36 Z1832 36) 44),(R u57 Z2933 57)⟩,⟨⟨(R u71 Z332 71),Z4856,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1141 7),Z6929,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2058,Z3449⟩,⟨⟨Z525,Z5220,Z525,Z525⟩,⟨Z1358,Z7777,Z1358,Z1358⟩,(R (R Z2318 u46 46) u61 61),Z3735⟩,⟨⟨(R u7 Z714 7),Z5441,(R u7 Z714 7),(R u7 Z714 7)⟩,(R Z1602 u127 127),Z2645,Z4263⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4699,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z958,Z5866,Z958,Z958⟩,(R u117 Z1914 117),(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R u71 Z368 71),Z4922,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1182,Z7006,Z1182,Z1182⟩,(R u121 Z2121 121),Z3517⟩,⟨⟨(R u44 (R u28 Z556 28) 44),Z5314,(R u44 (R u28 Z556 28) 44),(R u44 (R u28 Z556 28) 44)⟩,(R u28 Z1400 28),(R u126 (R u110 Z2388 110) 126),Z3826⟩,⟨⟨(R u71 Z751 71),Z5506,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1659,(R u36 Z2674 36),Z4335⟩⟩,⟨⟨⟨Z289,Z4782,Z289,Z289⟩,⟨(R (R u84 Z1021 84) u92 92),Z6853,(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,(R u110 Z1968 110),(R u62 Z3192 62)⟩,⟨⟨Z436,Z4970,Z436,Z436⟩,⟨(R u84 Z1225 84),Z7073,(R u84 Z1225 84),(R u84 Z1225 84)⟩,Z2233,Z3583⟩,⟨⟨(R (R Z597 u92 92) u108 108),Z5345,(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,Z1487,Z2434,Z3878⟩,⟨⟨Z800,Z5612,Z800,Z800⟩,(R u114 Z1746 114),(R u62 Z2786 62),Z4391⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25721 ok25721)
