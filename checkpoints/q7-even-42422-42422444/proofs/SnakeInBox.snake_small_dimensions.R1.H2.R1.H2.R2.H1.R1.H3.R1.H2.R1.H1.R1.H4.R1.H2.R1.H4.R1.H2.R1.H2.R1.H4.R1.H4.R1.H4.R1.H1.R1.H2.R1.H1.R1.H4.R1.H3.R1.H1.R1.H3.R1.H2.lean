import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1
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
private def s33458 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424627) (lf 90117) (lf 90117)) (node (lf 4228112407) (lf 8412724187497681911832) (lf 4228112407) (lf 4228112407)) (node (lf 1468216364241534982) (lf 7822338321638029361206) (lf 1468216364241534982) (lf 1468216364241534982)) (node (lf 66527500738601) (lf 8781415867995595816972) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1400971) (lf 810740301231980584) (lf 1400971) (lf 1400971)) (node (lf 88859811084653856798556166) (lf 8486457122796149047324) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 53331750395921) (lf 119860995244116) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507192074449) (lf 8781505954281794551846) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1543675923) (lf 15033491552) (lf 1543675923) (lf 1543675923)) (node (lf 164929965760524) (lf 9150593959243499175976) (lf 164929965760524) (lf 164929965760524)) (node (lf 1549304248956297240) (lf 8855446078252865290324) (lf 1549304248956297240) (lf 1549304248956297240)) (lf 3482023)) (node (node (lf 5972959257) (lf 9150287705672744402968) (lf 5972959257) (lf 5972959257)) (node (lf 135252682399910) (lf 9150404814656219037748) (lf 135252682399910) (lf 135252682399910)) (node (lf 15101272273) (lf 5682272789415183171592) (lf 15101272273) (lf 15101272273)) (lf 3260743))) (node (node (node (lf 1138823) (lf 3473789) (lf 1138823) (lf 1138823)) (node (lf 6509830173) (lf 92369446043676) (lf 6509830173) (lf 6509830173)) (node (lf 129207314800843) (lf 9150566945342316298294) (lf 129207314800843) (lf 129207314800843)) (node (lf 1080992019110461608) (lf 7674755343157132083220) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 7526974222789667537028) (lf 981879286095626284) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 26940786663433) (lf 9150620974244193681436) (lf 26940786663433) (lf 26940786663433)) (node (lf 6107603027) (lf 136354475212896) (lf 6107603027) (lf 6107603027)) (node (lf 811091) (lf 7305766433879904206896) (lf 811091) (lf 811091))) (node (node (lf 99516071190675) (lf 1080976070084001868) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449600047) (lf 8633886968994110799916) (lf 7449600047) (lf 7449600047)) (node (lf 12765570287955625001034) (lf 9150593986731289870426) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3227927)) (node (node (lf 972865490711117960) (lf 8264916047727113371672) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 991257) (lf 8265060178308352278580) (lf 991257) (lf 991257)) (node (lf 1876069) (lf 6272640657369000624136) (lf 1876069) (lf 1876069)) (lf 3391829))) (node (node (node (lf 13221601413) (lf 810731505138958360) (lf 13221601413) (lf 13221601413)) (node (lf 1335331) (lf 8633886960198017777692) (lf 1335331) (lf 1335331)) (node (lf 114912724082829) (lf 123157785346106) (lf 114912724082829) (lf 114912724082829)) (node (lf 130857655943338) (lf 8781397861293667696666) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 1302667) (lf 954862086377865268) (lf 1302667) (lf 1302667)) (node (lf 15637815465) (lf 8855247895680004816936) (lf 15637815465) (lf 15637815465)) (node (lf 119311307530437) (lf 8855392030659290234956) (lf 119311307530437) (lf 119311307530437)) (node (lf 974951) (lf 8781695118660283990078) (lf 974951) (lf 974951))) (node (node (lf 7822122132367603810436) (lf 1080983766665396314) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 91882494582086001678942224) (lf 126455380754476) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 6510321749) (lf 8855473106447699329120) (lf 6510321749) (lf 6510321749)) (lf 3211559)) (node (node (lf 120409073868947) (lf 8264961083723387158552) (lf 120409073868947) (lf 120409073868947)) (node (lf 516155) (lf 8634058110177997701172) (lf 516155) (lf 516155)) (node (lf 108203214782563847118798918) (lf 8560081958509419560968) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3440993))) (node (node (node (lf 9740061028098481635332) (lf 837755301926486044) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 15369347241) (lf 123155772080156) (lf 15369347241) (lf 15369347241)) (node (lf 7449731147) (lf 8634085135074296856634) (lf 7449731147) (lf 7449731147)) (node (lf 1080995317913796814) (lf 8191210140623480274976) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 5435957257) (lf 1026920779927552054) (lf 5435957257) (lf 5435957257)) (node (lf 129204361732267) (lf 128654135607336) (lf 129204361732267) (lf 129204361732267)) (node (lf 14161600663) (lf 9150611993433217990732) (lf 14161600663) (lf 14161600663)) (lf 25502318684)) (node (node (lf 12282175639) (lf 1117019160754192486) (lf 12282175639) (lf 12282175639)) (node (lf 1482805) (lf 8634085127377715462188) (lf 1482805) (lf 1482805)) (node (lf 14967070879) (lf 855768599447978010) (lf 14967070879) (lf 14967070879)) (lf 3424565)) (node (node (lf 88521223397517) (lf 8412634115505134338072) (lf 88521223397517) (lf 88521223397517)) (node (lf 175926021586976) (lf 9150639001836842729524) (lf 175926021586976) (lf 175926021586976)) (node (lf 135805189808295) (lf 7010429357724455305228) (lf 135805189808295) (lf 135805189808295)) (lf 3441003)))) (node (node (node (node (lf 548871) (lf 3375481) (lf 548871) (lf 548871)) (node (lf 10805829783) (lf 9150593950447406153752) (lf 10805829783) (lf 10805829783)) (node (lf 12027736546106338197510) (lf 9150503894947532996662) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13282196222757368004648) (lf 5903633724897170210836) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 42334217805837) (lf 918826692289069096) (lf 42334217805837) (lf 42334217805837)) (node (lf 100616656707747) (lf 8265123215508996046876) (lf 100616656707747) (lf 100616656707747)) (node (lf 132505178595533) (lf 128657088397396) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507191877809) (lf 8781559997477323096102) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14161191059) (lf 15436144742) (lf 14161191059) (lf 14161191059)) (node (lf 11879686285) (lf 8855473075661373751336) (lf 11879686285) (lf 11879686285)) (node (lf 15101272217) (lf 8855464092651374805076) (lf 15101272217) (lf 15101272217)) (lf 3293449)) (node (node (lf 88520954929289) (lf 7527028270378879615000) (lf 88520954929289) (lf 88520954929289)) (node (lf 450613) (lf 8633913994989921583156) (lf 450613) (lf 450613)) (node (lf 1013431976446263456) (lf 7231799291609604079624) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3195211))) (node (node (node (lf 1335435) (lf 3383707) (lf 1335435) (lf 1335435)) (node (lf 123705863954589) (lf 6715389547731715719196) (lf 123705863954589) (lf 123705863954589)) (node (lf 1053962173263995018) (lf 8855446061760190873654) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 61030076604459) (lf 8781695095570539806740) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 385041) (lf 1053936880133685292) (lf 385041) (lf 385041)) (node (lf 57727112241161) (lf 94569274638376) (lf 57727112241161) (lf 57727112241161)) (node (lf 1794259) (lf 136354743648356) (lf 1794259) (lf 1794259)) (node (lf 2023651) (lf 8781505959779352690736) (lf 2023651) (lf 2023651))) (node (node (lf 117110136283283) (lf 1026937272333533268) (lf 117110136283283) (lf 117110136283283)) (node (lf 16040468655) (lf 7822239236948668891180) (lf 16040468655) (lf 16040468655)) (node (lf 122610245066907) (lf 9150612001129799385178) (lf 122610245066907) (lf 122610245066907)) (lf 3162395)) (node (node (lf 50031738724379) (lf 6715425574329711493144) (lf 50031738724379) (lf 50031738724379)) (node (lf 1414164371814629418) (lf 8855355988668131672116) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1603345245998456900) (lf 7453232278088559411208) (lf 1603345245998456900) (lf 1603345245998456900)) (lf 3277145))) (node (node (node (lf 73735) (lf 10201686040) (lf 73735) (lf 73735)) (node (lf 1859747) (lf 7822239228152575868956) (lf 1859747) (lf 1859747)) (node (lf 936861435992506508) (lf 131953878499386) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 62129856929895) (lf 8781442897289941483546) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1433735) (lf 1026919680147488820) (lf 1433735) (lf 1433735)) (node (lf 1400875) (lf 8264961092519480180776) (lf 1400875) (lf 1400875)) (node (lf 117112082825364) (lf 8486484170782192386124) (lf 117112082825364) (lf 117112082825364)) (node (lf 16712130743) (lf 8781587036667273412678) (lf 16712130743) (lf 16712130743))) (node (node (lf 7822230220957885309060) (lf 1035951068926492768) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 132503030833321) (lf 8633995055385167888428) (lf 132503030833321) (lf 132503030833321)) (node (lf 6241820701) (lf 9150666047623862812768) (lf 6241820701) (lf 6241820701)) (lf 3326247)) (node (node (lf 8043618171440365453450) (lf 102264782405656) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 105015911309487) (lf 8486511179185817124916) (lf 105015911309487) (lf 105015911309487)) (node (lf 128108608643239) (lf 8781505937789120135176) (lf 128108608643239) (lf 128108608643239)) (lf 3391845))) (node (node (node (lf 6198790635083801870468) (lf 954848891969896476) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 12148121733) (lf 131951865233436) (lf 12148121733) (lf 12148121733)) (node (lf 14027448523) (lf 8855464078357723643962) (lf 14027448523) (lf 14027448523)) (node (lf 1080995317645164718) (lf 7969876233336327274528) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 9731940489) (lf 1116992772475125814) (lf 9731940489) (lf 9731940489)) (node (lf 102816082649251) (lf 8265096200508301541416) (lf 102816082649251) (lf 102816082649251)) (node (lf 16577519767) (lf 8855491109851092566092) (lf 16577519767) (lf 16577519767)) (lf 210014640652350)) (node (node (lf 1253401) (lf 1117024658043895920) (lf 1253401) (lf 1253401)) (node (lf 1499191) (lf 9150611975841031946284) (lf 1499191) (lf 1499191)) (node (lf 53332690018337) (lf 1071950177655177258) (lf 53332690018337) (lf 53332690018337)) (lf 3391803)) (node (node (lf 87971467575444) (lf 8043735262827291246616) (lf 87971467575444) (lf 87971467575444)) (node (lf 5570617411) (lf 8264979114614571089974) (lf 5570617411) (lf 5570617411)) (node (lf 9076843046387410583718) (lf 7674512144379207122956) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3162479)))) (node (node (node (node (lf 286739) (lf 3473785) (lf 286739) (lf 286739)) (node (lf 12819095707) (lf 9150611964845915668504) (lf 12819095707) (lf 12819095707)) (node (lf 58829979623499) (lf 8486457137089800208438) (lf 58829979623499) (lf 58829979623499)) (node (lf 128108608659625) (lf 7010483405318030360596) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 95118293082253) (lf 1053934681110429736) (lf 95118293082253) (lf 95118293082253)) (node (lf 127005875298467) (lf 9150566931048665137180) (lf 127005875298467) (lf 127005875298467)) (node (lf 132506252353681) (lf 125358956118106) (lf 132506252353681) (lf 132506252353681)) (node (lf 16174948529) (lf 8781442906086034505770) (lf 16174948529) (lf 16174948529))) (node (node (lf 945840594210685075) (lf 16107233392) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 3288719399) (lf 6715425585324827770924) (lf 3288719399) (lf 3288719399)) (node (lf 136903762026649) (lf 9150621005030519259220) (lf 136903762026649) (lf 136903762026649)) (lf 3162383)) (node (node (lf 119307817394325) (lf 8486258962213521129496) (lf 119307817394325) (lf 119307817394325)) (node (lf 991287) (lf 123157382692916) (lf 991287) (lf 991287)) (node (lf 7181492323) (lf 6125012661583527231496) (lf 7181492323) (lf 7181492323)) (lf 3457357))) (node (node (node (lf 872488965) (lf 3506559) (lf 872488965) (lf 872488965)) (node (lf 123705863938193) (lf 6715425576528734748700) (lf 123705863938193) (lf 123705863938193)) (node (lf 44535388921869) (lf 8855464076158700388406) (lf 44535388921869) (lf 44535388921869)) (node (lf 1630361895557480490) (lf 7010510428015306260502) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 647199) (lf 819754097288069172) (lf 647199) (lf 647199)) (node (lf 7046766601) (lf 98967321215016) (lf 7046766601) (lf 7046766601)) (node (lf 51132995625029) (lf 131957099724906) (lf 51132995625029) (lf 51132995625029)) (node (lf 991349) (lf 8781623053369664536624) (lf 991349) (lf 991349))) (node (node (lf 99516071190661) (lf 1117009264881107028) (lf 99516071190661) (lf 99516071190661)) (node (lf 12819226791) (lf 7822257251347178405932) (lf 12819226791) (lf 12819226791)) (node (lf 122060489244826) (lf 8855491117547673960538) (lf 122060489244826) (lf 122060489244826)) (lf 3375389)) (node (node (lf 87421711769747) (lf 8043591147639215128600) (lf 87421711769747) (lf 87421711769747)) (node (lf 105015911211163) (lf 8412670159695316156468) (lf 105015911211163) (lf 105015911211163)) (node (lf 1892455) (lf 6494019600652427411464) (lf 1892455) (lf 1892455)) (lf 3440987))) (node (node (node (lf 1122439) (lf 1008889888743620632) (lf 1122439) (lf 1122439)) (node (lf 11611218083) (lf 8855256896282189807644) (lf 11611218083) (lf 11611218083)) (node (lf 114362968211596) (lf 8412670162993851039802) (lf 114362968211596) (lf 114362968211596)) (node (lf 7449960527) (lf 8781505947684724785178) (lf 7449960527) (lf 7449960527))) (node (node (lf 1695919) (lf 1116991672695062580) (lf 1695919) (lf 1695919)) (node (lf 58827831877675) (lf 8264979106917989695528) (lf 58827831877675) (lf 58827831877675)) (node (lf 14967054535) (lf 8412724216084984234060) (lf 14967054535) (lf 14967054535)) (node (lf 2039929) (lf 8781623070961850581072) (lf 2039929) (lf 2039929))) (node (node (lf 10256524826167014998022) (lf 1080987065200279648) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1080961229026328744) (lf 8486457131592242069548) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 6510338079) (lf 8855491123045232099428) (lf 6510338079) (lf 6510338079)) (lf 3309867)) (node (node (lf 18143888236557) (lf 119856968712216) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015844192414) (lf 8486529193584326639668) (lf 105015844192414) (lf 105015844192414)) (node (lf 135805324288199) (lf 7674755336560062316552) (lf 135805324288199) (lf 135805324288199)) (lf 3539301))) (node (node (node (lf 756688309946753158) (lf 1026906486007955484) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 810742502202294404) (lf 8412634117704157593628) (lf 810742502202294404) (lf 810742502202294404)) (node (lf 13893198023) (lf 9150666026733141884986) (lf 13893198023) (lf 13893198023)) (node (lf 62129856913457) (lf 8781695102167609573408) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10805715081) (lf 1026922978950807610) (lf 10805715081) (lf 10805715081)) (node (lf 8633913991695816810634) (lf 9150539916047970631720) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1108004269683425430) (lf 8412697198885266473044) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 2040033)) (node (node (lf 48930482233367) (lf 6715317487938654404632) (lf 48930482233367) (lf 48930482233367)) (node (lf 3691307031) (lf 100067638165556) (lf 3691307031) (lf 3691307031)) (node (lf 12986944728738600517664) (lf 5460866824533992112136) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3350935)) (node (node (lf 1302559) (lf 8634031073187070640152) (lf 1302559) (lf 1302559)) (node (lf 117111747289221) (lf 116560447045686) (lf 117111747289221) (lf 117111747289221)) (node (lf 62129454243941) (lf 8781316788803793485836) (lf 62129454243941) (lf 62129454243941)) (lf 3342703)))) (node (node (node (node (lf 1106053) (lf 3375485) (lf 1106053) (lf 1106053)) (node (lf 14966841503) (lf 9150638986443679940632) (lf 14966841503) (lf 14966841503)) (node (lf 99740291233317385788735498) (lf 8412697182392592056374) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 132506789388457) (lf 8560009907512451268628) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 112710479093893) (lf 1116985075893731368) (lf 112710479093893) (lf 112710479093893)) (node (lf 8486322021408760414342) (lf 9150593952646429409308) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8855446076609906966672) (lf 136354072559706) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 958515) (lf 8781505956480817807402) (lf 958515) (lf 958515))) (node (node (lf 46732801155093) (lf 954875280517398604) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228243499) (lf 8043591158634331406380) (lf 4228243499) (lf 4228243499)) (node (lf 52233044189259) (lf 8412724223781565628506) (lf 52233044189259) (lf 52233044189259)) (lf 3293455)) (node (node (lf 7969714099905612644488) (lf 6715389545532692463640) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 991285) (lf 131953475846196) (lf 991285) (lf 991285)) (node (lf 15772475619) (lf 7453178234893030866952) (lf 15772475619) (lf 15772475619)) (lf 3244369))) (node (node (node (lf 1122437) (lf 702645113813434392) (lf 1122437) (lf 1122437)) (node (lf 1008894837821505688) (lf 8043591149838238384156) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 12249052440094493458444) (lf 8855491097756464660534) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 131407411765419) (lf 8781505945485701529622) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1187975) (lf 12080734260) (lf 1187975) (lf 1187975)) (node (lf 97318121824393) (lf 8264952085320225423400) (lf 97318121824393) (lf 97318121824393)) (node (lf 102762974726248130400632900) (lf 8265096220299510841420) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2023543) (lf 8560199081786545356862) (lf 2023543) (lf 2023543))) (node (node (lf 117108525670533) (lf 1026940571136852058) (lf 117108525670533) (lf 117108525670533)) (node (lf 1450033) (lf 116559775957036) (lf 1450033) (lf 1450033)) (node (lf 6510321755) (lf 8634103170363527299168) (lf 6510321755) (lf 6510321755)) (lf 3490077)) (node (node (lf 120407060603027) (lf 9150395792063801491480) (lf 120407060603027) (lf 120407060603027)) (node (lf 12550750362) (lf 9150539922645040398388) (lf 12550750362) (lf 12550750362)) (node (lf 57731273252903) (lf 8191120055436793167880) (lf 57731273252903) (lf 57731273252903)) (lf 3318163))) (node (node (node (lf 1122313) (lf 1116976279800709144) (lf 1122313) (lf 1122313)) (node (lf 15369347235) (lf 8486340029205837201436) (lf 15369347235) (lf 15369347235)) (node (lf 6376005711) (lf 8412697184591615311930) (lf 6376005711) (lf 6376005711)) (node (lf 132507192090799) (lf 7969786161343779700768) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 3288473613) (lf 12214951990) (lf 3288473613) (lf 3288473613)) (node (lf 90068884478223274941366282) (lf 119858042454056) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14564253847) (lf 9150593979034708475980) (lf 14564253847) (lf 14564253847)) (lf 16712130793)) (node (node (lf 100615582834835) (lf 1117018060974129252) (lf 100615582834835) (lf 100615582834835)) (node (lf 1080961228892078224) (lf 8412697176895033917484) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 123710025195727) (lf 9150666050922397696102) (lf 123710025195727) (lf 123710025195727)) (lf 3522861)) (node (node (lf 10478164982626875817996) (lf 128653061865496) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 516145) (lf 8634112153373526245428) (lf 516145) (lf 516145)) (node (lf 127008828350631) (lf 5903624713299868942348) (lf 127008828350631) (lf 127008828350631)) (lf 3309929))) (node (node (node (lf 352267) (lf 1080949681804935196) (lf 352267) (lf 352267)) (node (lf 1026919682631024772) (lf 9150503880653881835548) (lf 1026919682631024772) (lf 1026919682631024772)) (node (lf 16040714439) (lf 126457528238156) (lf 16040714439) (lf 16040714439)) (node (lf 1657386792662138928) (lf 8560081975002093977638) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 14027071633) (lf 13691347020) (lf 14027071633) (lf 14027071633)) (node (lf 26941055131661) (lf 8855419032465845207080) (lf 26941055131661) (lf 26941055131661)) (node (lf 66526963769429) (lf 9150566961834990714964) (lf 66526963769429) (lf 66526963769429)) (lf 3195139)) (node (node (lf 2214797333) (lf 8412417942723020161048) (lf 2214797333) (lf 2214797333)) (node (lf 135802505322663) (lf 8264961099116549947444) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101321433) (lf 7453115184498247565320) (lf 15101321433) (lf 15101321433)) (lf 3547567)) (node (node (lf 6375612447) (lf 8412697165899917639704) (lf 6375612447) (lf 6375612447)) (node (lf 116561924366468) (lf 126456051843126) (lf 116561924366468) (lf 116561924366468)) (node (lf 62129454243881) (lf 7305658327697637818380) (lf 62129454243881) (lf 62129454243881)) (lf 3457393))))) (node (node (node (node (node (lf 155653) (lf 3473779) (lf 155653) (lf 155653)) (node (lf 6375596055) (lf 8486511163792654336024) (lf 6375596055) (lf 6375596055)) (node (lf 12027736546106338197510) (lf 8043699250522946633782) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 66528037642281) (lf 7010555458514021908492) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1663115) (lf 837761898996252712) (lf 1663115) (lf 1663115)) (node (lf 88859811120682653817520134) (lf 8634031075386093895708) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12396716465226540220432) (lf 123159530176596) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 132507192074417) (lf 7453376409769309945894) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1812127763) (lf 15033524320) (lf 1812127763) (lf 1812127763)) (node (lf 11879686315) (lf 8486529186987256873000) (lf 11879686315) (lf 11879686315)) (node (lf 15101272277) (lf 9150593983432754987092) (lf 15101272277) (lf 15101272277)) (lf 3178761)) (node (node (lf 5972893705) (lf 6715371531134182948888) (lf 5972893705) (lf 5972893705)) (node (lf 135252682399894) (lf 102266661453876) (lf 135252682399894) (lf 135252682399894)) (node (lf 123709622460577) (lf 5903633718300100444168) (lf 123709622460577) (lf 123709622460577)) (lf 3293511))) (node (node (node (lf 1204359) (lf 3506557) (lf 1204359) (lf 1204359)) (node (lf 6509830169) (lf 8043537106642709839900) (lf 6509830169) (lf 6509830169)) (node (lf 981897982156300426) (lf 8412724203990356328502) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1117024664621449384) (lf 7969930269934786052116) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 7527046280383705464964) (lf 1008900883591462956) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 57727649128487) (lf 8855491083462813499420) (lf 57727649128487) (lf 57727649128487)) (node (lf 1745107) (lf 126459138850916) (lf 1745107) (lf 1745107)) (node (lf 811059) (lf 7453340386469849055280) (lf 811059) (lf 811059))) (node (node (lf 117108257235091) (lf 981901276328181844) (lf 117108257235091) (lf 117108257235091)) (node (lf 11879702699) (lf 8855247897879028072492) (lf 11879702699) (lf 11879702699)) (node (lf 12765570287955625000986) (lf 8486529214475047567450) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3277079)) (node (node (lf 1269787) (lf 8633850929201975492632) (lf 1269787) (lf 1269787)) (node (lf 1531963) (lf 8412634130898297126964) (lf 1531963) (lf 1531963)) (node (lf 13134604255219359170628) (lf 6494001586253917896712) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 3424597))) (node (node (node (lf 1220741) (lf 819738704393715736) (lf 1220741) (lf 1220741)) (node (lf 2886000675) (lf 9150395794262824747036) (lf 2886000675) (lf 2886000675)) (node (lf 112713566560397) (lf 125356808634426) (lf 112713566560397) (lf 112713566560397)) (node (lf 129207784521898) (lf 7010528444612839030810) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 1433739) (lf 981883684142137396) (lf 1433739) (lf 1433739)) (node (lf 15637749897) (lf 9150395800859894513704) (lf 15637749897) (lf 15637749897)) (node (lf 119311307415701) (lf 9150539935839179931724) (lf 119311307415701) (lf 119311307415701)) (node (lf 974903) (lf 8191291225207982391364) (lf 974903) (lf 974903))) (node (node (lf 7822230220957885309074) (lf 1117012563684425818) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 132503030849709) (lf 136350985551916) (lf 132503030849709) (lf 132503030849709)) (node (lf 6510321741) (lf 9150621011627589025888) (lf 6510321741) (lf 6510321741)) (lf 3227943)) (node (node (lf 6862900449933387776138) (lf 8412535036313332006936) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 516151) (lf 8855419039062914973748) (lf 516151) (lf 516151)) (node (lf 108203214782563847118798886) (lf 7305766411889671651336) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3490145))) (node (node (node (lf 9740061028098951421958) (lf 10470088732) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 12148088965) (lf 125354795368476) (lf 12148088965) (lf 12148088965)) (node (lf 6375989319) (lf 8855446063959214129210) (lf 6375989319) (lf 6375989319)) (node (lf 1080995317913796782) (lf 8560145022098342395936) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 3288604689) (lf 1035927979182309430) (lf 3288604689) (lf 3288604689)) (node (lf 102815948431523) (lf 131952670539816) (lf 102815948431523) (lf 102815948431523)) (node (lf 16577716423) (lf 8634112166567665778764) (lf 16577716423) (lf 16577716423)) (lf 7986864223)) (node (node (lf 12282159251) (lf 1080992562758418538) (lf 12282159251) (lf 12282159251)) (node (lf 3557187605) (lf 9150593961442522431532) (lf 3557187605) (lf 3557187605)) (node (lf 1008928926708908190) (lf 936836691275677728) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3522869)) (node (node (lf 86322065875085) (lf 8633995044390051610648) (lf 86322065875085) (lf 86322065875085)) (node (lf 4765294659) (lf 9150666023434607001652) (lf 4765294659) (lf 4765294659)) (node (lf 9076870068535266394310) (lf 7231790286609372577804) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3457387)))) (node (node (node (node (lf 155659) (lf 3408249) (lf 155659) (lf 155659)) (node (lf 12819112095) (lf 8486529178191163850776) (lf 12819112095) (lf 12819112095)) (node (lf 15503843527) (lf 8043735279319965663286) (lf 15503843527) (lf 15503843527)) (node (lf 13282196226605860044840) (lf 7010456383720266088468) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 81000833945388945089052676) (lf 1026913083346157608) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 100617059377319) (lf 8412697168098940895260) (lf 100617059377319) (lf 100617059377319)) (node (lf 132506252353741) (lf 131955623329876) (lf 132506252353741) (lf 132506252353741)) (node (lf 16175145169) (lf 8781587019075087368230) (lf 16175145169) (lf 16175145169))) (node (node (lf 10403111059) (lf 15436177510) (lf 10403111059) (lf 10403111059)) (node (lf 96768634470540) (lf 9150620980841263448104) (lf 96768634470540) (lf 96768634470540)) (node (lf 16711884953) (lf 9150611997831264501844) (lf 16711884953) (lf 16711884953)) (lf 3326217)) (node (node (lf 119307817394327) (lf 7822176175558769311768) (lf 119307817394327) (lf 119307817394327)) (node (lf 8120623157) (lf 112162266251316) (lf 8120623157) (lf 8120623157)) (node (lf 1859683) (lf 7453160220494521352200) (lf 1859683) (lf 1859683)) (lf 3244363))) (node (node (node (lf 1335443) (lf 3408255) (lf 1335443) (lf 1335443)) (node (lf 123705863954585) (lf 6862963500321660567580) (lf 123705863954585) (lf 123705863954585)) (node (lf 1053962173398212746) (lf 9150593966940080570422) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 1630363545429098570) (lf 7010483406417541988374) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 647185) (lf 1080958477897957420) (lf 647185) (lf 647185)) (node (lf 3288670217) (lf 7822194198753371848744) (lf 3288670217) (lf 3288670217)) (node (lf 1728659) (lf 128658296356966) (lf 1728659) (lf 1728659)) (node (lf 2023635) (lf 8781541988576371720240) (lf 2023635) (lf 2023635))) (node (node (lf 86321931657349) (lf 1026937272601968724) (lf 86321931657349) (lf 86321931657349)) (node (lf 11745452199) (lf 8043600165833586163756) (lf 11745452199) (lf 11745452199)) (node (lf 122610245001371) (lf 8634112174264247173210) (lf 122610245001371) (lf 122610245001371)) (lf 3195163)) (node (node (lf 50031738740763) (lf 98966247473176) (lf 50031738740763) (lf 50031738740763)) (node (lf 1414164371814629402) (lf 9150503893848021368884) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15369789637) (lf 8191102041038283653128) (lf 15369789637) (lf 15369789637)) (lf 3342681))) (node (node (node (lf 188423) (lf 954846692946640920) (lf 188423) (lf 188423)) (node (lf 11476983971) (lf 8043600157037493141532) (lf 11476983971) (lf 11476983971)) (node (lf 936861435992506508) (lf 136351925076026) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7584211051) (lf 7453340374375221149722) (lf 7584211051) (lf 7584211051))) (node (node (lf 1695879) (lf 1026919680415924276) (lf 1695879) (lf 1695879)) (node (lf 32438747504683) (lf 8412535045109425029160) (lf 32438747504683) (lf 32438747504683)) (node (lf 118761551593620) (lf 8634058123372137234508) (lf 118761551593620) (lf 118761551593620)) (node (lf 2023655) (lf 8781650087062056714310) (lf 2023655) (lf 2023655))) (node (node (lf 1237015) (lf 1053965467167572064) (lf 1237015) (lf 1237015)) (node (lf 132503030833297) (lf 8043735273822407524396) (lf 132503030833297) (lf 132503030833297)) (node (lf 6241755165) (lf 8634112179761805312100) (lf 6241755165) (lf 6241755165)) (lf 3162411)) (node (node (lf 8043618172539877081226) (lf 9150422813661565763608) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 105015911309471) (lf 8634085131775761973300) (lf 105015911309471) (lf 105015911309471)) (node (lf 135805726957799) (lf 7453376393276635529224) (lf 135805726957799) (lf 135805726957799)) (lf 3424613))) (node (node (node (lf 684626317392527492) (lf 954848892238331932) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 15369412781) (lf 136349911810076) (lf 15369412781) (lf 15369412781)) (node (lf 14027448519) (lf 9150611983537613340730) (lf 14027448519) (lf 14027448519)) (node (lf 1076488969238724782) (lf 8191237162221244547104) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 10805715085) (lf 12483387450) (lf 10805715085) (lf 10805715085)) (node (lf 129205167022243) (lf 8412670153098246389800) (lf 129205167022243) (lf 129205167022243)) (node (lf 1108007568621060294) (lf 9150639015030982262860) (lf 1108007568621060294) (lf 1108007568621060294)) (lf 210014640521278)) (node (node (lf 1677910037) (lf 1117024658312331376) (lf 1677910037) (lf 1677910037)) (node (lf 3691405351) (lf 9150620983040286703660) (lf 3691405351) (lf 3691405351)) (node (lf 53332689952801) (lf 936853183950094398) (lf 53332689952801) (lf 53332689952801)) (lf 3473723)) (node (node (lf 87971467575436) (lf 8265096191712208519192) (lf 87971467575436) (lf 87971467575436)) (node (lf 1613893) (lf 8412553067204515938358) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266164902) (lf 7969660049559096819724) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3244399)))) (node (node (node (node (lf 548883) (lf 3539321) (lf 548883) (lf 548883)) (node (lf 14966579355) (lf 8634112137980363456536) (lf 14966579355) (lf 14966579355)) (node (lf 99739700883462732043010058) (lf 8634031089679745056822) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136905372803303) (lf 7674566191972782178324) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 112710479126669) (lf 1080956278606266408) (lf 112710479126669) (lf 112710479126669)) (node (lf 127005875364007) (lf 8412724189696705167388) (lf 127005875364007) (lf 127005875364007)) (node (lf 1080987069898670284) (lf 126458467762266) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 1085498367650955440) (lf 7305766430581369323562) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1220629) (lf 16107266160) (lf 1220629) (lf 1220629)) (node (lf 4228259887) (lf 98967589650476) (lf 4228259887) (lf 4228259887)) (node (lf 136904298930329) (lf 8855491114249139077204) (lf 136904298930329) (lf 136904298930329)) (lf 3211535)) (node (node (lf 119307280490633) (lf 8633832914803465977880) (lf 119307280490633) (lf 119307280490633)) (node (lf 8120623145) (lf 125356405981236) (lf 8120623145) (lf 8120623145)) (node (lf 15504023779) (lf 6272586614173472079880) (lf 15504023779) (lf 15504023779)) (lf 3490125))) (node (node (node (lf 4630585349) (lf 3539327) (lf 4630585349) (lf 4630585349)) (node (lf 123705863905425) (lf 98966515908636) (lf 123705863905425) (lf 123705863905425)) (node (lf 42336231399437) (lf 9150611981338590085174) (lf 42336231399437) (lf 42336231399437)) (node (lf 13355938164155175485482) (lf 7010555464011580047382) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 647215) (lf 819754091852234763) (lf 647215) (lf 647215)) (node (lf 11879653543) (lf 7527082322370501181480) (lf 11879653543) (lf 11879653543)) (node (lf 46734814781461) (lf 136355146301546) (lf 46734814781461) (lf 46734814781461)) (node (lf 958565) (lf 8781650074967428808752) (lf 958565) (lf 958565))) (node (node (lf 117108257235077) (lf 1117009265149542484) (lf 117108257235077) (lf 117108257235077)) (node (lf 16040452263) (lf 8412553061706957799468) (lf 16040452263) (lf 16040452263)) (node (lf 122060489179290) (lf 9150639022727563657306) (lf 122060489179290) (lf 122060489179290)) (lf 3391773)) (node (node (lf 102815008792731) (lf 8264952076524132401176) (lf 102815008792731) (lf 102815008792731)) (node (lf 12752216234) (lf 8486457135990288580660) (lf 12752216234) (lf 12752216234)) (node (lf 57731273482311) (lf 7010528434717234380808) (lf 57731273482311) (lf 57731273482311)) (lf 3473755))) (node (node (node (lf 1237127) (lf 1026904287253135384) (lf 1237127) (lf 1237127)) (node (lf 12148088995) (lf 102265050841116) (lf 12148088995) (lf 12148088995)) (node (lf 1695823) (lf 8486457139288823463994) (lf 1695823) (lf 1695823)) (node (lf 110620845065368920025317422) (lf 8781541976481743814682) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 7600842271574581133446) (lf 1116991672963498036) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 58827831894059) (lf 8633913988392851816488) (lf 58827831894059) (lf 58827831894059)) (node (lf 16577716441) (lf 8486511192379956658252) (lf 16577716441) (lf 16577716441)) (node (lf 8121147481) (lf 8781695132953935151192) (lf 8121147481) (lf 8121147481))) (node (node (lf 10256632912558071889926) (lf 1117015861950873696) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 8855234388183685070992) (lf 8634031084182186917932) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 6376087583) (lf 9150639028225121796196) (lf 6376087583) (lf 6376087583)) (lf 3375405)) (node (node (lf 15944730714125) (lf 123155503644696) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015844126878) (lf 8634103146174271488052) (lf 105015844126878) (lf 105015844126878)) (node (lf 128108608413863) (lf 8191264170624869285896) (lf 128108608413863) (lf 128108608413863)) (lf 3359079))) (node (node (node (lf 1138699) (lf 1035913685531148316) (lf 1138699) (lf 1138699)) (node (lf 1026919682631073954) (lf 8486421093999130017820) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 14966972619) (lf 116561923440716) (lf 14966972619) (lf 14966972619)) (node (lf 62129856716849) (lf 7305676356389798494246) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 11879456905) (lf 1053944576715079738) (lf 11879456905) (lf 11879456905)) (node (lf 8633913990596238000266) (lf 8265123222106065813544) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1108007568620961942) (lf 8486484175180238897236) (lf 1108007568620961942) (lf 1108007568620961942)) (lf 1974497)) (node (node (lf 1677910025) (lf 85772107743256) (lf 1677910025) (lf 1677910025)) (node (lf 34638307581975) (lf 7527091336166825705524) (lf 34638307581975) (lf 34638307581975)) (node (lf 12986944728738600452128) (lf 5534653800828964536328) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3375425)) (node (node (lf 2214846491) (lf 8855392002071987912728) (lf 2214846491) (lf 2214846491)) (node (lf 125907840311429) (lf 119858981978166) (lf 125907840311429) (lf 125907840311429)) (node (lf 66527500755045) (lf 7010456379322219577356) (lf 66527500755045) (lf 66527500755045)) (lf 3375473)))) (node (node (node (node (lf 1138821) (lf 3391869) (lf 1138821) (lf 1138821)) (node (lf 1318945) (lf 9150666008041444212760) (lf 1318945) (lf 1318945)) (node (lf 120410416455883) (lf 8486484158687564480566) (lf 120410416455883) (lf 120410416455883)) (node (lf 136904835899561) (lf 8781370836397368541204) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 112711552835717) (lf 810742494416699399) (lf 112711552835717) (lf 112711552835717)) (node (lf 8486322024707295297670) (lf 8855464061865049227292) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1080987069898670224) (lf 125359358771296) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 974947) (lf 8781541985277836836906) (lf 974947) (lf 974947))) (node (node (lf 46731190509573) (lf 981896878281670732) (lf 46731190509573) (lf 46731190509573)) (node (lf 7449468971) (lf 8264952087519248678956) (lf 7449468971) (lf 7449468971)) (node (lf 51133398212635) (lf 8486511200076538052698) (lf 51133398212635) (lf 51133398212635)) (lf 3326223)) (node (node (lf 972865490711134356) (lf 94568200896536) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 8120606745) (lf 136351522422836) (lf 8120606745) (lf 8120606745)) (node (lf 15504007331) (lf 7010483398720960593928) (lf 15504007331) (lf 15504007331)) (lf 3293521))) (node (node (node (lf 13221568645) (lf 702645114081869848) (lf 13221568645) (lf 13221568645)) (node (lf 1008894837821505680) (lf 8264952078723155656732) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 12249052438445024641036) (lf 9150639002936354357302) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 129207851638955) (lf 8560262110191096102934) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1302673) (lf 918833285130780679) (lf 1302673) (lf 1302673)) (node (lf 128104984289447) (lf 8412526037910170271784) (lf 128104984289447) (lf 128104984289447)) (node (lf 102762974726248130400632852) (lf 8412670172889455689804) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 991351) (lf 8781560010671462629438) (lf 991351) (lf 991351))) (node (node (lf 117110136348821) (lf 1035947770391609434) (lf 117110136348821) (lf 117110136348821)) (node (lf 3288703017) (lf 119858310889516) (lf 3288703017) (lf 3288703017)) (node (lf 6241869909) (lf 8855464099248444571744) (lf 6241869909) (lf 6241869909)) (lf 3522845)) (node (node (lf 120409073885339) (lf 6863008534118911098904) (lf 120409073885339) (lf 120409073885339)) (node (lf 104466155389082) (lf 8265123228703135580212) (lf 104466155389082) (lf 104466155389082)) (node (lf 56631493189671) (lf 7010555456314998652936) (lf 56631493189671) (lf 56631493189671)) (lf 3342687))) (node (node (node (lf 79790579942186610048679940) (lf 810733703893778460) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 15369412771) (lf 112160655638556) (lf 15369412771) (lf 15369412771)) (node (lf 7449747535) (lf 8486484160886587736122) (lf 7449747535) (lf 7449747535)) (node (lf 132507192058063) (lf 8191147090228696973344) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 5435957261) (lf 954863185621057590) (lf 5435957261) (lf 5435957261)) (node (lf 90068884532267570048622602) (lf 123156577386536) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 16577667223) (lf 8486529206778466173004) (lf 16577667223) (lf 16577667223)) (lf 16712016089)) (node (node (lf 10268893331) (lf 1117018061242564708) (lf 10268893331) (lf 10268893331)) (node (lf 3691421747) (lf 8486484153190006341676) (lf 3691421747) (lf 3691421747)) (node (lf 15101321423) (lf 9150666053121420951658) (lf 15101321423) (lf 15101321423)) (lf 3178801)) (node (node (lf 10478164980977407000588) (lf 131951596797976) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 516129) (lf 8855473082258443518004) (lf 516129) (lf 516129)) (node (lf 135805726941383) (lf 6124985642184786214924) (lf 135805726941383) (lf 135805726941383)) (lf 3342697))) (node (node (node (lf 614411) (lf 1116978478555529244) (lf 614411) (lf 614411)) (node (lf 1026919682631073924) (lf 8043735265026314502172) (lf 1026919682631073924) (lf 1026919682631073924)) (node (lf 16040845519) (lf 128656551526476) (lf 16040845519) (lf 16040845519)) (node (lf 1657386792661942320) (lf 8781442903887011250214) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 14027202705) (lf 14228185172) (lf 14027202705) (lf 14027202705)) (node (lf 164929965760554) (lf 9150566937645734903848) (lf 164929965760554) (lf 164929965760554)) (node (lf 53332287332377) (lf 8412724220483030745172) (lf 53332287332377) (lf 53332287332377)) (lf 3252619)) (node (node (lf 1677893641) (lf 8486204919017992585240) (lf 1677893641) (lf 1677893641)) (node (lf 135802505322647) (lf 8412535051706494795828) (lf 135802505322647) (lf 135802505322647)) (node (lf 123710025179297) (lf 8190984947447971807240) (lf 123710025179297) (lf 123710025179297)) (lf 3162439)) (node (node (lf 2080595991) (lf 8634058094784834912280) (lf 2080595991) (lf 2080595991)) (node (lf 125358017388676) (lf 128655075131446) (lf 125358017388676) (lf 125358017388676)) (node (lf 66527500754985) (lf 8781397853597086302220) (lf 66527500754985) (lf 66527500754985)) (lf 3482023))))) (node (node (node (node (node (lf 286725) (lf 3506547) (lf 286725) (lf 286725)) (node (lf 6375858207) (lf 8634085116382599184408) (lf 6375858207) (lf 6375858207)) (node (lf 1468229558381068294) (lf 8265060179407863906358) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 13282196226605860044900) (lf 8781505939988143390732) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 1155085) (lf 11275395112) (lf 1155085) (lf 1155085)) (node (lf 88859811120685952419553286) (lf 8855392004271011168284) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 12396716473473078771728) (lf 125358553464916) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16175194321) (lf 7674737338654227218470) (lf 16175194321) (lf 16175194321))) (node (node (lf 10134659219) (lf 15301927012) (lf 10134659219) (lf 10134659219)) (node (lf 97318390292621) (lf 8855464068462118993960) (lf 97318390292621) (lf 97318390292621)) (node (lf 16711885013) (lf 8486529211176512684116) (lf 16711885013) (lf 16711885013)) (lf 3227913)) (node (node (lf 88520954929301) (lf 6862945483724127797272) (lf 88520954929301) (lf 88520954929301)) (node (lf 135252212498582) (lf 8264979113515059462196) (lf 135252212498582) (lf 135252212498582)) (node (lf 15101272225) (lf 6272568599774962565128) (lf 15101272225) (lf 15101272225)) (lf 3342663))) (node (node (node (lf 1335431) (lf 3539325) (lf 1335431) (lf 1335431)) (node (lf 87046200935750735069642768) (lf 8264898035527627112476) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1053955576194228362) (lf 8486511180285328752694) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 1925227) (lf 8191291198819703324692) (lf 1925227) (lf 1925227))) (node (node (lf 7527046286980775231620) (lf 1008900883859898412) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 2751782921) (lf 9150638988642703196188) (lf 2751782921) (lf 2751782921)) (node (lf 14698586323) (lf 128658162139236) (lf 14698586323) (lf 14698586323)) (node (lf 679987) (lf 7969849220534656024624) (lf 679987) (lf 679987))) (node (node (lf 99516339626131) (lf 1008922873824018516) (lf 99516339626131) (lf 99516339626131)) (node (lf 11879702695) (lf 9150395803058917769260) (lf 11879702695) (lf 11879702695)) (node (lf 12765570287955624935450) (lf 8634103167064992415834) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3293463)) (node (node (lf 32437673631771) (lf 8855211858086892765208) (lf 32437673631771) (lf 32437673631771)) (node (lf 34638576050203) (lf 8486421107193269551156) (lf 34638576050203) (lf 34638576050203)) (node (lf 1603345245998456930) (lf 7010510420318724866056) (lf 1603345245998456930) (lf 1603345245998456930)) (lf 3473749))) (node (node (node (lf 13221666949) (lf 837753102903230488) (lf 13221666949) (lf 13221666949)) (node (lf 1368227) (lf 100066027552796) (lf 1368227) (lf 1368227)) (node (lf 114912724033677) (lf 126456320278586) (lf 114912724033677) (lf 114912724033677)) (node (lf 1071985919098699946) (lf 8781415875692177211418) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1695883) (lf 1008905281637974068) (lf 1695883) (lf 1695883)) (node (lf 128104984289417) (lf 100066832859176) (lf 128104984289417) (lf 128104984289417)) (node (lf 118761551708356) (lf 8265123241897275113548) (lf 118761551708356) (lf 118761551708356)) (node (lf 16712130791) (lf 8191327254005001420868) (lf 16712130791) (lf 16712130791))) (node (node (lf 7822230218758660702340) (lf 1026943869403299936) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 132503030849705) (lf 7822338316140471222316) (lf 132503030849705) (lf 132503030849705)) (node (lf 6510321693) (lf 8855491120846208843872) (lf 6510321693) (lf 6510321693)) (lf 3260711)) (node (node (lf 8043492070650799079562) (lf 8486322012608304431128) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 516127) (lf 9150566944242804670516) (lf 516127) (lf 516127)) (node (lf 131407277777123) (lf 7453340364479616499720) (lf 131407277777123) (lf 131407277777123)) (lf 3514795))) (node (node (node (lf 92919001325701) (lf 10470121500) (lf 92919001325701) (lf 92919001325701)) (node (lf 15369412777) (lf 126454307012636) (lf 15369412777) (lf 15369412777)) (node (lf 7449731143) (lf 8486529196882861523002) (lf 7449731143) (lf 7449731143)) (node (lf 8855513644349823500462) (lf 8781505950983259668512) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5436088337) (lf 1080963975187660854) (lf 5436088337) (lf 5436088337)) (node (lf 129204227498147) (lf 136350717116456) (lf 129204227498147) (lf 129204227498147)) (node (lf 14966907031) (lf 8855473095452583051340) (lf 14966907031) (lf 14966907031)) (lf 7449862207)) (node (node (lf 12282224791) (lf 1117021359509012586) (lf 12282224791) (lf 12282224791)) (node (lf 1387172460461703188) (lf 8634103141776224976940) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1843297) (lf 1044923082332766240) (lf 1843297) (lf 1843297)) (lf 3408183)) (node (node (lf 88521223348365) (lf 8855355973274968883224) (lf 88521223348365) (lf 88521223348365)) (node (lf 5033730115) (lf 102266795671606) (lf 5033730115) (lf 5033730115)) (node (lf 9076870068535266394278) (lf 7305577262904345001996) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3506539)))) (node (node (node (node (lf 286731) (lf 3424633) (lf 286731) (lf 286731)) (node (lf 14966595743) (lf 8634103130781108699160) (lf 14966595743) (lf 14966595743)) (node (lf 126457663250566) (lf 8265096208204882935862) (lf 126457663250566) (lf 126457663250566)) (node (lf 132506789404901) (lf 8559982885914686996500) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 81000834017446539126980612) (lf 1035920282332479528) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 127005338443943) (lf 8634058096983858167836) (lf 127005338443943) (lf 127005338443943)) (node (lf 123709085556881) (lf 136353669906516) (lf 123709085556881) (lf 123709085556881)) (node (lf 16175145137) (lf 8781650069469870669862) (lf 16175145137) (lf 16175145137))) (node (node (lf 14161207443) (lf 15704580202) (lf 14161207443) (lf 14161207443)) (node (lf 1433647) (lf 9150638995239772962856) (lf 1433647) (lf 1433647)) (node (lf 136904298930389) (lf 8634112170965712289876) (lf 136904298930389) (lf 136904298930389)) (lf 3178765)) (node (node (lf 119307280507017) (lf 8043537104443686584344) (lf 119307280507017) (lf 119307280507017)) (node (lf 450601) (lf 116560312827956) (lf 450601) (lf 450601)) (node (lf 6913040483) (lf 7969669054559328321544) (lf 6913040483) (lf 6913040483)) (lf 3293515))) (node (node (node (lf 729663413244969092) (lf 3441023) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 88521223381137) (lf 7822194192156302082076) (lf 88521223381137) (lf 88521223381137)) (node (lf 1679437) (lf 8486529194683838267446) (lf 1679437) (lf 1679437)) (node (lf 1630363545429098538) (lf 7969714098252183502870) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 253963) (lf 1116987274916986924) (lf 253963) (lf 253963)) (node (lf 7046832169) (lf 9150359772062875484200) (lf 7046832169) (lf 7046832169)) (node (lf 14698569875) (lf 131956831289446) (lf 14698569875) (lf 14698569875)) (node (lf 1859795) (lf 7969930285327948841008) (lf 1859795) (lf 1859795))) (node (node (lf 99516339658901) (lf 1035944471856726100) (lf 99516339658901) (lf 99516339658901)) (node (lf 12819226795) (lf 8264961094718503436332) (lf 12819226795) (lf 12819226795)) (node (lf 120410684874907) (lf 8855473103149164445786) (lf 120410684874907) (lf 120410684874907)) (lf 3277083)) (node (node (lf 85232590831888008332066826) (lf 7527082313574408159256) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1414164371814563866) (lf 8043735278220454035508) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 15638241477) (lf 8560036922513145774088) (lf 15638241477) (lf 15638241477)) (lf 3359067))) (node (node (node (lf 319495) (lf 954846693215076376) (lf 319495) (lf 319495)) (node (lf 15235080355) (lf 8264961085922410414108) (lf 15235080355) (lf 15235080355)) (node (lf 114362968260748) (lf 8412634134196832010298) (lf 114362968260748) (lf 114362968260748)) (node (lf 7584211047) (lf 7969849208440028119066) (lf 7584211047) (lf 7584211047))) (node (node (lf 1433759) (lf 1053941277911760948) (lf 1433759) (lf 1433759)) (node (lf 58827026571307) (lf 9150404808059149271080) (lf 58827026571307) (lf 58827026571307)) (node (lf 14564352199) (lf 8855419052257054507084) (lf 14564352199) (lf 14564352199)) (node (lf 16577781943) (lf 8781650089261079969866) (lf 16577781943) (lf 16577781943))) (node (node (lf 30238650343447) (lf 1053965467436007520) (lf 30238650343447) (lf 30238650343447)) (node (lf 132503030800529) (lf 8265096202707324796972) (lf 132503030800529) (lf 132503030800529)) (node (lf 1826911) (lf 8855473108646722584676) (lf 1826911) (lf 1826911)) (lf 3195179)) (node (node (lf 1286173) (lf 112160387203096) (lf 1286173) (lf 1286173)) (node (lf 860289795624386718) (lf 8855446060660679245876) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 131407277777095) (lf 8191246156226359771144) (lf 131407277777095) (lf 131407277777095)) (lf 3457381))) (node (node (node (lf 756683911430455428) (lf 981870490002604060) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 15369347205) (lf 7822338307344378200092) (lf 15369347205) (lf 15369347205)) (node (lf 14966989007) (lf 9150620990736868098106) (lf 14966989007) (lf 14966989007)) (node (lf 1974385) (lf 8560262115688654241824) (lf 1974385) (lf 1974385))) (node (node (lf 11879456909) (lf 981886982677020730) (lf 11879456909) (lf 11879456909)) (node (lf 6862972516324592599178) (lf 8634031081983163662376) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 999917878626533526) (lf 9150666036628746534988) (lf 999917878626533526) (lf 999917878626533526)) (lf 210014103650366)) (node (node (lf 18143619768329) (lf 6198808653873847435288) (lf 18143619768329) (lf 18143619768329)) (node (lf 4228309031) (lf 9150638997438796218412) (lf 4228309031) (lf 4228309031)) (node (lf 53332287299617) (lf 972881980969123902) (lf 53332287299617) (lf 53332287299617)) (lf 3506491)) (node (node (lf 86321998758028) (lf 8412670144302153367576) (lf 86321998758028) (lf 86321998758028)) (node (lf 55531042086981) (lf 9150422830154240180278) (lf 55531042086981) (lf 55531042086981)) (node (lf 9076870067985174806694) (lf 8191020978444014092300) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3285391)))) (node (node (node (node (lf 548899) (lf 3187075) (lf 548899) (lf 548899)) (node (lf 12819095703) (lf 9150620972045170425880) (lf 12819095703) (lf 12819095703)) (node (lf 99740291179273090748661770) (lf 9150539923744552026166) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136904835915945) (lf 7969714097152671875092) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 112711552868493) (lf 1080956278874701864) (lf 112711552868493) (lf 112711552868493)) (node (lf 6715398561535624495238) (lf 8486511165991677591580) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1008921229322190992) (lf 128657491050586) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 958563) (lf 7453340383171314171946) (lf 958563) (lf 958563))) (node (node (lf 29139004497941) (lf 16644104312) (lf 29139004497941) (lf 29139004497941)) (node (lf 7449485359) (lf 7527082324569524437036) (lf 7449485359) (lf 7449485359)) (node (lf 1117015867454554264) (lf 9150639019429028773972) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 3244303)) (node (node (lf 119307817394313) (lf 9150341748868272947224) (lf 119307817394313) (lf 119307817394313)) (node (lf 434217) (lf 126455917625396) (lf 434217) (lf 434217)) (node (lf 15772459235) (lf 7010456377123196321800) (lf 15772459235) (lf 15772459235)) (lf 3178833))) (node (node (node (lf 9463472261) (lf 1105931) (lf 9463472261) (lf 9463472261)) (node (lf 725166411895472272) (lf 7527082315773431414812) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 44535388872717) (lf 8634112154473037873206) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407411962059) (lf 7305766419586253045782) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 81605370723245044590002182) (lf 837768496066019380) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11342766217) (lf 7822230227550390878248) (lf 11342766217) (lf 11342766217)) (node (lf 51133264076869) (lf 136355548954736) (lf 51133264076869) (lf 51133264076869)) (node (lf 958549) (lf 8781532989073698357310) (lf 958549) (lf 958549))) (node (node (lf 117110136316053) (lf 1008926172358901850) (lf 117110136316053) (lf 117110136316053)) (node (lf 16040583343) (lf 9150422824656682041388) (lf 16040583343) (lf 16040583343)) (node (lf 120410617757850) (lf 9150666044325327929434) (lf 120410617757850) (lf 120410617757850)) (lf 3440925)) (node (node (lf 120407194837147) (lf 8412526029114077249560) (lf 120407194837147) (lf 120407194837147)) (node (lf 12752216218) (lf 8634031088580233429044) (lf 12752216218) (lf 12752216218)) (node (lf 61029942616135) (lf 7305676339897124077576) (lf 61029942616135) (lf 61029942616135)) (lf 3490139))) (node (node (node (lf 1368199) (lf 1035911486507892760) (lf 1368199) (lf 1368199)) (node (lf 15369314467) (lf 7822257242551085383708) (lf 15369314467) (lf 15369314467)) (node (lf 5436465227) (lf 8855392020763685584954) (lf 5436465227) (lf 5436465227)) (node (lf 132507192090855) (lf 8781695098869074690074) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1187857) (lf 837769595577647158) (lf 1187857) (lf 1187857)) (node (lf 58827831861283) (lf 9150422822457658785832) (lf 58827831861283) (lf 58827831861283)) (node (lf 14967054487) (lf 8634085144969901506636) (lf 14967054487) (lf 14967054487)) (lf 8121032793)) (node (node (lf 10256632915856673923078) (lf 1117015862219309152) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 1080961229026328720) (lf 8855392013067104190508) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 12913153249393756454942) (lf 9150666049822886068324) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3391789)) (node (node (lf 18143888187405) (lf 125354526933016) (lf 18143888187405) (lf 18143888187405)) (node (lf 105015575691422) (lf 8855464075059188760628) (lf 105015575691422) (lf 105015575691422)) (node (lf 131407143526599) (lf 5534689831825006821388) (lf 131407143526599) (lf 131407143526599)) (lf 3457383))) (node (node (node (lf 106507) (lf 1053928083772227612) (lf 106507) (lf 106507)) (node (lf 1026915284316078212) (lf 8633995046589074866204) (lf 1026915284316078212) (lf 1026915284316078212)) (node (lf 16040714443) (lf 119860458373196) (lf 16040714443) (lf 16040714443)) (node (lf 62129454063665) (lf 8781415882289246978086) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14026940553) (lf 1080966174479351866) (lf 14026940553) (lf 14026940553)) (node (lf 8633913991695749628042) (lf 8486484150990983086120) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1108007568218308758) (lf 8634058127770183745620) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 16644964576)) (node (node (lf 48929945346057) (lf 7822122132363240767512) (lf 48929945346057) (lf 48929945346057)) (node (lf 93696104730988573316399126) (lf 7822239241346715402292) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12986944727638820388896) (lf 5682227753418909384712) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3408193)) (node (node (lf 2214846487) (lf 9150539907251877609496) (lf 2214846487) (lf 2214846487)) (node (lf 125908377182341) (lf 123157516910646) (lf 125908377182341) (lf 125908377182341)) (node (lf 57731273498665) (lf 8781343810401557757964) (lf 57731273498665) (lf 57731273498665)) (lf 3408241)))) (node (node (node (node (lf 1204357) (lf 3416479) (lf 1204357) (lf 1204357)) (node (lf 2214830105) (lf 6641584557038233780252) (lf 2214830105) (lf 2214830105)) (node (lf 129206509478091) (lf 8634058111277509328950) (lf 129206509478091) (lf 129206509478091)) (node (lf 1117024664621465828) (lf 7453367392674450538516) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 112711552966797) (lf 810742499986800684) (lf 112711552966797) (lf 112711552966797)) (node (lf 1384489) (lf 9150611967044938924060) (lf 1384489) (lf 1384489)) (node (lf 1080987069898653840) (lf 128657893703776) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 974931) (lf 8781559999676346351658) (lf 974931) (lf 974931))) (node (node (lf 46732801187861) (lf 1026932874555457612) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228243495) (lf 8412526040109193527340) (lf 4228243495) (lf 4228243495)) (node (lf 52232909840411) (lf 8634085152666482901082) (lf 52232909840411) (lf 52232909840411)) (lf 3162391)) (node (node (lf 972861642219094152) (lf 7822194189957278826520) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 335897) (lf 7822338320538517733428) (lf 335897) (lf 335897)) (node (lf 15772442787) (lf 7969714090555602108424) (lf 15772442787) (lf 15772442787)) (lf 3342673))) (node (node (node (lf 10000375941) (lf 756688302966505483) (lf 10000375941) (lf 10000375941)) (node (lf 1008894837821472912) (lf 8412526031313100505116) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 12249052440094493409292) (lf 9150666024534118629430) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 130857656139978) (lf 7010483408616565243930) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 1433745) (lf 918833289358835764) (lf 1433745) (lf 1433745)) (node (lf 128104447402121) (lf 8486313014205142695976) (lf 128104447402121) (lf 128104447402121)) (node (lf 102762974726246480931749908) (lf 8486457149184428113996) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8121147495) (lf 8781587032269226901566) (lf 8121147495) (lf 8121147495))) (node (node (lf 117110136283269) (lf 1053962168901124186) (lf 117110136283269) (lf 117110136283269)) (node (lf 7583703085) (lf 123156845821996) (lf 7583703085) (lf 7583703085)) (node (lf 6241869901) (lf 9150612004428334268512) (lf 6241869901) (lf 6241869901)) (lf 3178785)) (node (node (lf 120407194820755) (lf 100065759117336) (lf 120407194820755) (lf 120407194820755)) (node (lf 1564735) (lf 8412697181293080428596) (lf 1564735) (lf 1564735)) (node (lf 61029808136231) (lf 7453277314084833198088) (lf 61029808136231) (lf 61029808136231)) (lf 3375457))) (node (node (node (lf 9739988966106397196292) (lf 810733704162213916) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12148121769) (lf 116558702215196) (lf 12148121769) (lf 12148121769)) (node (lf 5302214727) (lf 9150566947541339553850) (lf 5302214727) (lf 5302214727)) (node (lf 132507192058031) (lf 7674701306558673305632) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 2214731785) (lf 981884783653765174) (lf 2214731785) (lf 2214731785)) (node (lf 90068884532267569981440010) (lf 125355600674856) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14967005383) (lf 8634103159368411021388) (lf 14967005383) (lf 14967005383)) (lf 136905708339416)) (node (node (lf 100615985504407) (lf 1053968765970890854) (lf 100615985504407) (lf 100615985504407)) (node (lf 3959857203) (lf 9150566939844758159404) (lf 3959857203) (lf 3959857203)) (node (lf 15101321375) (lf 666609718516678668) (lf 15101321375) (lf 15101321375)) (lf 3244337)) (node (node (lf 10478164982626875768844) (lf 136349643374616) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 4228259873) (lf 9150620987438333214772) (lf 4228259873) (lf 4228259873)) (node (lf 135805726941351) (lf 6272559594774731063308) (lf 135805726941351) (lf 135805726941351)) (lf 3359083))) (node (node (node (lf 1155211) (lf 1116978478823964700) (lf 1155211) (lf 1155211)) (node (lf 1368103) (lf 8265096193911231774748) (lf 1368103) (lf 1368103)) (node (lf 1712209) (lf 131955086458956) (lf 1712209) (lf 1712209)) (node (lf 1657386792259289136) (lf 8191210143922015158310) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 7674638256168252833928) (lf 14228217940) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1351106279510458380) (lf 8634085125178692206632) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 66526426865689) (lf 8486511196778003169364) (lf 66526426865689) (lf 66526426865689)) (lf 3318163)) (node (node (lf 2214797321) (lf 8633778871607937433624) (lf 2214797321) (lf 2214797321)) (node (lf 135801968320663) (lf 8486322028001467220020) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101321425) (lf 5534689829625983565832) (lf 15101321425) (lf 15101321425)) (lf 3211591)) (node (node (lf 4228112411) (lf 8855419023669752184856) (lf 4228112411) (lf 4228112411)) (node (lf 125358554259588) (lf 131953610063926) (lf 125358554259588) (lf 125358554259588)) (node (lf 66528037642341) (lf 6494019602851450667020) (lf 66528037642341) (lf 66528037642341)) (lf 3359091))))) (node (node (node (node (node (lf 548869) (lf 3252619) (lf 548869) (lf 548869)) (node (lf 10805829787) (lf 8855446045267516456984) (lf 10805829787) (lf 10805829787)) (node (lf 1468229558850871302) (lf 8412634131997808754742) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 13282160193960349040680) (lf 8781541968785162420236) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 42333143932933) (lf 11275427880) (lf 42333143932933) (lf 42333143932933)) (node (lf 88859811120685952352403462) (lf 9150539909450900865052) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 123709085573325) (lf 126458065109076) (lf 123709085573325) (lf 123709085573325)) (node (lf 16175194289) (lf 8781541983078813581350) (lf 16175194289) (lf 16175194289))) (node (node (lf 10403094675) (lf 15301959780) (lf 10403094675) (lf 10403094675)) (node (lf 11611234445) (lf 9150611973642008690728) (lf 11611234445) (lf 11611234445)) (node (lf 14564368537) (lf 8634103163766457532500) (lf 14564368537) (lf 14564368537)) (lf 3260681)) (node (node (lf 119307280507029) (lf 92369177608216) (lf 119307280507029) (lf 119307280507029)) (node (lf 1107989974220062870) (lf 8412553066105004310580) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 15101206689) (lf 7010438362724686807048) (lf 15101206689) (lf 15101206689)) (lf 3162443))) (node (node (node (lf 1204363) (lf 3359103) (lf 1204363) (lf 1204363)) (node (lf 88521357631641) (lf 9150341751067296202780) (lf 88521357631641) (lf 88521357631641)) (node (lf 8634058124478226456714) (lf 8634085132875273601078) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 61030076801099) (lf 8191327227616722354196) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 253969) (lf 1035922481624170540) (lf 253969) (lf 253969)) (node (lf 7046766631) (lf 6641602578033813061672) (lf 7046766631) (lf 7046766631)) (node (lf 14295916691) (lf 131956697071716) (lf 14295916691) (lf 14295916691)) (node (lf 13651122103079349665842) (lf 8191210149419573297200) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 117108525670547) (lf 1008922874092453972) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819243183) (lf 100067101294636) (lf 12819243183) (lf 12819243183)) (node (lf 12765561280206010400794) (lf 8855464095949909688410) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3326231)) (node (node (lf 32437539397651) (lf 9150359763266782461976) (lf 32437539397651) (lf 32437539397651)) (node (lf 32439015923739) (lf 8633995059783214399540) (lf 32439015923739) (lf 32439015923739)) (node (lf 1603345245797105732) (lf 7305658325498614562824) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 3490133))) (node (node (node (lf 1613957) (lf 10201653272) (lf 1613957) (lf 1613957)) (node (lf 1400995) (lf 7527091322972686172188) (lf 1400995) (lf 1400995)) (node (lf 114362968260804) (lf 128655343566906) (lf 114362968260804) (lf 114362968260804)) (node (lf 1957999) (lf 7010555466210603302938) (lf 1957999) (lf 1957999))) (node (node (lf 1302663) (lf 1008905281906409524) (lf 1302663) (lf 1302663)) (node (lf 1044931881915957384) (lf 7822239234749645635624) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 118761551708308) (lf 8412697194487219961932) (lf 118761551708308) (lf 118761551708308)) (node (lf 2040055) (lf 8781560015069509140550) (lf 2040055) (lf 2040055))) (node (node (lf 7822230220957683957892) (lf 1026943869671735392) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 97318390276241) (lf 8412634126500250615852) (lf 97318390276241) (lf 97318390276241)) (node (lf 6241820749) (lf 9150639026026098540640) (lf 6241820749) (lf 6241820749)) (lf 3309863)) (node (node (lf 8043618172539944263818) (lf 9150404799263056248856) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 4228341815) (lf 8412724202890844700724) (lf 4228341815) (lf 4228341815)) (node (lf 128108608643271) (lf 7969849198544423469064) (lf 128108608643271) (lf 128108608643271)) (lf 3375461))) (node (node (node (lf 92919001391241) (lf 918820095219302428) (lf 92919001391241) (lf 92919001391241)) (node (lf 15369314437) (lf 128653330300956) (lf 15369314437) (lf 15369314437)) (node (lf 7449862223) (lf 8634103149472806371386) (lf 7449862223) (lf 7449862223)) (node (lf 1080995317913600174) (lf 7674728328156437577760) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 5436219409) (lf 1116992772206690358) (lf 5436219409) (lf 5436219409)) (node (lf 129205167038635) (lf 8043735271623384268840) (lf 129205167038635) (lf 129205167038635)) (node (lf 16577716375) (lf 9150621000632472748108) (lf 16577716375) (lf 16577716375)) (lf 210014640652382)) (node (node (lf 6715326495144419672198) (lf 1117021359777448042) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1482900) (lf 8855464070661142249516) (lf 1482900) (lf 1482900)) (node (lf 53332690018385) (lf 1071944680097038368) (lf 53332690018385) (lf 53332690018385)) (lf 3359035)) (node (node (lf 720662262378037388) (lf 9150503878454858579992) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 5033746499) (lf 8043618185729653817398) (lf 5033746499) (lf 5033746499)) (node (lf 8781695141208057757862) (lf 7453151215494289850380) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3539307)))) (node (node (node (node (lf 548875) (lf 3449251) (lf 548875) (lf 548875)) (node (lf 10671579287) (lf 8855464059666025971736) (lf 10671579287) (lf 10671579287)) (node (lf 1663051) (lf 8412670160794827784246) (lf 1663051) (lf 1663051)) (node (lf 136904835916005) (lf 6493974571253223391252) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 81000834017453136398098442) (lf 1035920282600914984) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 127005875314855) (lf 8855419025868775440412) (lf 127005875314855) (lf 127005875314855)) (node (lf 132505178579089) (lf 123159932829786) (lf 132505178579089) (lf 132505178579089)) (node (lf 132506789224625) (lf 7010555475006696325162) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14161240211) (lf 15704612970) (lf 14161240211) (lf 14161240211)) (node (lf 3288719403) (lf 9150666016837537234984) (lf 3288719403) (lf 3288719403)) (node (lf 123709622493337) (lf 8855473099850629562452) (lf 123709622493337) (lf 123709622493337)) (lf 3195149)) (node (node (lf 88520954912905) (lf 8264898033328603856920) (lf 88520954912905) (lf 88520954912905)) (node (lf 450585) (lf 119858847760436) (lf 450585) (lf 450585)) (node (lf 7181475939) (lf 8191029983444245594120) (lf 7181475939) (lf 7181475939)) (lf 3342667))) (node (node (node (lf 1089541) (lf 3473791) (lf 1089541) (lf 1089541)) (node (lf 123705863938201) (lf 8043555121041219354652) (lf 123705863938201) (lf 123705863938201)) (node (lf 44535388921925) (lf 8634103147273783115830) (lf 44535388921925) (lf 44535388921925)) (node (lf 1630363545428901930) (lf 8191075027137100775446) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 385055) (lf 819754091852234759) (lf 385055) (lf 385055)) (node (lf 57727649128457) (lf 6715425583125804515368) (lf 57727649128457) (lf 57727649128457)) (node (lf 1744981) (lf 136354877866086) (lf 1744981) (lf 1744981)) (node (lf 16510632146) (lf 8560262124484747264048) (lf 16510632146) (lf 16510632146))) (node (node (lf 117108525703317) (lf 1053958870097805396) (lf 117108525703317) (lf 117108525703317)) (node (lf 16040452267) (lf 8633895976193365557292) (lf 16040452267) (lf 16040452267)) (node (lf 122060489244874) (lf 9150621008329054142554) (lf 122060489244874) (lf 122060489244874)) (lf 3326235)) (node (node (lf 85232590957989897410068490) (lf 7822230218754297856024) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1414162721943142426) (lf 8265096207105371308084) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 127558718603460) (lf 8781397851398063046664) (lf 127558718603460) (lf 127558718603460)) (lf 3391835))) (node (node (node (lf 581639) (lf 981868290979348504) (lf 581639) (lf 581639)) (node (lf 15235113123) (lf 8412535038512355262492) (lf 15235113123) (lf 15235113123)) (node (lf 112713499443340) (lf 8043735281518988918842) (lf 112713499443340) (lf 112713499443340)) (node (lf 7449960551) (lf 8191210137324945391642) (lf 7449960551) (lf 7449960551))) (node (node (lf 1695903) (lf 1080962875676033076) (lf 1695903) (lf 1695903)) (node (lf 32438613270563) (lf 102265856147496) (lf 32438613270563) (lf 32438613270563)) (node (lf 14564352151) (lf 9150566957436944203852) (lf 14564352151) (lf 14564352151)) (node (lf 2023607) (lf 8560262142076933308496) (lf 2023607) (lf 2023607))) (node (node (lf 84022336846697872777953286) (lf 1080987064931844192) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 797232803100295312) (lf 8412670155297269645356) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 6510338139) (lf 9150621013826612281444) (lf 6510338139) (lf 6510338139)) (lf 3244331)) (node (node (lf 18143888236565) (lf 116558433779736) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015844192430) (lf 9150593965840568942644) (lf 105015844192430) (lf 105015844192430)) (node (lf 131407277777063) (lf 8781541966586139164680) (lf 131407277777063) (lf 131407277777063)) (lf 3506533))) (node (node (node (lf 756688309476966532) (lf 1008892087766876188) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 15369412741) (lf 8265060165114212745244) (lf 15369412741) (lf 15369412741)) (node (lf 16040730831) (lf 9150639005135377612858) (lf 16040730831) (lf 16040730831)) (node (lf 62129856913489) (lf 8781650066171335786528) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14026940557) (lf 1008908580441292858) (lf 14026940557) (lf 14026940557)) (node (lf 8633859947400709554314) (lf 8855392010868080934952) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1108007568621060246) (lf 8265123246295321624660) (lf 1108007568621060246) (lf 1108007568621060246)) (lf 2040049)) (node (node (lf 2214797335) (lf 6641530511643681980440) (lf 2214797335) (lf 2214797335)) (node (lf 4228309015) (lf 9150666019036560490540) (lf 4228309015) (lf 4228309015)) (node (lf 12986944728738600517712) (lf 1071961172771455038) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3522875)) (node (node (lf 87971467526284) (lf 8486457120597125791768) (lf 87971467526284) (lf 87971467526284)) (node (lf 125908377247941) (lf 112162400469046) (lf 125908377247941) (lf 125908377247941)) (node (lf 1908841) (lf 8559955859918876213260) (lf 1908841) (lf 1908841)) (lf 3309935)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3219847) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 14966579351) (lf 8855491081263790243864) (lf 14966579351) (lf 14966579351)) (node (lf 99740291233317385855918090) (lf 8265123229802647207990) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 136905372803301) (lf 8191075026037589147668) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 95118293049477) (lf 1116985075625295912) (lf 95118293049477) (lf 95118293049477)) (node (lf 8486285992611741450374) (lf 8634085118581622439964) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1080978823360118928) (lf 131956025983066) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 958547) (lf 8560145027595900534826) (lf 958547) (lf 958547))) (node (node (lf 46731190542357) (lf 16644137080) (lf 46731190542357) (lf 46731190542357)) (node (lf 3154468903) (lf 7822230229749414133804) (lf 3154468903) (lf 3154468903)) (node (lf 1794139) (lf 9150666041026793046100) (lf 1794139) (lf 1794139)) (lf 3260687)) (node (node (lf 720660063086346376) (lf 6641602569237720039448) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 434201) (lf 128654940913716) (lf 434201) (lf 434201)) (node (lf 15369789603) (lf 7305604282303086018568) (lf 15369789603) (lf 15369789603)) (lf 3211601))) (node (node (node (lf 10000343173) (lf 136348770959367) (lf 10000343173) (lf 10000343173)) (node (lf 8264866511433774596240) (lf 7822230220953321111580) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 12249052440094493458500) (lf 9150620988537844842550) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 131407411962027) (lf 8560145016600784257046) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1187979) (lf 12080701492) (lf 1187979) (lf 1187979)) (node (lf 15637749927) (lf 8043591156435308150824) (lf 15637749927) (lf 15637749927)) (node (lf 48933972254741) (lf 8043735291414593568844) (lf 48933972254741) (lf 48933972254741)) (node (lf 958517) (lf 8191246185913173721150) (lf 958517) (lf 958517))) (node (node (lf 99516339626117) (lf 1008926172627337306) (lf 99516339626117) (lf 99516339626117)) (node (lf 8781505959783715651750) (lf 112161729380396) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 999919527894007962) (lf 8486529217773582450784) (lf 999919527894007962) (lf 999919527894007962)) (lf 3473693)) (node (node (lf 102814874558611) (lf 8633886957998994522136) (lf 102814874558611) (lf 102814874558611)) (node (lf 104466155389082) (lf 8855392017465150701620) (lf 104466155389082) (lf 104466155389082)) (node (lf 61029942616103) (lf 7453250292487068925960) (lf 61029942616103) (lf 61029942616103)) (lf 3244383))) (node (node (node (lf 1630343) (lf 1116976279532273688) (lf 1630343) (lf 1630343)) (node (lf 12148121763) (lf 8043618171436002656284) (lf 12148121763) (lf 12148121763)) (node (lf 5436465223) (lf 9150539925943575281722) (lf 5436465223) (lf 5436465223)) (node (lf 132507192090831) (lf 7010555469509138186272) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1140957193) (lf 12214919222) (lf 1140957193) (lf 1140957193)) (node (lf 90067113590792198824411146) (lf 116559507521576) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16577667271) (lf 8855446073854818779212) (lf 16577667271) (lf 16577667271)) (lf 13872496543863466164312)) (node (node (lf 10256632915856606773254) (lf 1053967666459263076) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1080961229026295952) (lf 9150539918246993887276) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 15101321435) (lf 9150639029324633423974) (lf 15101321435) (lf 15101321435)) (lf 3457325)) (node (node (lf 10478164982626875818004) (lf 126454038577176) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 860289795624386718) (lf 9150611980239078457396) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 131407143526567) (lf 5682263784414951669772) (lf 131407143526567) (lf 131407143526567)) (lf 3178857))) (node (node (node (lf 221195) (lf 1053928084040663068) (lf 221195) (lf 221195)) (node (lf 1026919682362589316) (lf 8855355975473992138780) (lf 1026919682362589316) (lf 1026919682362589316)) (node (lf 14966972615) (lf 123158993305676) (lf 14966972615) (lf 14966972615)) (node (lf 1657386792662138960) (lf 7305703377987562766374) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 11879587985) (lf 1116994971498381370) (lf 11879587985) (lf 11879587985)) (node (lf 1417261) (lf 8634058103580927934504) (lf 1417261) (lf 1417261)) (node (lf 1777753) (lf 8855419056655101018196) (lf 1777753) (lf 1777753)) (lf 3187075)) (node (node (lf 5972893719) (lf 8043483061248158040088) (lf 5972893719) (lf 5972893719)) (node (lf 105015642742935) (lf 8043600170231632674868) (lf 105015642742935) (lf 105015642742935)) (node (lf 123710025179345) (lf 7010393326728413020168) (lf 123710025179345) (lf 123710025179345)) (lf 3522881)) (node (node (lf 4228128799) (lf 8265123213309972791320) (lf 4228128799) (lf 4228128799)) (node (lf 125358554316997) (lf 125356540198966) (lf 125358554316997) (lf 125358554316997)) (node (lf 66528037642343) (lf 7010483400919983849484) (lf 66528037642343) (lf 66528037642343)) (lf 3441009)))) (node (node (node (node (lf 1335429) (lf 3441021) (lf 1335429) (lf 1335429)) (node (lf 53328528777241) (lf 6862945485923151052828) (lf 53328528777241) (lf 53328528777241)) (node (lf 129207314784459) (lf 8855419040162426601526) (lf 129207314784459) (lf 129207314784459)) (node (lf 9150666052579048063144) (lf 7674728321559367811092) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 6346382602072256233604) (lf 11543863340) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3288670247) (lf 8634112140179386712092) (lf 3288670247) (lf 3288670247)) (node (lf 1728595) (lf 131956428636256) (lf 1728595) (lf 1728595)) (node (lf 974899) (lf 8781587021274110623786) (lf 974899) (lf 974899))) (node (node (lf 86321931657363) (lf 1035940073810214988) (lf 86321931657363) (lf 86321931657363)) (node (lf 7449468967) (lf 8486313016404165951532) (lf 7449468967) (lf 7449468967)) (node (lf 50033349713947) (lf 8855446081551400173658) (lf 50033349713947) (lf 50033349713947)) (lf 3211543)) (node (node (lf 972865490711134344) (lf 8043555118842196099096) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 991273) (lf 8043699249423435006004) (lf 991273) (lf 991273)) (node (lf 1053968771944571042) (lf 8191075019440519381000) (lf 1053968771944571042) (lf 1053968771944571042)) (lf 3375445))) (node (node (node (lf 1155205) (lf 810731504870522904) (lf 1155205) (lf 1155205)) (node (lf 1008894837687255184) (lf 8486313007608072929308) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 114912724082885) (lf 116560715481146) (lf 114912724082885) (lf 114912724082885)) (node (lf 130857656139946) (lf 7305658335394219212826) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 1695889) (lf 954862086109429812) (lf 1695889) (lf 1695889)) (node (lf 11879653513) (lf 8633886966795087544360) (lf 11879653513) (lf 11879653513)) (node (lf 102762974726248130400518164) (lf 8634031101774372962380) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8121147447) (lf 8781650082664010203198) (lf 8121147447) (lf 8121147447))) (node (node (lf 6641530511650192507012) (lf 1080983766396960858) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7583703081) (lf 125355869110316) (lf 7583703081) (lf 7583703081)) (node (lf 6241869853) (lf 8634112177562782056544) (lf 6241869853) (lf 6241869853)) (lf 3162407)) (node (node (lf 120409073901723) (lf 7822239225953552613400) (lf 120409073901723) (lf 120409073901723)) (node (lf 4228341815) (lf 8486484157588052852788) (lf 4228341815) (lf 4228341815)) (node (lf 65427854647335) (lf 7674638242969750470664) (lf 65427854647335) (lf 65427854647335)) (lf 3408225))) (node (node (node (lf 9740061023700435124228) (lf 819740903416971292) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11611218053) (lf 119857237147676) (lf 11611218053) (lf 11611218053)) (node (lf 6375989323) (lf 8412724206189379584058) (lf 6375989323) (lf 6375989323)) (node (lf 131407411994831) (lf 7969849211738563002400) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 3288473609) (lf 1008906381418037302) (lf 3288473609) (lf 3288473609)) (node (lf 102816082665643) (lf 126455112319016) (lf 102816082665643) (lf 102816082665643)) (node (lf 14967005335) (lf 8855464088253328293964) (lf 14967005335) (lf 14967005335)) (lf 958557)) (node (node (lf 10671562903) (lf 1080990363735162982) (lf 10671562903) (lf 10671562903)) (node (lf 3959873587) (lf 8412724198492798189612) (lf 3959873587) (lf 3959873587)) (node (lf 14967070927) (lf 720652914045222924) (lf 14967070927) (lf 14967070927)) (lf 3309873)) (node (node (lf 88521223397525) (lf 8043699234030272217112) (lf 88521223397525) (lf 88521223397525)) (node (lf 401441) (lf 8855491096656953032756) (lf 401441) (lf 401441)) (node (lf 131407143297191) (lf 6493920523659648335884) (lf 131407143297191) (lf 131407143297191)) (lf 3391851))) (node (node (node (lf 1269899) (lf 774711504212951080) (lf 1269899) (lf 1269899)) (node (lf 88858040197222780681601030) (lf 8412670146501176623132) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 62128917192781) (lf 136353133035596) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194345) (lf 8560145025396877279270) (lf 16175194345) (lf 16175194345))) (node (node (lf 1204243) (lf 14630871130) (lf 1204243) (lf 1204243)) (node (lf 164929764409356) (lf 8855446054063609479208) (lf 164929764409356) (lf 164929764409356)) (node (lf 66526963769369) (lf 8634085149367948017748) (lf 66526963769369) (lf 66526963769369)) (lf 3350935)) (node (node (lf 48930482233353) (lf 8855139800492854706200) (lf 48930482233353) (lf 48930482233353)) (node (lf 104465886920854) (lf 8633895980591412068404) (lf 104465886920854) (lf 104465886920854)) (node (lf 123710025113761) (lf 5903624711100845686792) (lf 123710025113761) (lf 123710025113761)) (lf 3227975)) (node (node (lf 6375596059) (lf 9150566928849641881624) (lf 6375596059) (lf 6375596059)) (node (lf 1630279) (lf 136351656640566) (lf 1630279) (lf 1630279)) (node (lf 62129454227497) (lf 7010528436916257636364) (lf 62129454227497) (lf 62129454227497)) (lf 3391859))))))
set_option maxRecDepth 524288 in
private def p33458 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ec7db856d044a1c4280fc07f0426404a036c05100d94076083802c9e2b00e478a4b1996320e645ae501b8412034a80cc24504e91d363a682dc9dfb00ec77e451f8a3e146c3fe4f97809a3e5a38bc0f100d502d638b80b49f6f11547db501781f6405623580d2a02703ec808c46d01a51bfe37f808ca01f19cc241500d80f23ee2805c77b0e0540261f38fee9f233e4405a4f77862e3dda803c0fb2009205e3be8789902e1e22802c0810646034a213c083084d3e5e1b68286900f012405a8711102a1c0c02f80051ef10d2e1a580d28eff02d47cb81508e2b02d43888715102a201c381877f00ba001c200500386ee0f5a800c50307f110ae041842a9fff015419280d29ff707f403b8ffa9ffb0dcc3a34ffb82063fe61b98fb89fef11540248fa6880701242014ff39fe602d27fac79509053fce38a870500bd1c6e38d80b49fe301240b681509fdf18a420c4fed8ad63c4237dc0490df53fae38880b49ef33de41404fe982e61d1a3ffc81d0ffe1a9a7f3c68f06ad3f960b680dd05420c443a34fa3809200cc02e4f858ad612123a3c0491f461ee43a3827f002200147c24fa380921c243928fa29f233e44142473d8d1e0d4a37cc2f7069d005e00b80b50e7a1be23a8c7b90ea13e2e0408f8a8f0b1dc43c246ff8dfe02d27f1c03f060e3f8612382708e271c4c05a4f11816a121478887109fbf09141384fdd8206053a16bc3a505ad3dce02a8f7299b7348c2088cda9fb701e416b4fd990561da640e87689faf03b4184834e8dfb1bf43ce4fd59faa045408c8a829fab27c408e897c9fa70c9414a4fd18dc2202c40e881a9ee70c947b94fcf90561ebe40e87ae9f9b191c2f24fcb9f321d3a406c80f10191c6638c80b48f4320743d04fc9851e0e027e3c21507093f1610883d69f870d7c1e383aa904f20a44138f5a9f8306240374fbf88de034a7dec03700dd1d3605a873d0e991d2e40a874a9f77090c2de82868e87201c3a14705900e1c127dcc04b016a3e5c0ab4fb781ce02d23b3c8290ecd3bd607c858304791c3e40b870e8eb71d6c1a047fd8d4e1b8477a87fc9f6b3ec43754fb38d623d6c7d8c6e11dea209a7d4cedd0f8d3e5640b874c9f233e543a1473f809a3ea237fc711102a1c3237ec0b50dfe1c6a37bc73f0e8e1bdc37e87030f063e427d7c71501691bee05a87110e2a1bdc37d87030efe3e467c8805e9f5b201c3bf4fab8e8e1ee43c14fa984860a027d3c3e708113e960b98f749e6700dc79947218096037c1558173016a1c4438a86f70df61c0c3908fa380b6000c0a74fa180723c4a7cfc0831f3b11a40694f9b9f2e02d27c9cf9301693e6640387209f2f1c847cac8070e293e4e38b8f2f029d1d7e37e875e9f23001c201471d902a1c727bac05b016a3dd4381472d8fda1cb27c0cf810e7d3e3e0fd814e80d701440354f8d902a1cfa034c05100d11cae40b872a9f17091c17a477b902a1dea7c4c0b50e561cf640b8712844b1bdc39e8224838f01fc0e34f87820a059a391c7230fda1d127c2c14f00b63e0e38e8f81902a1c0a13dc08104f53c960418f249eff1bf43a34f7d86620e127bdc82b0fbf20743ef4f798e8e02d437e871884f70cb4178427384e6007c13d41cb80fe072a7bbc24304fd072e08581ca8eb702d43ad8f75902a1c427b9c245052901be028806e9ee301541988245052d1fe633c87018e021fe27b7c6bb0dd23b7e76f86d69e0700ec78143d180fe072a1e7c3d1019a0f3a126c24d0d5d3db62a2821f0ae13dae0b083849ed306a40eb4f5b8d761baa2b9c6e10ae63d6c40d4f679e5200b27b2c4a30a0a3d7a7b1c6c30dd53d8609683669ebf04ec2634f5d8f423d6e40e87be9eb3128c283812f098d3d5e09a83669003200435347ad8e6a1e8e40787a28e631eb441487309eab1e7c7a9c8290f593d4607b834e8ec3203c3b04f4f8056167a7a6c093046207aa7a5c24f065e0bba7a4c32d05d93d1e19582ee9e8b0fbc22347c1883e111a24ec80d101e1f02249c493017e12727a1c24707713d061da83b90102091c19682ee9e7f139426e81109e7b014407982bf00d13cee04184710855188e37886f30c453ce61a0873f102a1d6a79bc0bb017e158a79ac0570d961032799c05101e2063c0354f318f023cbe3f687228ba310342e385d10d5d3cb606280cb005916a635985a91e571b843e5880f103d3ca612486ae89db1b2c2768f2780ae11c42064f2588e610aa78dc05101f23c6a791c47b01a53c8635486ad09dd3c7e36286dc9e3b153c2b94f1b832a01aa78cc105028108fe05c80c7047508e611f80bb04713c5e236849a9e2b014407982bf00d93c4e02882c300d93c4640a87949e1f048412b802c9e1b0ca43344f0b810611c421144f389e61aac2764f0988da126c05d85629df7020c77d4f0788d63c1602b840c9e07014407a806c9e0308342bf846d0ac53bfe028846b08193bf602880f500d53bee21f846908453be6137825b00593bde37087ad1deb20a440c4ef384960bb2778c4110c5d3bbe40587c9903a1f22776c2fb1dd71b843ab87fb10413ba6355828f07093b9e29e84110a4d3b962ef8ed69dc714e42914ee18212043c0f44edf90123b7641488269db7129c0164ac184c209ac5604ed9867a19f275bc35f077e0ea273ecebf1d6e16f473e4ed784960cac14d4ed5867a0bea36bc6b10dad) (ReplayFast.packedGroup 6 0x52400e8142a247192c37447338e661efa890c7e321e1447e19683d4a23b17bc88dc5a322331f2c3f05117a22212fa33ec81f0e0219f288ac0ef0145444e020844307f144463d38820a21f1294263510d8f421f242d186a10971442e25284c8869702741a551098d621fa2883c3ef0991441640c87dd0c5d440e0b091018d9e13d287fc6cf070543f640f87e30c6143ee35690f9a0da16ba87bc4a3098d43d620f8534a1e71b3c0b08382a1e3192c31750ef8b2a18f2876c3c1075943ae20f852ea1d31ce441050e7805a165c2d750e5837614c2871c54f0a4943863d184baa1bf0cb41e950dd8272132286dc597005943663ee8818a1af13e425d84b902260fac1a5c1ef08a2086c23e857486870d0c1a550c18a76430286ac2310452034a869c2e70c7d434640c835d0ece0eba7e8cfd10dad433e17383b2a19b0d741d750cb848e0bba864c07b00f2430a863c80d0fc1431611081d8892311b424880d2a187163c31850c18942149a7e2c32d07623f1285fc04d0f063eb47bf8faf001a0a0285ec07b08c21f1285dc01d04e115fe07c857ea1730f9c85bc4092016017a85ac20d01f24042859c04b10023cc40ab50b18066037c157805ea15f166431e50ad80661024855d00b00b942a62af90a7895214ba852c20f0216070a851c5990ccd428633785b50ca51cf6160873ca13f0dbc0a7509d84020dcc0a7509b8952155c297509982ce13540d050978daa182a7f2c31704860e941b98fe48bb7167401645d58baa176c35750958f0a10023a6c07906320e943a650939f2a0b727c0cf8105013f761b98fdd0e4609fa848c4a30989423e10583d29fcb3f9416e508d88f23c127f3c0fb1fcd422e029821501a542267c6907ca10f1c2c3ce8484a10b085c0b3508386521a1c1aa4dd18d123742840c01b00d941fe2ca85aea0670c5c1218079009a3ebc38c87430ea240ca83ec36d1eed406e029901aa0f71bcc1ab50798a2e06ba2bfc57f047541de193821920253c8e10c8f22a0eb19a433390738b32190a838c3e3080141be3e2870300c541b602383f89f0f08540298f86a0d716c47825069807201b2833c47b20a541961b48284a0c70c442db86710ca53c8e19a8f22a0c316642f4505f8e460a1282ec3711f1d416e2d586aea0b31d9c40c50558f8a1c6c381878520a9415e7948274a0ab017c00384009e730c442db86711e720a027fac7c51fe9414e19a8668a0a30494129802ca09f0da41e6504d84863e343a5903384fe40cc16e504b9e5209e27f2cfe50e9d41261f18408a08f1ddc3705045866a410e23c80d2a0830cd41e9503f8e861e6281ecf2b0b4d40ee015836704f140e61b88f770e463e3a81bc71d1f1d40d6074806ca0670da41d183cca06303bc22280a2a05f00e438b501786d20f52804c70500bd3fee02d8f831f1d3fc619a83d49fdf03e424a4feb807201aa7f2c7431eed3eee0b68f8e9f4f05a40314f918d9e0e027c2c2850dff3eac204407580ea1bfa7bcc04d1ef13c3e0268f908ba3015c2e84829806e01aa37bc04f0ded13b627684ee904b04c478742d780f20b5a411c4591f09207603d8fee903701ec8044815863a3fea407c04f1f75200622f8fa68ff7015c80b47f183ea3fc23f7c1f51fc9100e22b840280bf012402f405b8092016a030c04900c10176024805c80c7012403145a78d66169a13fc04d04fd023603a808c85b301e416c41ad80ee06b20d7c077035d10160278404882b01ec20a4401809e1002204c04f0811101e0278406850701341414287809a0a1a140c04d05010a16026828482af012c0ab4151809605420a9c04b02a505560258154829f012c0a7441380f6104a20bc07b082d022e03a808a811f01d404743658d6e0d9225fc6b5097d12f635a84bc89771ad425d42dd80f20b7220cc07b083112e635a84b885b701e416d45a38d66168a2d2c6b30b491fb640788008f97203c3e547e9903a206a3aac81d0ea91cce40e87328f8b20547f54787902a1fa23bcc8150f0d1dde3bc87768edf1de43b747638ef21d8a3acc7790eb11cee3bc873a8f871f143e147b58f8a1ed23d3c7c50f4d1e4e3e287928e731f1439c47e38ff61f8a3eac7fb0fa91e463fd87908f9b1fec3e647dd90521f723e9c8290fa51dc63b887f08fb71dc43ed47bb8ee21eea3d5c7710f551e763b8879c8f731ee43f747d98f721f623d4c7ed0f511b8641286e09043208c370481b90361b8240cc8190dc1207e41086e0900b207c37046a7900a1a9a401c8030d4d3dde0268f769f1f040c0258f8e9fa701547e94f4b81023d2a7a3c0811e8d3d260408f489e27011c78944238106108a052c07d0149028e03e80a29dcb0154772429580aa0a52212c083084910a604184288537015414d429980aa0a6214bc055052d0bd604082f485db020417642ef81020bba178c08105e13bce0408ef285e70204179416780a6059a038c05100e1028603e80a0813f01f404f41c580fe07120e1c07f0385072603f81c8a05b03d47d04ed780aa3b5a815c03501d201aa7c3c3351f7d06161048053030a3e1a3abc7fb0ead40a62ca8642a04f014c104818902cd3f760fe804d06e63f72206c023081940962c1849aa04708342bd82369f6f0a847db50218ac63fa625485349f6f037c7f44f3d86e21d1a3c7c7710f1d1ca601c8f3c8e232054394422581c6)) (q (ReplayFast.packedGroup 6 0x487e38e814ea20f128c883521d8c1a1b2c902521b883e18f290cc09d08a148561e08f5aa2e307ec8b84e09828e065a47dc0c7017205a411e8d7e90b7382427b921502d2141490388d71202216c47d92170f7a3b7489452178a8215c285bc015000a42da90ace090a16211a909c8fb023a218a6bfc05300a235fa908c5391f69382602b80531c1213ca856c3e32159483e363920d80ae014c25184f0a14717a485185ea9c13032c063805700a6158c36384a909e1360e0bb8d829aff05ec6bf81791afb05bc6be4d7f80a605ec028816b9b0605ac6bf417b82fa05ec0b98e08a4170a1c3918156a4131bbc24d512fa25e1ef2903c05500a61b241c2485b9202088c423483990b620e2902c05700aa480e2c985e8a4031c1c3c08401000e017279ec1731e791bde37b8280a3ff0ed417a51fd863e0a02804d0090f3147ee7968f04a3f3166432251f78ba645e28fac981073225ba801c331200547ce05f80bd0cd514a629483d0a3e3093414a51ef8a3a06ba8f6c1fb0206055a8f5c04b04061c628f4c52b1e15479e18b8286a3cb08040ab51e3883642a26b0cd610ca547861ce83971585477e23a863508494776164840f0c89476e40f87e30c5547663f187b2a3af475c8ec8979023229fa8ecc115023a27b28ebc9b5147a045c5d848399072212c08e883e90b7475c42d811910d1475e08b8115117d271602a82970052034a4e1c9c50be6270a8eac6bd0dad474e25191d18d9e1aba8e7c58f0b4547360b086cf239712a42978f2709e94726105914c8f23153c3c886a10d3a18ac89acf7b0dcd1e462a79135238512ce35084b30b4d10f640f87910879471e36784eaa38b192c2c7911b0c55470e29c854f0a4147062c787c70fba18aa8dfc6490b2218aa8dec09d061546ee287910ea0e7020c04090728fef1f2c3fb51b992c217e444c4f819f02017a740c3711d0146de04180810d52190a75fc5410d6a3afa8dac08300fe14ca8d9c339060146c68a78570a35f3b743744e4d81060204814807d003639328d4c3c722651a9e35387a709713afe1af83c7075139463f4880b1c9f1aec36b4e4d87fa113a725c54b0a7e246a71ec50321ed35863dc871891bb1b8439d81da9183020c03e848b089921f62c785a490c313ec42ec4a10975074e041807f03a5213642e8861108204744264861822e0454460485d9076217408c886a83a7129429a4185a35e46a40c28861004e03040b380c3079a21f40e945c58b8a1aba43ec8dd10fa358429f91a31285358643e835f010601fc6b0876f075606a47f489429ac320cc71e89430352358271ec08300fe12a429b854d1ec5358603f8d610dc1237606280c3018202dc04180810a161bc437791a30ac608ec83a86411c7a2374436886f10f221dc2a7864b1d7d23760d488dc9c7b020c040807f1c86392c7268e4f1c7a39442b486291299237649b8941127a192c1108e6483a7030405b88e90de2468c11d81d311b946be1e08860a35b207c38086768ed70b441d7862d0fc61daa8d5c7f9103d42e640f87cd0b4537de22e90b891bf164c357485fa1b218b20eacfb10dd1073e0e781d483a701fc42f88df0352088471e41cf839e38440e98df6a3530e4446c41d583aa38f282cc1a920b20eaa8d3c49b089946962a78522a347020c03f8fe8a34301f403f822f03d5467e474919d8712234a0c2c07d00fe46540c281eca32b01f403f81ea90c301f403f919510c246740c281eaa33b4654430919b80fa01fc0f648b5871222d28ccc07d00fe061c0c581e69fa343844024e0ba22212e26f9c6b11fa1075670581d51be5073e0e781d11bc146560e688d50182020c06183cd018a02dc03f919511ee1bc411d88ef204208841e18e610a66465e2a788eca32b0e4446a51938656092c14b51919f46463e7c1814ea31b0c9412282b3052d462e02080a2a3130584251918789de13c48c2c4771e09460e32787e9105645aa1d4c2d110321d9c1d45181849e1aba8bfc6af049e0ee28bec7af0f7e15c28bdc079061e1c628bcc245056e0a5a40bc45d07ce102440b8418a2ef11848bac3e70b7a10228b9c5bd080d45c6081877ea2df44942154ec5863a08147d7417582ea0552735cec50ace15b47354ec59d8a15ac734516d84220ec40e1516b8d821ba28b4c0f70416034a73cc0f7041a034a6e0c3230606091c1764dad9b5a37041528e78a2cf03c40384dad855a0a7c1558daca2cb17f465651638bee17cc6534827904e20228a9c05322a5458625490e49ebf140c2518f5ea2bf163c2d3515d808e0ff28add14d01a601fc1dc5159886210bc6f151578cf21c0440850aba15610028aacdeb02ea37528a9c05709e5454607c80eb1bd142f602181448117177c14d400988c218a418d80db0862022c386874b0ef2105420b8009002a42f40d582dca29f1f0c410514d81020cb4069514b8c7e3cea080c1010206375a3bfc04b0efd4526023802ca28f1b343575145817e02f43335143812a0c2a8a0c4650b6a102289fc297003e01b27cdc1f51f36055289ec3b11e9144ee3169139877a44de16483b2a26b1ed441887b30fc6192c31583598d361b9a1a8c359017a0d42899c2d10c963a62898c09d03dd44be76e86e68fa716342d245c38b861f4c3e3512d8ae244ae3e18830a2530f0c7b151278c021b5a892c4a90a61052608381c28287) (ReplayFast.packedGroup 6 0x4aa463152d18d6e434463052cf873234f2965cec31a753e6e0258f9a8d2b0c1c34a505b8ede0eba438c4f70db91a5682d887108364b0c8528695093610fc34585af0d52164c8e5505b90e2106c96190a50d2a11f429681a30592103c24d86ef20b6389c35b92c51d864b261cc8d0aa58b0e6468a505b881e1ad496492cb20b64b1473352cb8d6a2e5c7618b87147a08841e08575075a1ef63b387bca56f1b8440f876f0fc64ada438c695087e106c04188711c2e02e424d868b246216ba47dc05300a223ec41fc197107d385e17181c104da00b2494d0c723a921c634a841b0592020c207887112524af42478b8d0d6e3224497cec3103e4484684487185c60ec40e086950836020c207892f10e2126c05c80fb01f200b40218e16a42729ac2fe8a68a0b73b0c9628e6a9f171ad427c8ec31951386e27c8cb29c2f1ad41648e251c2e3b0c70d4e179c1e299a575c4f722a521c635a847d0a5a068c20d82c90106103c24792bd00a64b249628870925f1a54296841b0592020c207892f257a123c37a8aeb0b16384e36386ae95d71ad4967492f8d6a4b3243ac39515d51a5634a84510a5a21d482d892f0d8e1bd2497c92f1b822e262d68692925f0cbc7c548db90161b5a43ac1c307f9218e8688c6e8f5b1b8440f876f0fc60dfc95b8b888d2b114404181c107620b8c3d6869507e600b40298055117e0dfc1c488da8d2b0b24207892f0d2a4b2a3d6c2e3038211441f581a3010621d41f992c1005a02e495288b710c6484c3d64875a2ba11423d6c7ad0442385c2b38e1290e321c47618874925f0b242078e270d6e43f46444929917e24bc4948e158d6e3b0a41cc05300a2066441c8e148f5b047493987ad097d49ce11081d69c37329c9398a630c96088470d52cf903e1f8c3188b96a59b232476188cca59732247618c84a58b04749624a31872228c2964c4f709d94b1e111896ea58b08842ba873303ad3846125832b05e9383e08e82211c1e0f6470841c3803e007417a80cd03854b0e05e80bb05ea00ac0e152c1820e051a95fcbc71c462f2a95ec2df037e034a95dc399150d4ae6196916d0422008c0694e2797622ed4711c6b31d85385670a8e230ad6389a4d4c9b9072226a25c4cb891f862dfa761c58f21f939ae1cc8a9c9ccf0e6455248dd8d6a047446e4e25865e199a2b4c4f70ad2159c2b68e6b096e385a2b4ce251d8615a473352b590321d9c3ee92b5256f18c4351858f075e2e1a95ad0ed17114ace5bd85f316f94ac6468839111614abe5f08abf07262dfa956c4f917354aae5f18be1255343648784e25896e38942b48e12a54f2dc41c88b9aa54b081c11d5099842e4262828c26320a11d360fe874ca077041481d45c38be2170a2e0c6c10b81480607092009e7b0a9479e4ec5809a3b128c4c507231142ce10190b2a14311948504fdd863a3f7279cc2a31e713ede1888fb6905303d441448618a7621823c8c64b0f2147be0ff91eea3c30e848f0517388ca45ca8b2c5f322c945a619391688e7b03ec39e509f8402427a871c53921c50b5e18c82d690470394411481d88c2207240dc45d1035203e18d880e9003013c4004f1d8a723c727efc2b51fbd49960239264a54706548b3525584264952923c213248d400e10a9002a54317c43e9408b8666022a928c2191fe115fe106857e8a53084c294520f8b924942885c505241d40d601a90349e9718dc7a54ef386563bca050c0a10082442a94fc01f253b0bbc0688424a53716f437b5299837614ca94bc1bb0771442e01e910b08510766370873b03b14a560dd926085fb3bac17e52938056007413b47158e2a000400790aaa16f041400e90f707f90a0e85b8282a52305b42f5528f81be1bda943c3e300660a941b892870e061dec7c6840901660a12946c37111ad3e0e7c1805c9fbf00e47ef4f7385663dca945c3e308094a2623a832f0c72199237bd0b70ded4a1e0b98060a50b11ec10c8562a3cf090c8f352838086051a940c3ed22bd49fe4f4853f12e949c636784770d5e3c142ec9270a4fb19343258caaa4f71b342c985e2a4f349e42fb860315bd49e657285f9195d49de1dc83031e8149d61cc83a1135549ce5c98c85023a298a938c6cf09ca0e12937cca90c062b72936cd1107da339a935c5f10bfa32ba8b1cca922c6328a934c7f70cf114a60878528a4cf1c8c0aa526585820c0c2d69263848e09d2930c4a50a613da629f8f68a4bf1abc92ec59b00593b7e35d8edf0dcd496e1dc83d6a4b317348464f4784963d1a92bc31d06da3c3a92ac4730a56158a83dc0f720f608f2929c21507a9198e122829a8cc3198406886628b8716343e9864d0b85494635486ad0576093419282969e230c4c07386751e21493e020809ea49b01dc08181fb002d492e1ad87fca3fb16f48fe52498a76128425c514fa29e15d2923c52b038949160fa80e30efd490e1b48fc4a4833cc4204523f819602e422284950de6125a91ec20302a148ee2d786ad099148e602b80550d9617a291bc3730fdd48d62c985aea4670b4475b45c18c9a1702918c05700a61ab435484f4a45f19341e1916aa45b037c15083110f8a1dfc381800300b548ae1218f788e7f0c5c39f51898d9e4622914c1bb0769489e29d885ca44b1e047d68f2f1f5e002c0a852238d5a1aa427852218b1a168a2f5c31d1ff9179e2f586a90bcd))) (q (q (ReplayFast.packedGroup 6 0x4c8612382f5262b034421552d7a5522f0a5c4c6cd07011a8e5d6931517690c165c483050592103c99086b70d464b5c1cc883fa5523452351d32117120d2c18286a3073220fa995c16109e54ca627c8c9ca62f13e464f483f8d6e0b7c87082c9081e20fc9548cb2907f3cec2078d5b1a6a18cc6ac839507122c3c98b8c3c8c671b04327863326521f8c1de883ea65318cc3f287b515464302990c40f05922e241828c6325da2e5a98bc61124f54c4e32685f71edd4b6e107810b0389476635284baa26b0e445bc46a3860a2e241a58f3b0592103c89a91d90d46318c4a252bf8bfa19e28ecd2dd18c61eca89acd7f18c6389c5f086bb25c613dc27e839109e626dc0b08b7e9cdf43f47378804a1c311d43334f5589ee13aa737c6a121c131be96d8d2497b31adc7618e6a951b068c93947b39d862f52182cb8906963cec164840f18de032c05f80cf08d211d437883050e622a345ec86b7226a1adc39887b32552327a3d9c6b725521eca5ecd1d9262d2a3679d87310de2103c5ec8c891e761cc4378840f060e11441f58a8d152e34746a28d3f023a128432684bd0f3e3b747a9916b218238561de8aa383460ed2546caa3192a153c98284a10f621ed43d18831097a4c6408e8a9e8e63183c2c99310860b1bc411d82e305be3cec1648083081e3d542288085060a026c0168a8d26261adc990892f2552385454d8d27023a1cc2546d2bf0d6e2a346898cff19ea2a0c2a782210ae639bc3398e5a951b2a3454b88dd03460ed4993d2d907a92a3635b931d15194c9611081dc951b1adc9928a8c8e630884982873103b94c9608e8221222343a40ee4f558de2103c1f5911126261adc990892f2552385454d8d27023a3d52888d2bf19121adc1f59325152e444468e5325992a4c8e35b931c954734c45518f55a60a12847aa84bca26b4aa489a8d00a46b183c91a53218d6e4482888c11d0942444425e52bfa57e389c5e0931f8d6a4c7677b9304a26b1adc95493071a1e33dc36086330a9e44d23d9cc97260a1ecc3f1863319594c6e2c890fca3b32e448ec8791171d47665e191d917b52f665e58bdf176a2f045ec854f260a3f3c98cc6c10c9a1b9a98bcbad262b2edc3c88baea3b34c148ec8632a61f4c3c68953139c4e1ad44a253118d8a178a987c64d1a192a8e551811d1a254c36325864f19594c2e18e8f3ca613192c3278d40a60f192c3278d0e97132e2463753058942470a981c02d260312ac3574b8988ea12241818b88a5ff13d4275815b0a294bf625090c11eaa12e297dc2c918c62e5c7618b9297132e2497cc30708a14bde1cc8c8ca5eb04141c252f395724bc61cf8bcea5b312ac0b19100a2bb0e646994b8997124572823d0471a8d31be1a5842a98cf31bc63350cd873232a2823c54f1a6539f62a78e7c98df123c2284c67a3920ed2632c54f044246c21d7cbc114822f2c1d78b7e98c3039c7fa4aed872a0e6458648e797ae0e7c55d47bd873e28722c3cec30d9e2ef45e38b7b075f153c11083c31cc10d2e04183af013a458447381b90696020c2c3434b8106106c04e916111ce06e41a587bc95a73b0c8828c690c9231922c3c24725ca010c02391310b0e4862473c1ed0a6212b4123804325c91ef612382f525ca02f43de4875804a032417a47bd808e126c90c476d87320e24473449da08e0f821a5c2c90106103c8b0849d03720d2c12392e504da097c3b68e270d6e3b0c43a476d976a1a561ca8aec893b458404e81ed03d614c408486f325d2007c96c812b05ea122e066823c8697020c8b082c9081e068c0dc824725ca010c136825f008e486424586ef0d2a127435a8ec30f7a43343b687c3259e3e2c1a547bd873231aa24ed21908fa44c410d849d25a243343de8e1b069512766338c6118de2b4c70d86bb224e12742ba43af875e4492319c5910c9e18ca76fc64b0bfa3b7a977c3c118d54bb69548b98928b3b0c4a29104a5d709b4974c24725c94b9e93e8cb0a5cb0bd4064802ca5c72f7c5e987e90bfa236a970c64b1edd4b7635b92dca5bf3b0c9548d549aff0e646594ac1871230ca317c62f128b192c5ea483f905e1ba20a3c147005a01446bf883e919f2f5c431c39116f50ebe164840f03460ebc37986f1119e251435b88632552068c56052d78732345a560c2c907321adc8688c7090c70e6435b82c910c525a635b839910c52516631840f059225145cb92a917c60e7c56048cf919e0b8c0e0841b0de61bc4041840f12d24b5a96ecec325520e646aa52db8bfa39424b4c6b705924b6c954839912d14b6e1cc8964919f1bc437982e30382106c1648083081e233c96bd2bd005a123404a92d6919f233446888cf0d624aa295ac0b9012a4b6401647ed8fda1f82631c6b10d6a2ee25c2c64d22d5251671386958d6a4ad21d7c1a30836020c20783070d2a251485292c31c224ae41d78b8518c54b4e1cc8d0298c70e641c4837f18552e163778c628d471adc95443af881e0b245c28baf17961ad437090fd0ede1a8c1d74e178dde4b424a2c2c90106103c4a28e171296231435b92d30dde4b561cc8952a5a74aa44a7494585c6070420d82c90106103c96986b7128a4af401692d922424b5296cc48f25af011c22852d584be0e5457e51219d86207c8908d3aa5a70b2420792bea5a30e646a349459296231470a894498c71adc16492d121a2) (ReplayFast.packedGroup 6 0xc2c042809b218a00b439a8251101a449c55f4f138b1e476a637c3432286034a633c6c50bd92f8e110821d1401087e5fb8391195106f60de8c6f266e0b8c10f809d170e251499a4b8781062b4e76d84c712fb049c0164969813a0b8c041933718de3b6c16f8f3b12fa251490c8469091e034c0d98c6703d5251604184c3005a06dc0f6421f837a087c1f78307188d16162fe8b98875f185436e421f875e0b8c04181bd266e31bc76d8f3b059225f427b85070a0a140c2c283b5077a103c10f8e23128a25a435b92df26624484954854f141e3d6c8958f6c843f103c56986b7043e2f8c5c34c6f87e2026c623c42b08d211425f1c6b717c60ed41de8c46970f35145c38d38988f153c7d9421f954a34cc6a38a190a9e087c8d84ad38d324aac35d92e292fb020c26284f307e242dc0164585837a0b7c17183af0c5e161243ac0830059161699b80830b0a00b23d9c4ff13a918be1f8809b0856122422845859e764b6421583b5019e0f52287c22112f914361d089fa875f0b8c0de9337010621d476d81bd10ea0b8c99b83af153614341f784c9020e071409f80bb019e143c24d92f88a1b06f499b82e310ea2a6c2c283af0592103c3d9862f0a1a4b744a2462f875e18bc37a4a9b810640742634585840e2b4c0e28585020e131a3d9c62f075e06f479d82c9081e1bd43d98a9b0a1e43525f1cc6f1a612e1e3d68e509537131421f85888f671ecc34c92ab17a61eb472884f70722471c5bf43af837a21d41d882e3266e0b243798a9b075e2b4e103823b0b0f02fc21543af8de61bbc43a933701060ebc80e840f1c4621d40d193371e76020c26384f7005a042c2c392cf1cd60e6469490e30a9e08848be45878d3228f42c384f495370b8c04183ef203a13221d7c6f30dde21d40d193370106103c01681070216131c27b8a9b075d2b061cc8d5295374b445338221073234cc871854f22f90ebe87f83ae92d32a2c54d8791152521d600e883f907e07123d6c5fd196518be0de842b019e07140838505098d06f604184a50a622f8c0de81b925d2070e1f890dc837b12942988be3010606f41f784c9020e4baa0dec62f094a14c45f181c3037a068c164840f25ba25a20e1c62f094a14c45f181c3037a21d41f784a50a62070c04192c31c22068c164840f0f5a460417a92e50646041c26392930a221b6c03582c68f5b1b145698c468c5f06f4041841b094a14c45f192c3257218bc0e190a51c22068c1648083081e091c972810709920fbc34c87ac928b251471186b117ad18be252853103861bc443a84430c5d21d626284c90a22041c09f46998d621acc5eb462f894a14c420d92c303460b24207849b08a20fbc5cb89450c5e388c34c87e720b62e1a0dec4a50a622f8c852808308364b0c95c88751c22068c164840f21a200ac0de810705ea4014264832f087e0fbc34986f30dde4a94789837f032e3e2c35b90d51d860e6456050d587324ce2868c4a50a622f8c04181c325d13e2e2078b971c462f5c35892b695a71adc8688ad2988f1adc8688c4697c7020c1d88be322160154029837f0edb1db49584be383820b8c252802d07e224be02184c88f672f8c5ef86b10f6520fe067842a906308441e9434b8da21bd2182c34b060a4c823f2c64f1a4518ce1ca8af6860b0c141a586331f160e6486b86330d6e0b2420787e5125e435441f8d168fcb435c31982e3266e0b242078831268643549a292cb0fca43c41cb8a1aa5971adc9548d349063435c31986b71e760b24207935109421f94878934f0de24b2c761854f260a1ec43da87af0f4620c43df9349225213dc27d8c312656283a9a8c6b726614d3e35b8ec31aa94d363528526a1af435c1cc8632a68b020c11791310256047c01653438dea4356171809d266e1bc486a9334a1af18cc35b82e305be103c64a90d71a2a1bc467f854f0fd220644158f532386438c34e81a323fe0ef43755339872e286286bc4a10d6e0274207880510321e8c7a993429f170d2c182863305c60b2499c90d7268a0e6437786b7081e3e2c7618d0a9f17103c3f290c30dde103c7c586f31a793e2e250854f260a1ec43d787a30f7e3e2c9a4534585c64ce416483990dde1adc2078ec31a51435e1a583050dde18cc9a292c51e761bcc86b534b8346430286bc6ef013a103c9a590d725a14d2e25086ef081e351c2a791c30f621ed43d787a310621efc8948c3b268e4d262b884bb0436044c898534789ee13ec9958a18a68b1bbc8ae86328c5f18c42c7862e8fcb128404e840f0fc21f943d187b5268743040d181ed022612f41f59334a6831b0c1e186e8a67f2ee499ec39116e94cee1c88b76a5db089c06952d78de62eba713c28f0bcd2f6e11681448c670b8c16f8f3b0592103c713933921c22e5c31986f118c64bb2319c6a30d6a4b5c31987310de918ce35a92a90c662f6a99cc09d0de64cd486a9337819610aa99ad219266711a421550d581060fcc215802d017e033c0db81ed03d6047c11e4e27813a0b242078e270d6a4ccc86a8ec3128a1bbc5eb90d7259b1bcc5e350d789424c143d887af0f461efc86b50d5881e0b2435a933309424b3416f809d0106201440c87a31ea6430498281a3179607b40f5811321aa12f423483eb243126de1d089b6a6672f047618bbca6633b0c9548d26a65f1b1c275532d88ea10aa182c34b060a)) (q (ReplayFast.packedGroup 6 0xe4458847ed8b22193c31541178772068c29686f3163649cc1c881171622440c4cb42cd859a006435a840f10421e4c3778bd717562c941f6808908750b3621b80190fda0b34182c6b522550b363f6840f20b60c1403c86b5162a0b3478986510d6a1b8439d88bb0cda1bcc1dc8ba1034613e411091b1229e154486280db1fe91fb635a8ba3163a0224370873b0de60ee45e386df83464312182c6b5060a1b7a25fceeb05fd10de00c84bf086d1b7e76192cc897f00ac94e430587321ad41828b2117a62e9c1f6808910421e4c21d4437a53e10941238f2c860b0e6427c86b521a1006600c86ef060a0ee40dd86f3086e12fc2a28aa4897f4b4c5d744378a8215243778436860b0c1420d80191cde1bbc04182df05c6458495a84bf0dbe1514543886901a64af41da83cb0722292236fc4bf0dbe1fb2492c05309e91fb637791d68dbf12fc1828083003239bc17192b50dbe1bcc17182df0592106c7378083081e24945d78cff0d76034c01692bd076a14c41e5849f181a09b41ad8cfb0b1e1fb486144bf803215042a484bf22c21bbc3798a98897f00642a4854122c21bcc25f4a6d94de3db4536854314f93db62a2854b197129be2a385410a9229ba182c30500321bbc7b690d722fb2a1c2a58cc2a1af435c1cc8a36a1af152c1cc8b9c9edb1bbc2a3854921ae28d200cc6ef0031184e11f8f6d177108fe1cc933c80330064182823f0c262a9695d8a368c2708fc309917d0d6e0e643708aa523af1bcc681517d98c61b8455292d69cd70e2461544378de612fc54c423f8de608fc21b826125e60e6473547bd87aa0eca11fc019060a159421b917d04c21ef411f8a428f7b09841cc87bca2fb184c35a86e1154b1cec3bb822107720ecc0d183bd218a0f8404283390615120639c9273022e440c4d64437803210dc2408d4707322f2a240c6b5090234f48958cd8897f0e6451d448187321ad45e3912b174110de35a801920b60c1420784812286354c5f08ceb154a04741f6882110321e4c3d38edd086e12fc9a38567225230ea8a1c399172d120635a861300320c142409143153a44ac53c51438d6a08848a186e1023a1ddc39d927303ba068c04283b706160ef489051438d6a2f5c5d5912b903e0fb4893c7cd22bd448619c83e08903184c00c8305077214b41cc84809167168c7778e4e915f1e9c25f4481a0b6448424090d51461120689084f90d6a0bdc336840f0442449c1c88b7b16e622cc4578e231e261b848d8914f0636116c1cf87770aa21b94240875b07c1449e82d90d58d9a13ac86a84f4a243449c8e89120a24f09242cf512189f21ad41c892b31ca144161c88b72a1bb44048e390d582c21452309c6130032435286bc39914f143561718e6f1fa940760d191249fab09b479684249cdf12b40e0853097b311a421246138592006482d840f203a184c254901d0d6e0b7c164801920b60c142078bd91c4639bc27b84eb09e6471c3639253076a068c3798fd507da1b84410873b0f2610dc86a8aa509f22a5a86ac11d03ae15b49684fd599d613e466a4e6f9c461adc86b86c709d6142c7ea90d518f52f66254901d0592006482d8305081e2f6427b84eb0d8e1b2c3798e6f1aa613e469c4e6f8d6e4c6c1cc8d4e97b31adc5ec86c709d6142c8eb8e6f19492f6656086b721fa208435087a7097604745ec46138c26388c682c3990dde3452309c6b71a0e4c6c68290fd220a162c32392c90c264c4286bce230d6e399c08e839919d643561f69116a03b1bbc80e50d1a1a217bc72850d1a20a43f476186470b1616445e890b78d96178a82dc4710849407620792fa957f088467d4abd957a2afc327916a860b06ec29883b9095a0b8c21286f3017e033c796809703da07ac095823c80330c1494b80189f170e6460a4f6d87123052735c395160131be1c48c2095872b0c632c38d17012bb60e283b895d7068c29248fb87323482466c3cb0765006600c8305117f0ecc10883b880330c1400c83b890731aec3608d4e80330c1400c8f3b038a10ac1d980d1264d08fe1ca8a2683b3290c6328bc4828f08440e24019860a020c20d86ef077207040df81470de6076400c823f258223ec96a8ab90106106c1dc81c1037e076400c92c10de608fc06486ef15d620e41d9851507aa48748e641d984b223320a3c305077206fc0e081a30dde106c04186f3028e1adc45f81d9124a33fc67d8d03119a094457486010e69076635b92c518de21a45768221010a0762637c6b701060d0c637830b08820ecc19a86930bde1cd496448bf860a0ee40df852d117e014c02b80c9076644041ea4aed80320094185834904ed2ae62208691061522fe041830508360ee40df86f3028e07040d186ef068631bc466830b04a2021422083b3066a1a4c2f78aed11ba1adc73587358b1e15a679585a4828f1bbc6318305077206fc0d1841b0106051c5d78a37117e0d0c370830b0e760214862414781060c1420d83b90e6a1bbc63181bf0382051c5e388c5179e163c466881f04a21f3455c86010b49051e18283b90382020c2b480250032014c11f81468ad30c14041841b0dde0ee40e081bf0766318c0d1834318de0c2c05e8335250602142218441254a1a4c2b485ef21d243147288a42919b0d0c016809b06151cd63778bcb17c22ed45e98a410d7613e43778be1119a068c0e081bf0686) (q (ReplayFast.packedGroup 6 0xe2460e4a898a922a22882d1051755443629d8547198d435e29d8547173d1ff637787fc96fb0fb463d47fd8de61ff400c840f221a448486b8b7d25a144868ae8bc0a21b14ec2a08d1ca1af4c7c5e550d187da23227b6c39917a51ff637787fc951314ec2a08a888ffb1bcc3fe4e0b874226c23fec0190ffa3cec215847508521224166840f1eda434429d8e0aa1a3103c7b686b521a2435c9918a30a1af22ec69750d1881e0e647b650c785920ee27b6c6b519fe389c98f8eeb91762f22733c3db0ae1389e45d8bbe946320645188d429843193c36086e6974b12844644b8987da44325bbc28f17111ff600c8f3b081e2ddc3fe8c2096fb14ec98f47fd8a761ad41cc8b7d17490d8e40287cb06c612cc3fe4c219e76103c6108e0b8a8223ea610c6b507322e9478987351a0a191c32785ef1a5e0e242f3828f18412dde67f8b770d6a4c7c5e38b7d8b1e43f440c82c91ea62df25bbccff0d6a2ef45dd8bc509f2394478985ef0be618041c88647177e2adc7138b769a0b0e5457d4cff8a7615045dd4cc5873e2ada615c53b0a8e15046624be183460eda5edc4f918452e9635a8d3d263a34a25cec3b9119a07125bed34b07712de65d187ed059a2e92457c2c921851f3e45787ce96e70f2c8a64abba18e18aa46fc541149923461cb89f091630e5c4f640198dde006497b8b8c8903191c41087c30dc21ddc2ba8e51236211f42f786e522421a4a00cc6ef003101d6111914e8033120400c811b00ea0e64535448180ea0064519811b83763d0203ac6f300e9045e366838480eb045c00c88b100ea152435a811b0dde103c6a3881f0fc60e243f68c2b1576350a08dc11d07121bbc08d84f711be2ffa08dc2210a921ad437088210e761e9c0eb84810975045e08b88b100ea39bc08d85490d6a020c207881f0fc61fb437788d117ba12a42c9860d0d9616bc79483f3005922c61cc88b1172d2c4625491c69163152403a86b5081e207c3f187ed11612aee2c986cd162122c63688e6f01060e441cf8abb11622abc5be84a90d963ca4133802c95772aec46fc4a9238e1b3c46f8f2696233d0429686ae9577145425491cd14831b3c46f48c98d6a382a462c085060101d6462807522c22322518c7dd0fd923263778a6a918b0e6403a88c522c22902462c075022e106c00c840f118a218c379858f1192150489a48c98d6a43f416492971461231646486f31cde2aec2a08a3b118a2c440dd9297076a0cb41e582ef22b6007c0498145045a07aa55dc58f0d6a43f41648aba962328ec46281bb252e07a41da81ed01d6472255dd297146528d60768692919339bc51e88c903764a5c1da832d07960bbc8ad801f06b7024c0f58bdb03d901d608b801900ea0d6c1cc86f3023a1bbc2a486b5146a351a4dad1d906c92376367816109dd0d6e00c811700ea26d446e86b50a9220143b0811d0dde0d941ad8bfe91bb152435a841b0106103c55d8ec305921ad42a488050f961bbc1dc88cd0766068c1e488dd22be02141f58451091e24540694abb823a152435a86f30dde34f451ac6e10e76407493949b58032045c1cc807580ea2e5a08dc6ef17c101d603a811a919f0ef41d9489d8c9e2f7208dc6f30dde046a434c34d068a034a08dc5490d6a103c4678ec31e261b8441082c90eee1cec3e183b9034621a45c08b25179e0f0c08d486990d222741e18b78913b13e411086e5242d21a64348549023644d244dcf4707011b7e110821d136501d637786f30a921ad420d840f0dbe3b0c78986e105921ddc39d83b90766068c1de8075179e046c592407585920ecc1e483bd119a0c6c3798549085a01d45c8811b8442431417c83e080eb0ef42a4889d11362c6c8ad86511f66431493980d50aa2046c03a46df8a921ad45eb881f0fc60e841cf87ed136a2aec5e8843982c210de14786cf0709045e21b9297022e10e436f8117086e10e42a58b9d0732399a21cd2970a8e152451a92970a92151c1cc8b10822f10dc94b811708721b7e51b83990dde2a1a21cc117087234145da4439822e10dc82d8019081e10e4212846908ea0b343778b730d6e2e9c370881f0e761f8c3f68cbd01121bcc1dc86df19f92e9e45d8b5096e72ecc63188ba8873045c00c8438954b00fc0524439962a2dcc35b840f174e20843c986e10eb233fc78987350c8e17bc733808908720c0423e8aa49ccf1bbc6614cff8dde342a5d3c6ef16ad2dce3778bb8962b0e645c64aa586721a4a08bc437252e045c5528b150dde399a58ac437252e045c55286b520b6103c58a842508d211d416686ef07322c7645d8aa0962b10dc94b8117154a0e6458883050dde2a72588c6ef14f12a9635a905b081e29045528a3f884a11a423a82cd117628fa552ca41146a0c1451e4117822e2e5c1cc8a8d8dde32ca537c7ed16d5265e67388bb903e12de3f187ec859b18342f3869324f63dca08bc117086e00641664481893e068c29842cd87320b3435a86e10e76047437986ef0772068c46e808924e63362166c6b50dc21cec08e86f30dde0ee45468b62822f1ad421b8019059a045c37086ef0e761bcc5d58b2507722f3c04486de822f1ad482d81170dc2208439d87590f261ad420783b9034614b43798481011210ec21c81db07d611f425b8e510bde16bc8ef91b30d2512065d0839109022dca08bc6b520b61b8439d811690d3) (ReplayFast.packedGroup 6 0x29be366859b0d5d20fe1f7883f099211440f183b8947b34a429c8d3c91cf00640ed80a111ce265c2078e230592051c20789971c460b24575840f132e388c16486b7100a1f2c95a8b1f0991239e05081db132e006447381bd028e2e74166c3ef0599265e4948d210a7e2a62494c5390a8a2a42473c0190d6e076c0508f3b081e075c6948d3d153a14e42a782210fd220648d8882b1ea613dc89491c318661e4e24f91c6896f2e8429e8bba83b702842148019073202843798f3b081e076c015842b019e122423a84b705c62bb443d9219237a0fac1a4868d048a179c66288e71756457c5e487cb1c2912de05081db085611d424480cf01a2007c00c83990de64cdc79d8083081e12dc4948997147a0fac5d58793172928f6207842b08ea033c06886b11e76114451e849f0d561ab47378eeb1c4e3bdc8e14a3d881e13240f183b905923b0a4cbc9290d62103c35d8997177a2f1c2a788191f6a3d4c1de8aa321c524a621584750912033c068801f266e3cec041840f132e29bc49483eb175628f43c9c7930b1e0b247a390c3223a179a5d5c58f0fda17cc88d4929885611d406780d11e7611445d586ab0d5a24a451e8e6f8bda1d847a387bc9253103c49491b309ee0ef426581e307691d8635686ab0ec12eae21580cf01a2103c26284c909ee078c49483b522fe0f543668a3d979214e45df4997885612241f7883f08a20ee4431c1e3220d12de05081db0856033c015801907321bcc3588f3b081e075c4a989970b1e12da0edc01901424cdc0ed862f10c6027443d873908a225a64b48ab890c7006404180a1266e076c3178edb07321bcc4a981bd10c6168416684c9163e28f2431c083266e18bc76d8bab059a132458f88629757020c99b862f1db60fbc5cec4c9163e2bae575842a963f2e7408383b883b70064050933701062c7c0ed4b7b8d622ef45e38b7b0a9e1aec5c3c3c31f692de699b8083163f4ccc54d81b7163e3b6c04c83f108a12c7e04181c300592c760f184c895370ee41da832d05dd29be5de8539178d076e1cc81db147b0e445b841db881e00641cc80a10de6254c79d81d7132e388c16486b11e264cdc0ed84a71739076e0ed84f7098a0fc454d83b883b71ac44a98a3303b62e424cbc6b112a620647a98bbd147a2f1c2a791c310c6088424f86cf1eaa46c24a9c953147614fc5dd49538a72151451c443b8d4a470a0a3c4a70876051c1dc4945825e48ea43dc3ef266920fe98a90ca8f27166c39b83b30d560f543b0c2910bd91ce64a28b868e6f00ac92f83b30d9a0f5225bcaed059243f2240c3bd076d10ee253883f07750b36221842b0616033c1a4929315d9076e110848083af0fbc99984510856034405f80cf2196027c00e8aec822b1d843e583652562169a050c019094a14c40d18e6f252a04543c984b70de6075c1668a4303b610ec5218bcf04422eac5928425011202fc05092a51abd0b3621d86b720b6103c212846908ea0b344cb882110321ce43ee929d14de4a7c04490c4896f1e4c08a8019094a14c40d19295081e0fbc2648a3f022621ec5218bdd0de64aac5e79273096e1cda43dc0190f26045443d86b707de28fc94a840f163a0fbc25284c90de61adc08985310346103c4a990e924e5254e35b8a3f146121ee25283ef099239bc94a808312a6151443d8395072e47d458f8a2692a70fbc25284c90de639bc0418953072a0e5c5808b1f14111e4e00c879307324aca58fc6190266439a3c9c1150f260e6400c83ef094a132408992950a621ac40d186f310421ce45c89273146528fe2c9860d0b5d1e4e08a87930732006494a905b0d62103c51f4793873200642528e6f0a621bcc35881150346076e82d85a1081e208440c87390f261f7421d81db084a4314234847516f20b3404487ed163d10ee12c8fd4822b006494a843b022a29aa0ebc6f32551045621d81150de61514650411580324a5421d8a6b0032129494a85310de610ec0eb8ca1094a14c40d1811483af068c37992ab14862f5c34c8bcf100a208411087cb0e72075c08984c9256b0fac8af443b88760e6495a52b78d961aba95ac01925674a545198545256510ee1cc8019252a28cc00c843b25671bcc5c8443b8d62208439c84a50a62068c207822124e6044c26384f71726120478941db96362e84044843b03b64ac61f5811309914aae5e7854514854aa69548a790a862a62954c54b0a8a336208ac6b710421ce440287cb24e6044c08a84c709920fac8af850714214a7e3f68aa0a53b1fb46a151db88ea1a4a668ccd10a8615145384cd199a2152c54951d98d9a497a497c4a5008e24ba70ac54f0f6220b487187fd9c2a3d6a00cc6ef0ffa006468a87fd0032475e1cc8bb4a39b33cc29e8cbca367193c3f68f7b22d500663778018a2bb1b243574a7d969614e45a64a7b94f614e429f8a7c94f733bc2a28a7aa1ab3cec99682cc884f153c89540198de61ff421380190d6e3cec207839919f2340c2a785392256208440c8d110f6a3b748e19129093e435460a4bb387123032575c0d1019e1ef2213c6f3084d24a63f685f31251109e00c87fd175a2ebc79d840f0a9e2bac213842b09122eca213cf3b081e109c2348bb388ea0b348958bb295d71ff45d78019175a153c5dc86bb0a72318c2078bb11f6a3b0c41083bd05921ed457583baa2571fb47bd8c20a243))))) (q (q (q (ReplayFast.packedGroup 6 0x7b4075823c90c70e545664631988e113a21ecc1711ce301440c8f531dcd028605084a5037614d494a847303b20d2e26284d311f62a6a0ecc3ef0849028605081d910c618c4518834b1afe10f45218c7f19321adc576c4110901290e6628cd6887b0e6421e434b83b218c4518834b194128c61fa84a30a9a1b1c42d8505098e049c47d802d1e5a03042b148fb8b2e1aba318c0a103b2218c4db8a4311f628c43188cd7175634d2318ccc50c612ae62088790946323ec05086b707322e7451848fb948607640508863191e23ec1a58ab8948726dc05092d1073218c4699486387de3d1458e8f0883b32e841f788630732076421e8a4315da32624ffcf5913fd2cde23f8c9694871adc5214a8d966e1e42521c54f0a72207c40c84810fc63b747a9841117c20fbc63e443d8d6e1bbc0a388191dba32642a78481184210446738a43225230220ecc39917420fbc43181d9151a32541f586b70a9e20647a98c7b19ca10f42b98085043607ac0d185230d3a34161ed8fb499cb11fc6584c7b87de31ea66bcc7519ae1adc2a188191dba207c38086bb0736338c325847f0cf61ba41ee914e99c73d644fe4cc58a9e14e435d86b7090220847da84110f8633147334cd789fe3d644e84ccb8b22193c89d916a998b13fc7ac89cc97432e841cc8cc497572eac32589b71995331e663881e99971adc0a38b5d199e207c23f8cc78e021a62662c6b7014228c44db86f4975726dc6994a31947e1bbc58e8d2f028e34cc2c8864f2306207c1de87e314612e861cc8863014218c65ce854f0a721adc40f881910421f8c76e8f530f8618c45d08481184210445d58be18c961b9c376869b17bb1a741de862d1dc62f261648be0975733b491a8ce4974314e435b88210f86206476e854f17424c645d5847f0ae615bc27b8181098a132c355812f1432284c5e3c60f0db92eae675923519c52e864db8d5a8c633d14227847d0ade13dc31884ca973b153c29c86b7147e1bbc58e88191dba2e742408c210822339a5cecf592671277e7ac89de966f104459b4b878d9a0a3c2c986110bc92c767a2844f0d1616bc3568b1d1e81218e4318c8e92fb0e2460b48cf8d5a165c4be84c890c7218c1f78c9d069623ec35b88cf170e207c40c87e31dba3d4c5bc8aed19b12e1e1f7814715db0fd425181150a0a43dc0938e130b2e164c8fd48cf87de233a431cc9d069623ec050886315731adc55c8aed103e20643f18edd1ea62de44db8cd896f3192c2088ef110f618ac16483bd0d420edc0d18ee6963f4d046024aed936e051a431c44f10c63d02575c46f09352ae64db8d48919f335c208853d119d0d2e47d834a936f128c28284c491f71bbc4db88fa946344dc31649b7814226dc70b86ef146210441cc8cd894631bbc5188aa3873239aa518c6ef0d6e0e640a38a311487164c8e949b78dde0fbc227807d25aa0fbc7a2844f0d1602642d786ad0d5225a67a081b71ecd0286050847324aa158c41fc219076902861b080a08c63078c7a044818a7220647a9881f0fc6153c87191c303461a8434e86311f6a0b2424040a1814220fa473cc170a7a3012467c6b7103e1f8c3f68d410b26474c1c48c28907f4a5479d883e91370e241cb89c090f7192c315869b0dd120fe08a86f48e7317bc39c47e78a161e4e30a8f1e8ec317bc36e473989ee3c7a39bc61b0db91cce1cb8a168d330cf433d462f99ea0b8c68645258a8214e467a452183463d02213c5450a8629d2171c54f263104562518114859b32c42fe8ca483bb17bc2d741db825e26da0ecc5430a72332a050c6ef014235fc5cb40a18dde02820ebc5430a72331a0dec06d033d0456282932e81431bcc05081150851051e0a3853d0a7233620a3cd210a86333a08ac1db014204545e28bcf0a72006499b8f3b081e153c0eb862f037a2ae40a3809d237a4864343868d0e72091489585e717b9051e55c8bc50a9e14e45218147059a088426284c908a213dc08980850ae21ccc0ee41d783b604545e780a1178a153c29c8019081e44ac5ee81d703b2127c8e1842b0f6a122441090d50d3107665e78bc50a9e14e43f086990fd220ac8948b8114de2de20ebc019178a153c29c8f3b081e075c34c81d90fd2206427b882b1ea644a429087931701045600c81db01424cdc79d8083081e045431784271db610ac17180d1019e11d41d983d50ec20ef48d98cae884f239c08a809d0032028431781db266e020c20787e7107e48641f5873908560b8c06880cf237a0ee41d9873707aa0d240d184271a0a457c3e38f530fba14942a7929c907f006443d8968884f02743179337081e4ccc90c873905c629bc21347e7803221ec04e862f266e103c6948d3d147a153c0de8ab924321ce47948f4307661ae40d183bd0dd63f3c871411591ce00640ed80a10946045221dc89b0765109e4678aa2822b1adc20784270fc21f9c2c7883f100a20647a98c6f1cd610ec08a4a9d8a9e44a241fcc6f0a7239aa3f3cd291a7a28f4619854f0d862e1a3f0d333107d109e35b840f16f24ccc41f8a6f084e163c3f088051032388c7a982c907660ee41de81a3022a4d3454e47e1881e1f9c1f58aa3077a0ecc16490c30fc21f2c8af4aa3953a14e48d98d428fcf103c2648451010a078c1dc83b505920ef486187e70eb22a7429c82ff16c52a768d98d2e884f34a469e84271a9d) (ReplayFast.packedGroup 6 0x1b644518c651de21b6c30d80a1076a0ee454d832d00560f54929835b03b2082c0de48a382323bc430b82e30c1e186c2f780a10346228a36ccc651de21b64171860f0c36185c2f781190142228c0d1894a91471adc451854110421ed458f8b2d8a82385c59d4b1f8d6e0cea555c33d24fa19e219dc54110321f7441087b50fd21fd46158e171a5a2bd4325833a91471adc45187e90fea2b9c5aa8aab260e0cfc33c4ae790321f743f487f518564c1c687894f867a19e2451c539072a2b9a171c11b1de2185c171860f02321adc05081470fd220ac31785211145231600f802b03b10b8e08d811901423bc430b861b0c1e1a542a086d90d6e319446281a312960ed41de87e910560b8c36192e70dd10b8e60e8c3905c630d24a5c3b915363d1c015838502c20762462c6b71147150441087b50a821b8e70b8c948c4f32e46808b7919dd0cee19d8678887b1bbc77841199e8206ec0d186b71de2028408c81470fd2208440c882b0f6a1f7464e88a3087a323c35b84a11dce30ac6698a410c1e43ea21ec97d0d6e20843da87e9105612848608ee70a4610f458f86e30c4d228e6778cb908222de43f68d0119fa41b451f411983761adc7788c650dde3f547a2894b0fd220ac4a7864b0232228c9a08c169147192c35b88210f6a1b843ac87e910561fd40d190c1081e4d044628b2c823306ec63286ef1296253c35b88210f6a20143d186e10eb21fa43fa81a300fe192c7e784a12182103c08c8afd0d92228c69085af07d621c45d24afd8c96231619e88c4823317bc30d86db0cf219dc23e8447089a0fac0f181e1206a12f40d08119131e0cec4d0494f8d6e06ec41087b50fd220ac0d18d1f094243044a78c290d864d04313c6272495253e363807f129e34840dd88190fba30ac6a08b9d0c1e0a4412385e507660cd4662494b8dde06ec63281a300fe1adc68e8b61129635142508d21067a1fa437088210fea1d643da8527081e1b1c46286470c9a34fc1ca83890c1e179457e828f184d231633d847d118a11327eacf450a763f3e0dd8c8e9eab1fd43f987df1dba1b9c376869b22753d160508c8290f71fd43f987df1dba43c489c887a9e871fa441586e69de3046c00c4eeb88e610925dfcc2b073e0e845df8ab7087226c2733c3b91e8e3daa65bccc91857460c32785912275051e6158cb6803302840a380191cce2e4463190d710421ed45c78ecd8a42385a733c0a11719051e00c8399028d384e2508ee2828f028473381470d6e32847668eeb1c2503ae0f481ed01d6028a775c8210f6a3b0a766c6b710421ed41dc8ec38346385c64c4e678d6e33e46818d1515da330a65bce670a8614e465b4e67997214f46774e2398e6150c6414e1789424692690c5971739184630892051ccd25a64b489dc955f0e441cf8aae8d7f1afc35e8c10998b1b2c2f485e51e76102c83a4c6581320fcc318496989f63282492cfe1076518be3178d128d2f06dc0d981bb00fe165c7968cc51739006600c8f408973150429d8d2083b3051447340198dea385c1f981bb036606dc711801924aa158c068846d08f63cb4226869304aa3f5a00cc6f51c2e0fcc03f8e23069606cc0dd83eb014200640ec8969124a1b3c1d983d51fe20ef40648327173a1a4c12a84451d9a12e434b8ec3255e4cfc67f84a123062efa0ecc6f50142006470b83f300fe388c1a581b303760fac24f86ab0d5a0ecc1de81d922a62e7412a824518ca1134244848f0d0a034c2f283c909723b367618e6f97224ab45c644b9889a11f425c4c6583c6078481a81a10f3d2af627f84fb19191e7e93a8b9b072e27720ecc6f51c2e0fcc03f8e2306960ecc1de86ad0d56127c0dd83eb014213dc28a84cd099e39bc22686910d0a42dc3cf825503b11e7e226847d04e209141c284b998ca044c0f7821b1d864cfc67f84b90f3e1e8476e87bf157a15d49784c659d864cfc67f84bd0f3e3b7455e839f18c93b0e1cc88638712218a737c07f03c607840cb8051206a399e12a8b9c9c4f0e544ca4e238dea16b470b49a9946226a2492c1b700fe23ec8fd89251739385e7a080a1037606cc70b856324aa11b42234e17836e01fc00c844f088e026434585af0d5a1aa49188f669c2b0e545724e13848e2a6a413c8271c9d35fe03e8083016e03148d34ce78a764bf2623c53919f126ce6238b9c87eb01fc0148a9a8697432c06482e9173907665ce805100aa0b1a050c8cf069607641fa80a10946442c36388fb11722e720ecc8cf069626cc2529295037614d423981d899cb11fc5c549b381420d2c1f78ce71eb226cc672910492d34874365896899cf0d2c1fa84a31eb21b3c8e98ba111f62a6c5ce81b301963312672cb9b172e2e3c3588aec97031644324862c8fc326e41c78b8086971f84252929503760d2a58ec5e90bc60a3433348cf82760d9a3f0c9b70dea028425184c902763d645d087e11366233c2d785ef0c32128c264813b23a6131427b8b1d1585233e25184c90272049c2cb88cf1e5a335e0638cc58ac648c258ec6b1173e39424d9c9b3179d1f863f08b1c98f72ea45e18aed17bd311e06482ee93670e844d948e791ce0ed410581e898132e643018ab097c3153c32784111d992eae3588e50973f150c29c8b9e876f01fc04083b6974302dc060823d23292e760168a43836e2a6a518c39907120e5c4e348e783d2)) (q (ReplayFast.packedGroup 6 0x4e492f8f550ec22aaa458c8b117610ebe58d89f882330b8c00c811b1ec23d9446283af190a1ad44688a0d0a9e0462468c64b095f153c35a87e9168a20ac1ac43af918a2d644fc8cf104461ad459542e38dde046c35982e30c6614e41d784af1eb223445ef8d1310320e247a98c39127f240470b48d18a1614e436388d09203068c34a48d18d662c7a257c6ef05c632c408d86ef05c618cc1d788d1095e14e435988210f6a2cda468c5390d661bbc40f87cd11a24ad44db48d1976e0e5c4f943af8dde3d947b0811b05c618cc2a785390d660ebc50b81191a2522a627d91b0875f1bbc7b28f6102360b8c319854f0a721acc36388210fd21ed44158c211d9a27cc6878223073a46c457784f7075d18ce35986c71a62127c5e1839713fa338c2858901163d127e4a0893f1ec2127c17ed05106cd0b8e35982fd0c6614e42a7885b05c62cec45487e9103220ac7a9912926322cbc4688b531c2e068c34a8870967718cc3fec5390d661fa440c882b1ea61f743fe42e38c66153c29c82fd0d66046c3f486e1103220ac3ac8f530fba4c643fe88af1eb20b8c70b81a3218e3b5234ac6c71ccd0b8e3638d0d176a0b8c7b5828f0d2922be2a785390fd220ac98c88191ea6216c5d088d1115e2cde70b81a310e1234636384a30a0a43dc093813924be32aa457c8d117691ff62a7858f0c961bb45ee86e68c67046c59d82fd0d661b1c08d833d0ffa142c7ac88af0a82207c22487cd17820e249508c1d1a563dac1478632915f2eb467a864b0dba17bc33c88af0fe91ff617e811b17422cdc2a087fd08931acc32584491e252cde3fe86c716c2128c28289b721ee049c885813907d6497c36e85ef166e2aaa5b0c9e9072e2eb217ec11b1ec23d945ad85390a9e0bf459c8b611346088c27d92170f7e1e843d788611c2e044c0d188e696c33d9408d8f6116b60bf459c86b30b1e192c5a242fd8a723d8435987e90dc220643ba87591ea62b9c10d822316c20bf470b4b618a7227c4224879096b72cec3598c810a821fa437087750eb22b9c11189d0968b153c29c87e9103220ac7a987dd0dda385c31683bd17912cde3fb91ce8893103c19e86b30dc21d6418080851daa207c3e6915f0c520fac2248cc6965b1b1c251894a85fb068c1dc81eb0592021417e4b2b8fd21b843ba875915cd2c7e3b0873496370e5c5de4afd810a0fac207844895f344bc2b84ae7867a0f8489c8ed4953b192c4d94a7d8a8229f24fdc64b067a3aca4d9c58f0c59252e8bf8a9a924b04ac04c81ec85fb0cf417e49018a8214e467b48c58a8214e467848af8f921adc3f4887d0a49228e2a085391759112623e844890e3231454d484b80ae410a19dc33b1c2520b61c48bf28ffb2f041cb89fa8f4b10441f6924919ce1e940d187e3115e0ee23dec9d5073a2b723d8c6b30e6912ee08984f709751b8e2d7804704e1006608d80188db7033c24a46119ec2286203ac6b509f601d224fcaf9073a27f208cc4fb0c2102860d18e168033028408c801912021b6a050c49f0232006405086e30db60e847b0884a8dc724c436d449f8232006424f86968db73d040db83f51df11b662a784a10a8213e434c87b1105a1ff470b46998f461a62351c6bb1a0a46c234cc48109751a5e64c83a11ec2274221ecc751676325c59b862e86970cf48d541198232028421e8c650dde35fc1a5869717962ebc58d8bbb179a1ad467f8f4110321fa437081a31ea61fd43ac90c1081e2bf234bc43d18ca1bbc6bf834b023202845c6843d18ca1bbc6bf834b0232127c5c7462f8c96331a24fc5410d6a3d042a781a31dee384a1a5c34b07660ee410881b7093d14867a98522887b10f42904611844646c2290c1190a422e2a21ec119014210f4290c26f1e8206cc0db83f5093f3be4012920707ea00b44d980c90f7912060898366887b10b40a3843d17962ebc5dd86b510323b747a987dd16f21bbc5e6443d971e10f45da84110dde1a8a21ecb9708221ad4240411986c2046219dc7b10f4649220deccf7067a2d2a08cc11b037a0464050833b087a127c36c8611028e1adc290862f0c961fa441587f526822cac601833d166e19ea317c389183d148635b88210f6a1fa441585210c5d127e21e833b0232127c35b80a11e82068c0a388190fba1fa43fa8697196e2cdc6158d2d16b6192c34c469790421ed43f4882b0902153c70b8411184232f224fc43d0676046424f80a11e82068c34b86e30d6e20643ee83891856306a34bc6b70a721fa4410882b0f6a14e42a78e1718424c1c9a08c10893f0cec0de81191de23d040d18c650d6e028436d86e310321f7445186970d9216bc8ae83eb093e21c446448a3985633ca371c0a10a82320236dc3f50a72153c410885b0f6a3484291849f22b918be2408e170a9e10448948c00867706f408c8ef101421bbc31786d90a420cea308cef10d8a48142c98c651e8235fc0d98611173a24941228ff10bc91b6677886c50db2164c8ae80a121f51b661fa92050b263194308834b173a249412283c9198918be37786b71e82068c05085250fd2208441587b50dc618ba19dc6b70a4a20843da87e910560b8c70b912085c733d454e8c12837b046c05081bd028e0b8c778860f0c36185c2f781190d6e148441087b50db20cec59646d995ce2e9c5a28411169506f608d81bc83b30ee488f83b4837b) (q (ReplayFast.packedGroup 6 0x1bb41ad84ff0a4a22bc7ac89aa915f0d6c29280a11cdd0d6e1ad85390dda1acc454c54f0d45157e36a873486b71bb429288a906b60e6425186cf129606ec7ac8e0a86b722a4376852506b60e6435988ae86b71ce40dd84a922c20ed454d85350ac2157c1e4801f004a10941ad915a91bb0e6437648af9782228c86c8bbe91531bb429287f30c6706ec31991608ddb046425186ed0a721acc45786cf129620843da88a9075d22be08c8f59014214943f0ca310fc11bb608c80a10a4a1bb425186cf129606ec5e2839713fd1bb629280a1115e046405081d9107e4a5437648af83761bb2319c56103b1149605088cf023218cc29243879e8e0e1a34bc25304c600b2319c11b0db21a5a292c11b02321aec358863319ea14942a78fb5077a0f0c60986cf087518ce08d81190c663d84457853911a30e844f448af9ec222bc27f89ce915f1aec25d8f610be622ba458c3a1133922be35888210f6a0e844f489ef1e820ebc36688a9876210ea44dc3d5066a0cc42f341198032028408c8d3d1a161ad46a9854110421fa440c87b510561f746658d4f11363b34694489b837612a4365894a8233028465080a10232046c359854110323d4c7618f4090e31b3c7b547cf87da1f3c94045ed8bfe1ec208cc0a11a061acc44d8bb9023233e429c8821071222a43da8c15072e1b3c4fa83af02c23d1c1d8838682330284681889b177234544988933037622a42a18cc30712305439c8871076a0ee454d8925077a0f2c1648f47049e0d6c8a6841b0a6a4a64355854d1e4611dc08c85ed0c9e3442454cd150d661fa440c8735071220ac3ee85ef182a0ee454d8ccb05923d1c1278d1113661b347e6489b8d66046c67c85390a9e3d844fa8223157a46c242ece6b179d216e2fe87b08fe70e6499d46ed98de2f1234cc4a10d3118461c786108d2b0e447c58b748cef039c33983150eb518ce1c883a11ec226fa313c399162d15be16482fa89771b5c40587c910f912de1f68c7c89030fb463b40a1814200642408c9a895f46bc3f944818142327425784810236028425d85050946131c09c8127136e0fac7ac8ba1221615bc25b915f11360e5c3e391d91dba1f746658a028adf26dc1f586b3224e207a25dc14719060c1463b44af8902046c0508f65028e1b1c3598819100a3b747a987dd0f460d9c08987350bde1b7437784f7191e2174313448181422cf405084810dde327a240c4810dde1b1c08d858f014212bc7ac84a30a0a26dc8858ba10386131c1f58127165a078c92f93090dba17bc8e787c70f921f743fa862b0cee103c23e844c895f15bc36384af067a112429d864b0ec21ccc574843b077a45ac3768cfd0a9a12ec31944af889214ec257456f8d8e0cf432586950e661d84579843b077a45ac3768d1b0a9a12ec2b747fd8a0a1b7225dc50b02c23ba446e4481823602841fa8b3d1eca3d8437786c70d661ff42408a071a0214ec2508819100a1f743d18c2b1a8212ec1ce8afe897718541b384bb0db912063fe8f651ec212049038367089214ec325876120a22ba2240c48108911ff637789351a3e192c1b3876120a22bca240c53b09011d862ff833f24d221f239cc02b14851cce2c7882b105e1f243aa87df0e02457c180862b15fa19ea34ac97d177518ce4f58397175d15be5dd839713ed12be5d98bae813302640f74481981a0e3c4f5443d8a0a43da1acd12d0dd5075e7d4887c823326cc7bd86ec8143006408d80a10232075c648843d0a9e0d642408bd316ca1adc3f487bf0fea20ac25786ef1aa112be23f93190ade3b6439c8d4a89032ae457686b70dde2f521acc54f19ba2e8c35b87e9103220ac7a987dd075e0b241ac864b0dde337a1acc3590c5910f664881d71ec23d9421e8481093f1ad4642448195da12bc506443d93c232ec240854f04461ad48d841198142046c3598119087a127c3198aed0dde14e435987e91056153c89488191ea61b1c63d8c39075e3d1c7b587328c6718cc3778ce88c6714e437786b30d8e2ea439a83970bde27942b9c50b0db9127e08d81190dde18ca21ec6b301423d8421e8f650a9e127c2b98aed13b115ce35984af8446153c29c8aed236213ec644449f939a14e435982232362120627d8c72887b046c08c86ef093d046635980a1023214e42a787fd087a2d2423f85730fd22064111882b1ea6268c8948f59165e24fc5a9443d8a721acc37088190eb23d4c76a82c9075f153c29c83b307720ef40d18fb50d3a3b8a08cc11b014204641d78543173e051c1cb89de875f3254359866d08790466050811b1ec23d940a38b5b075e2ce45468b49134611fc1f6822309f6046478e43af8d661ff43f486e1100a1dd43ac87a315ce088c4f189f109420fb424084bc85c711fc8a741199eba4922050c11b00321bbc17181191a4e153c29c83af17aa1adc41087e90f6a20ac8948c31072e283c7ac8695014234221d7cf611eca283c68482230d6a22a208cc2e300321b1c08d8119075e142c7ac88c510b612bc5b288d1169d12be2a7850b0d8e12bc5e98d070d6e1fa440c882b1ea644a470b8901185d12be19e864b095e1d845d8485b96b234945de864b067a1d8635b87e90fea1d8433c43af82320b8c00c811b075e216c5e986b7115d216e00c811b05c604645d08b3f00320ebc29c864b0a9e216c36384af1162128c28290f7024e) (ReplayFast.packedGroup 6 0x26f242dc16106fd20b688185148fbf39bc3d9c39913bd1e9611785888e9b1b0461b473587b20f6c72c47338e660f641ef8e608e673a9c1ed8e5a8e2b013c38a46a38d461b62376c9b923c2389a36cc6d9071a0e3c4ca46d9938e0e7456646a387420e441cf89828d330f0c1e08bec8c670594880462fa4923172313cdad05620ab41538da28c230424357457d817e033c11e455f8c1e1b142f44521845a4bb224ec1ed217a06460f5819103d9121e1c08fc707a511262a78c9887eb090c3a643af87822e121adc053018e0f4c1bf43018aba059427a41df83be0ba211fc2e7252e1654173863f0c8611d411f842285d3218c561423f8b2a0b9c32180830c7e027413691bd06521a1c130825906ae02e407b802d036e07aa114c3b9076606cc7f841df87322aba08cc0190de604620dec3991731046600c811909ee06f411f822907ea38f425186cf129648340d981e303be27841e4843a837b04640de82e916a60c0427e89a31ec21e92180c0190de22db2174c119037a0ba48a18f6111650ba60de801905d21bc46ad42e98032046427b823f045206f417483f50d660cf435189651a6614ec40f87571daa0c041648085119a0ecc1de83c9093a086c4f042e980321bc468a41bd847e046427b822906b606f417484fd08921f7c27b86d10d9e08a435986bb163210ec29d83bd075d11263598f61133e269429d85fd0e690ba63138f61116106f627b8229037a11242af839905d22e3a224c4fd1ec2276c2fe885b067a12d48e787c90c961fd495f41bd845206f47b084491ec208a417488d086b700641ad86f116850d6e43d8119047e13dc00c86f10f6632d411486b30a761b843bb86cf00320cf41ad843b077a0f2c1f0821b0b121ccc2a6855b012614821adc47d0c5d06f60de82e90d3108a600c81bb04523d341dc8a9b076a121c0128b7285d30cf4325885b0c664afa114c1bb07722a6c11482e906b5148629081a30db108fe00c86f30c2208fc4678f59137d08fe37686110232249427b8019135208bc2be823f0abe216c29d882d171d157e2af8c968afb00640dd81eb0afa26624d4c9a91629157e29d855e8ddb3d843764739967213f44cd46ed8e72184408c89e509fa1bb24f2cb29071e267239cc61102323d8439c88b3991213f44ec47398e7213f445949a98da213f44d446118c221a8c4f1cb9b13bf0e245ff499983760764114c019107e08a42c44521894214ec29046d9876a2a6c4ef83b88c231a8c5a186a30c221a8c65a86d917fd256636585e48afb15f422092989167276c36c89bc8e73322c36c8bf08c23184461d44eba1960eca0edc4f1210a13aa08cc0190de6278c4cc873912b2046445981db21ed22ce2c78585094613141f588b293c70e6439c49bf8da20e844d447399332046400c89bf07ea1ce471e84a30d9e04e49068f6693c3028439949df804a45324dfc11912b21a8c7ac87e0937347844dc49b3817a02ec1ea49998232140c00c462b8b1e18aa4becfeb058d25664678118927f18042fe8ae2926b14ec2a38c02924b0e441cc8b7e8a1b0e645b84119823604620dec3991759046e379801882330464286811b037a1a641cc8bc30d7614ec2c28df2837b046c08c850d037a24942fe86b307322f0429d8e50837b475c0de885a8fbf0e6459147a587322c8234cc399176d143608c811b0a19149667b853d198106f62fe8e4f10221c0440587df0b1e3b7c32586790c5614640de450d8f4a1a6429d850d1ec224fa286c53b0a4a3d8428645258c9617f47b78e4f077a202c29283b28d3324d435988051ec21a6449fc3a113f924d62fe89318d663942492c6bb0bfa12ea3d2c7a51ec223761d089f08f4b163c3d288dd16962d542fe8edf0c96393c28c8aba91bb3d8422485fd067a1ed632591571c9d1e967b0885b08930e844f9430587da31fa08cc01908921a8c3da887b060a34cc25087b503860462182c87b08921a8c00c87b5038600643da83050f4a31fa182c305199d21ee3518c8c8f6b155c8b044498d4632cc00c86f3168632343d9853b089232d23d9c11b19311cce2c4855b0856113236cc6c307861b62290c52110311b66325833d0e661ba2351c6f1003118ce3258f550a3221ea20dcfb117090ebe32581d4870f20ac374435b87ea00640dd8a9b1e9a0094069841b0ab24a620e1c1c30a7614f466141c399f2151c66741199a2a434467540a1891a121c069401986b6006464d801906b604640e18bd301422b020e1c8cf003202841ad81191aa6341c08d8d250db23db208cc11906b600640e18539070e18cc7ac83a113f10e1e1ad8019023623120e1c11906b600640e186331eb20e1c3d988dc870f233c0e1c11906b6006408d81c30d461b3c35888dd09f213fc67889ed10421aec2a781610f6a3ed41d783bd070d2376358839911522ef2351c39916f5070e7b081c309f213fc4f641c38d621a8c1d0854f13f104661ad80a1003223745eb86b7023225644ad87390c6634a451e854f15da1fa440f8ce110561f8c66591290946353c0e18c32920319d43ad435b920202841ad8ca092030e6448041c383864762319c4a50376252c3678632920324041ad8b90920324041ad8f610742274a480c35b01422f3c46ec8cf023122be365925e8a471a9429146ed872226622afc6b30abd0d6e46e835a8a4b0b243ef89b286b7)))) (q (q (ReplayFast.packedGroup 6 0x1f864df87e08853109421481b31e5907960a3850d03ca3282286c3910a192c5604b861916292c7e13380969637240c27f8848890f16bc1598486912f1aa41c1457d814603ac0f782070479122e2458897017a15f2521c0a3222a290a58cc35b01d6466c7b3815903620e141c1828b07a52c5e2ee86ae93770f044dd448b912e122c2be4b158b2a43e2589c26707f128d610c83d293e3388c2a0854718ed17a636685e89353019c07e412fa33604bc5d049a39db627c401644878d52121a44bc1ef03d6041c85e457d8afa3fbc4d14857a34606cc01646d99a22193c68a4495892a1a4a137c02d036e0ed20adc15b0221025e53e80970de628d442b826f1ec21b6242bca3514fa3d844d48897073a215a51ac3a1073e29f47b0898684df0d6c12d826f1ec228d455e80b7018208f257fc27115fb09144384abd83de07ac0928abc95e70b4487642fb85a20bea577c55722492bb620891b295d3195431f462f93be08fc21182470c5d2b360dd81ea95871b2c9804ac18a6a2af603f802c93532aec04b89a91df12aee03f808107711a9e5ab8b5d09421a9a557caaf1a06150c6614aaf8a82151c66c4a43a3e61a4a51ec3d103d526a60db812503d9183635686a90b2e437427a81850c192646214842b0912476a473c54d2249233625491d08d47034435146db81761b6a351c0bf069d1a7e12382f28d1700ac85d465b988213e461f41e5954e2d0c34c81e5178a317451e8d328c5f0344176430982a2002c3e2423f8b2a18fc3218657084507965a1854f18963ed434f86c10752355a0f1c62f18ad077e19682f481db18a416c4097812e233c04b879f025e025c07684a30991025e07686a30de6077c04b81e504d60064345867f21de3d8428a836703c6096c135826f00fa08fc05180b9141908fe11f87c1083a031c2b1915283cb07940f08f6111cd025e37985af012e165400c430793063be211fc9e503d1077e35186f301da28fc4d4823f012e077c46685ef060e0ecc1de83c922f2290c4388990812f08fc04b8091013a1bcc51f807d0b5e165c1838309077206dc32d474d8dd63d8c3a649a98de626a400c4aab8c8e18fa553c6b718c51a8e53e807d146a3d843514a3586ce0d6c55549a98b2a16bc7f189a893f3058443890ff13ef0cc414b46ed924a1bb24f5c3350cd5278627b84f28c1b1aa435692ff0c19277e2ca89f721dd264e1c889fe93230e7c1d08f6f1322193c4c949a98cfe18fa32dcf2d005a125406489a28c1b3cb466b802c8ac33c1c8468692845312ac08841b3895a06e40d981b59dd614d20d9c52f0a6210940dc8f2c827715840da853081db03b437989a907de04ec30681b30032277c8c58655146906ce30686f301220964183830913f2197432d83b9076608a40d9915b0d9a481209dc9a907de03b4379804100fa2a9c00c918b0b2a02e405d80bf155e108c32189e105d604ec77c8edb13d62b4a557c1bb23a60762553c0ed047e02444d483ef0de6010403e85ad04b20c1c1848aaf0d2648fc24a8edb154d2abe1dc83b3045206dc1e48f2d0cd52a9e0658f2d13e32b4c09389eb836e04440f4818b11cd26a607686f3222627ac4d483070032195487749a9a2261bcc0209029135200624f5d11301da1bcc81a807d13d600642ca90ef0cb2190c8c989f10cfe3f5c1b381251df2189c44249ff97e22fd427c8bfe93e303b437989eb0032444c02089e081db1bcc4f882f701da1834020807d13fe2a9c355920514192aae0928ef8954f3d8452086a293ff09c40ef8245154e1b3424349f193e227fc554839f16852a9e12285930c1a19744ac49ff81da164c306804100fa09ac12c89eb15a6481435589fe93e303b4020807d13e20fbc26184c1154e462c05c8aab06ce09c2555c02b115d2a9e4f884c101da164c13589ffa28e077a4fcc60d0d261254068846b0bce49ec14a49f18a2a3d844f844cd899a1aba4f8c0ed0d96164c3069239008201f44f58271005609147b384cd0bd127ae02089a9813a0fe2076c6f30b5a26a417b8a7d0b56096c4fc911313d640a44f8804100fa03b41a780c913fe00b24f8c2f713be40d4349899f0c4e2b9456b8ae115b62b3c56f86b113e12a361e08be493f3277c020807d07de04ec8c580eb017202fc076802d0d2606e48f9842313f129f64928a439c2a2e6a4f8c54113e1065e28a815b023e065c088462d8fba18b24f5c2f313d643ba51ec35d075128c61c2810d0d5d285e4c1802c93fb02f405d83d293e30f048c149a980fa26a44f880ed069e03244fe8a0d9df227fe092836693fb2c4c1cc8b4293e316b44d489df0d2640d44f8825b133e189c55449f98b2a27de321824713d527c6020903504e209143138aa707322ab24f5c6430cb20bb24f2c125005927862ca8fe10c850d6e02a80c906b5277e02090309373033c78244db89b6133c35746a796da2dac59a8b2516c62d5c2c886c106ba1adc53e86a6935316ac2d6826b013a26a425190fa935347440ef49a588da12524d1c66b0d25267e1998296933326644e784ff1905266627e84f913a52656026922c92d325a4646419783c2042c0cb42278362047c11381e693071b3c980487b8dd221ec3734965873239ba492c39f07322ac2468c1ef03da089c1e848cd9cde0e6470a8e6e9163058478284f290f74d041e08be90a9e2f9a431c3a10722) (ReplayFast.packedGroup 6 0x373c2db8da696a7152c3f44b4d8d7612ea5a4ca870a822a6252bc5450a8229fa52aca570a7e14ec52a4a5794ae15246274b458102020c8144b3d8d6217dc8d54b3b8a8a1fa259cc44101de11a424b4b37a016018259ac58d21712cbe64285fd191527be67e84ff13dd2cb627c84fd14052cae27c84fd140d2ca636183c703a9075e0eb9122964b166431f40a5807a0292262c3ef0989078e23d81e2907f084c41f4b238952108a004ce851d0e39dc0048df881d30c6c18b830f1cf500d601a80e8964338f42818b1f808a1312574c59915d12c663419288962b0db4589c31d05092c261428fab25152c162dc831d1f092c0e232929a95fb0cbc17a4ac18d6a15243f44aa7954e3a0c2da8e88954f16e42db8ec69547199c830866895132a245518aa7160a17dc5814aa78be617f45844aa38bf618043018d4c951349e465a4a7b8c52243a521c0d300520a5251ec2af00c5278619a866693bf05bc0be81811b19110e1508442937f373428e8dca9353103c29749a386be0eaa4d0c179043605ec6be499f9bc237546eb8ddb1fca37724bdca95044625ea4ceca610a9e297a4c8d027003a3f024a2c24b06560a52499c32506ad246e078823c91a3010c1b348a9a17e102400780151ef122760b0819e90f711542414841808e09e23fbc54523611fce14680d28fc300b409083668fbf2bf44fc47d58d7a193c37341b58d5a06d429847bf8f7e268427c899c8f7f13fc27e8b4c8f1b193495087f7257d1de61de827d07011d2e3ea882e8e1f18345c2470d8b1e1f342d24415808e21d216dc311251d0b66103807f01f23e72047c3e708ba013c03d81fb0e361c4c3c78f950e1e104c7ed81a9011d0236073900e801318a418a84610862002417c8007000a105416c87510f19002621882f90c520c54073846100120234386874b0ef20b6c0d484168f4301247f947738de248223b6c5d31e091d3615a8735848a0a52399c0f500a2086480846ff88ba0f9c20046d985e20bb4127863c8d73042c92346a78406055a34ac6391c491a4606f805e8cb3015c02a80531c7238c42de8e348caf015402986a9070918be3e98eef23a9157e2c9805700aa157a306c82b0f924a822e1c32f230247fa2d5c5df133d15f61b382768aeb1b042e144d386e23eda24eca8914f512560258f9289170c5c826448780964892222c5bd0dfe47f2221c7450e0e016c002828087f305b49008f2f0fe2004c00190aa868b01dc8b8433b80723d9a19bc54105e71ad488b423f8d661fa2113c0f91f7d07b619e83e083c70ca473c41e18aae4ca464440978a9e3d8a049c09704ca025c13086f30125063e03e8083089d056e0b1918681d71b3414781630709024e3cf80eb012e186404983ef1289024e049823f012e099c30c8255031e16bc356815b03c600b479681b180fe020c06090212369056e04b8619031e16bc356809304aa089c07582670c6201f4016811f02b6025c30c85af04ce06c408586a90d5a28fc0f0844709123c1c2b1860c83c7047c0dc815a831f16ac0c741e19e763c9427a419782b20e120c7c0eb0126025c30c8227031e01f4041844d018a030403f80831fd2158c03e8027093a23440f586911e660b1c0cb81e10fbd065e06280c10ac6065c0f0c28f1161065e0f0896711ee23a44aa89331d7e22b20c7c09704ce0954016811f03da025c1338255032e00b408f818e83c32a9c34a84290a8222a43f94197812e03ac133861904aa00b4087810b0346047c049822705e60d144c1810f0346047c1f587df079e1abc19b86b90d96134c0cb86470d0a47cc841844d03c20cec353873310f6411c41587690f422bcc0f1433b88521ccc2a787f2832f0fac3ef810f03460cec2228197057e1a4a19dc44d03de11f4348821b079e0fe43538699090e1b642218d47208e0cec69944879d32381417c8ea88887193c44e8389186d0fe634a84290a8215d43df87a124921fca1a2c0970c320fac049840f222626442158f3b1e4a07bc19c8475216e278486e821b068a1a9c34c83e10eea1dcc3b487a11dba078c3a690ed05a2411a1a2c69519ce1fca0f6c4ad037214d488981ec866f047c085819d03360ad415f81e1089a07bc2448685066e1482113c0eb012e18642ca822707de16ba113c09701d6024c30c82550b2a16bc1f989df222610fc20e8345047e020c43a822701a614841a689a8868b0d1432c869281271e7c00c80eb012e18642ca85af15760954049805510e21db2049c3f304de00b408f81b7077207b40f480930886472432b90ee845b00b408f81b7031f12ac0ad40eb812e09843798097031e08b412a826701d50d6e42c839711a504be1d08399108103ae00c823f025e00b409380eb02163d643f0857d13fa43fa074c0e9014508fe1ad876c845b025c0c78595045a23340c78f590fc108b630c826704aa18bc11f80811346014402a80cb058e108c34390ee831f025c0c78b13147d079639a8ea507be397a0c7c6f3031d06ce29d85471235063e04b8b1f04aa2c5400c81b306b6215c0d980970c322c540f28b1f14860064245825521f60fe42d786a91632047c796822d031e19ac24a418f91a2033414583d1058e063c0f5422d817608b451e4429954644d20f2c0970c322c5400c8b1f068a06cc1fc84868367025c30c8b1f162a006487d82550eda079421481b31581)) (q (ReplayFast.packedGroup 6 0x23d406280c3018202dc041807d010201fc37886ef20ea0ed481083570c8214cc18582b1016e030c1ab888310fe235444a40738d8a1bbc5b9401780120ac444c4009818a030c040802901b62d1400b8073052e002455d86ef12ce258447b82d504d622b4168866b069d002600b8073011e036c16986f111e203140618b450cca35fc01480c3052e031405b84990012223c4af8949123e0cfc23f8dbe801300241db8dae80e7023c00b80db168a0314060808300fe1a1c37786f1204214cc55d8d7f16c22d141308d7f018a02dc24c80c301820f4c074866504ca02041d382f90e6201cc2da82b51b6901ce041807d00e6020403f8e911c8a380474d8e9d1d3e0c4c0fe80d9009e117433a84311fe90be603f80830a662d14455889f0d82193417c43a78b663f7c4df42f980fa01fc28f83a71bea0be4724451f91da0b4449e43a7818603041e98083074e23cc477854f13f50e9e1d283a71ade147c75d40e980fe020c29980c50186199414e80b700fa01cc0408d7f09322d84553834f01d2002429a8837009e16e422e8e411bf63a3474580d905f207fc480483780fa01cc03f8e871ca6381c7658ec9009a036417c81ff08be2402004c081069e020c553807d00fe16dc2da80091c7d0d3e1a785b70b6a39ca343c0db04c222b45a28967002e258406280c3157623dc168866b0d0d1cc604082b51b651a1e47b80c3018202041e9864f07823a621a7ce9b0b7239d2047c0db069e023a1dbc5b91b9d0d3e48b82e9818602dc377826106a9023e04786ef01b6226405b80c3069e09ac469408f818602dc1ab4017802e036c06180b70bde164c93d85e9051e023c1ab80db002e17bc93d85930bd21a1c047c08f051e01f404082e906162d1404086ef1576259c44c88f7115a0b441568db085d32d1406280c30ccd0b564698898811f0a3c478401781b617bc00b808f018a030c0608021016e0b5413582611486480c362919e85ab030c05b834f04ca1cc48cf408f81b602dc06182d5002e0d5404789410dde229216ac2d501b609ac00b80c3016e0d5c37782e885ab098406d408f811e098447842d3a37225aa047c0b7003601b413280c3016e0d54377919e810f01f4040830a802f250406d8b45010601f4039808100fe0edc44d883711d2259c55d818511ee22841df8d951b6635dc6e28dbb1b0e0b4c16882d501b211741f381fb0206023c05a801708221cb404381ac914b23a4061802912c20a6c4528abb11ed229645083bf0b72369244dc0db076e2d14398889b0dde229244dc0c301b62d14062866b00520a6c44d8b54914b030c062866b12be238c4ae864b07863722398cb45018a030c39886ef0ccd2286040807f1b6a2d6c6cb489b8b72226a1dbc921076e22d45a280c501860304041807d010200a403f86f10dde0c2c81086670a661cc414d83c1129a235445288a71cfa22824a6c0811156257c551896291ab0f04040833d22663a9c4a6854f127922d61db88d511e2099445a492191d224841c68898924323a4132919c8a6b39ec2dc8eaa81b7036c490853492a3030c06083cc8a6b14d448b4941818603041ea45358dde02dc00d806d010601fc4a086ab12a214d45b649519282020c355807f0a6e46dc36286f1128f35fc48ec6611239250606280c30182020c040807f0de241d432090211afe14cc48e807f018603042f783d5076a061406286f10106408404090750c8224e65b18b1c9243036c48b88f10dde1b2406280c30182020c040807f0bde1bc483a90210c8214cc5ac8d7f123b2d8449c891d0be2248249cc083127225444b18be1128124e62f8894712ae2ae449c4b6192be25244ae893b1572247a5acc28f16e52a8e3278e9891eb030c0608abb07a5234e1ca88d291e302dc84040db81b6242c55d80db16b216d447885f1122e1bbc06180c107a6031433488f507823722478c0c5018603044ad88f107a60f046e486ef0cd1226e061802905360304040807f1b42364492d8da507760e942f1c3c311a9104e04180810c85036e06180c1010201fc5b080db0d9a496a06dcaa30826036c0a585ef11362d8c2f1489b96ca226a5b9c0c50186428a5b2c6ef122d2a8e041807f0a662a8c06280c1010601fc8104aa3810601fc2f785350d561ab42f186f3113703140618083010241d206dc0db2346104e5b6891681b72d84041808100fe17bc06d8d931b6e36146dc851d16e5036e5b0808300fa01fc2f7841316e6036c6bc8d750a3a35ea06dc5ef16c22d64060808300fe2d946cc8dd308c607fc44d85b1018a030c04180730bde0da436683770bce2a8c6d482a7062e3c3c06c80db1ba236f25b2c5ef16c22d645b28b738182226c06280c3010601fc36683770bce17a455186ad0a6e1bbc4a14b6587ce11742d880c100fe10243c18f7f11360da41bb91e71b2214746d544138b622d64041807f1b02363c6c5851d08c60f9c5b284130f163eb42044b658106362c03e8d73003610b421983fb1b112d8648b8b6116c92db606280c10de2158a5b2c6c5018a030c0608083010201fc2f786f10dde41d481083b5262206145b1c6ad09e92d8636280c3016e01f400d808100523f243778357061609d2455c8ab12c60b4447a4b5b874a370a5acc917137f01fc6cb80811b6a020c6e580c50186030437886ef20ea40842998dcf0c8226fc314893c96ab) (q (ReplayFast.packedGroup 6 0x1d243ce8771011a194c21686250849229610281fd114337b42958dd68f3711c43388f0b085610b4312848320c61ee43cd48899bd221bc6f286711112375c0fd81ff113f375444dc4e51bd922262db80b10a5614b46f682031baa042c444916d1bba1cfc3a4879d112b15442424889a1ca27f2441c001001a3e02440c07b08aa201a269c4d31ba921fe19a879787b2378235ccdd522aa3ff2118c42d0f2e37840fe82011bae375435c823124a91e5e23980a7015e07c483389eb07a619b431286390746120c6ee90930f2d21be15685b5062a19cc0738457009e357443784090f063eb43ec87b90f32181c30590a1011a12142a1823f103220ac3ee90c91f5e0f142a88f5a90df19cc18a80e70b6a115c027800f080e1e0c7d687d90f323ebc305808d090a0f142a885431f6521066ef83150ce6115c14e80e710de37bc43d875f06820bdc420487b8f061c248a0800700bd21065818ddb048a16d43ec86070c1616841d090ad1bc60d9c420486f862a039c14e8b03056e376a436c3df1bbd21ae1ef8dd890cb37c42728ded10ca219e3728de090cb138423585d11be2085407a846b00a645346ee831b09ca37b42338eff0b62138479a8def0012034c19883271bb625646ef82430b320a8c14087490ee2194c3148de722de042c19d4855801219bc3388de91bbe0c9c3fd484981e20624038806b003613946f684e110aa219437288491bc121966f1840b08d6112c2178c789093015c424485589ca37b4270805708e21b946f08849a2d217444be48378b7a0f8c23284088ffb13942e5c6e51bd917162e585c4812302440f74753933225a2398c3670d0f010c0a0462d8742282a301c4fd09fe33ea1d4c35f0751135e1e183c117d5133626b84cc8bc71374271824c8b6716cc6ce81731c5916ce0c18d828a6b0b5c7e591ec8a3f13a4357451382ca126636784ee886b456470f442f885e38842198de8885f10d42178de685f3038480482f8874f49b46a742f9885e21ea165c03b00d906ce16581b285ab18dc92d42d38b32319a165c223043a28920d9c98f044225b2018c5630062034a0bdc3c3151905ae0bd89a102d506c687c83f6811f15242a58cbc801306c4047800915760e7c441408f836206cc004808f074e0e7c1d185a101860304041808100fe0b2c16883d307823a54721851b0a3a3eca0d9c009011e06c416981b310fd0b4e1cf8008836709ac1cc88808363023c13281b2830f128c95b4145878223aa047c187028a2aec00481b105aa0e9c3588081011e227c16988eb15d2243c40c82d10ece3adc21c88d88363002417c86010362221c12e88b885f3051400482f9076f2aec06180c107a643ca17cc39111c10b5617c8b45121e244c1d383b70012144c24c889f0d620cf440f82d50eae0bea289c53b11f9126600489130c06098444343b780120d3c0c783b688630ba41dfc12d23350ede05b80c304d60d5400483b7073e099444a43b7828a3d84004807d0102180c1db83bf067a10c416884991bfa0224432449984ca2222218cabb04ca220a1dfc26b04ca21fa1dbcb4504ca22421d3d1a311fd0d3e1cc88b8811f023c48342e38a860b8a17cc009122617f448342d5957623aa167c2d121f906ce0d888b88043008403e801b00520be416781b3157a21b429e853905a906ce46181b30a72230446342f980fa01fc0e9807303ce0ba617485490a96151448c88c1124d0ba643585470a820b5643388c110dd0b4e29e853911f2230448142cf8a8a14fc72588c1126d0b2e4488b4511150b1e42a84fd125908ee42984fd1255063e1f7818e8367230c29e88bc83630e6400441878012241c3008886828b00241d0884881af06cc491853d1231023e00485f3121501ce0e9802100fa009c00d802902822af40a240098012245a018c0c5036100260048027003600a48fd80310bde1b140398573174101ce36285ef0ae61b142f787fd001217bc047807301d20a3c47a84d906fd01ce01880c1004e006c0a080b704762aec0398864811f023c00d802702820d9a047c01b016e030c03e808100521bbc1ab830b04e101ce06180c107a601f403f8187039d00c63788916802f1acc7894009811e005c0048917018a030c0608083010201fc13286ef0de219a481086410a66251a004cabb002e0314060808300fe17bc00486c500e60a3c37886ef030a41cc8108938801316c40478abb002e0a74004805900fa02042f788f7058e23a4165825d115a25441df80d712ce0b440188dfe81af020c04091f8806300c406b808301023a546fb8e92859717bc0048059002e023c1638abb04ba061447488f70092030c05b808300fa020403f88ad12a20efc169896b06aa0cf47238e8f1d42380c7518e33059e0b2c22e83e701ae00c492642d38c8e0204574896705a23adc7ec9340858f2aec47b828f04ba179c2f482c7115a191c2c585990672259c0c8c2fb05a218b43a9408f8012005c0478916830f0f042f1408f9172030c06085ef011e2aec1e98059018a020c040807f05a61b2437780e90de23f240c890750a2240840c59199030e19046bf8533123a0ba448188651c1e23f2169c5ef157606143638191818202dc03e8027003601fc36e85130a22064411d8e0881d31b2436e408f90920e5c45c40178012023c00b40db818602dc03e80810dde03661ab830a811f) (ReplayFast.packedGroup 6 0x81c12183730a6b14d46eb49278b9e4632489c0f100720ad403642a7864e082c0798051057e41ec0b481891baa24646f78009054e244c8b4847708f237b46f88203063e248e82f815492433c9c6f3491f84161e5a48ec47901e201448e4832f1bc2246c15f83031ea1246e1ec8dde923303c47d04913801216e42db8de5208a37c2073c0e31bb20a7c0738de901520354028873f050a3774040836d06e237846ea91c91f0e11ac6f882f11bc9243e1ee8dd8835b37c4339845b01ce16c418687fd1baa012c10086511bb60cac2ec8ddd22f61ee432986290dca379c6f6914b09a206b2328c20100960dcc2bf8faf1f721d0c00882868aff002c006920a839b0cc44508dda835b0b240f08df10b6201e418680bd09ca155c2958dd51bae012c0fd890f1bbe06b44d28eeb1bd2189433980e71ac106b62d8852b1bae243c6ef81fb0202443c28b8deb00f20c3405e842d0ca237a478b86ef0ea605a492281511bb21c7c39581ad039a15fa487c30d064a0c9c6ed8de104860dcc485465183f6012c328490b850e1c8c8f646518ce631820f0cdf1017a116c232846708c237a46f28ded1bce13446f58b2509a23cec87b85571e2e1bbc32881e1196502366ea85b1048637ac4858de1064e377c19a8df10d96034427885d1011a37ba485c30d017a08041b982870e8a3cbc0aa817502d201ac6b849079baa0ddc6f0490381f637a422b8459113637922bdc16902da059c6ea4177866200ac0bb86af13061b2c14d417781fe00ac0a5821100fe0cc402a86a90bae0a6c1b4817702a61c9c3c2908d1bca4b6479191f30c6a1bfc6f341779baa05dc0b781731bd637646b8857b01e2410c27a49018ef61c74480836906ee37540b9815492033b9476b8de50b0f16c4203452988b23fb2112c3b10a52015c10c8477229a03541128ddf01e635c42c388ff9e7a376a2c3cef3068e25148c986cd0bb21aba112c3b10a5211dc10c914d044a379c295858709c618ec3574225a30a0ec429484770432453411284d11bd523f631282f4844b012c1d88171044a07349618fc50b32451a47cc8fd11f216dc8168dee91fb1d14797837102a923e618f8371050923ce009801502a21c8c14048f18f021e0c7978f7f02a2004414048ed853a23ae07a906886131e643ca8f99061123a614185b10b7219a43418dee91c7014407980d291c30ac4204900b00c5235603c83191f5d234e18883171bbe401c6ee48c787b63762461c05500b622f60178245005922d60c184d51bd515ee0ca857b041a246a3d5c86d1bb11ea612282b5052d1ca6070805e8c0b14046f581950e5114062808de307c600e43024501801203c40288457009e00ec302800f07ce379c45a87a908ea230c2dc8ddb0666406c0698dd503e208341058ded1bc2159c7888ddf117a1c9c36a81770f561402461c457080d22d601d84571be216d4203886f1bbe19bc2da8605002603c43c087831e5e1f6484b829d054e01a47e08ddb02d237547b9836902a5181645a8df10b6a450433787830fb2425c36a829d054e18146ed85a1048a15f245ac45708021ea600480f100a2115c3c087831f5a3cbc7bf87990f5222f46ef88b5117122f607880510652078c8b480d3203637b46f082071baa04041b786a68f533eb43cc87810f52115c23d8ded0ace22e46ef86d50a0205a439448b981ce19d424248b58ace37b410680d3061a0cbc1998ddd1bb6090c2dc82a3050122b61588060914f0f9c40d878b1f5a45023f5c3e50596378a399c04d0e363de43c7801508310f1603c922a85e340b46f78671007222ac2de846505e2038c6ec8f1b1bd61b5430587d70ef63e3445242f1a05a37bc18f84650b7a22ac45387eb01ea014445481f1078a37841788ded08da453439948ab85460a846f78d71114240b46f448a78b7a11947d68743114b102400a91fc914321bc6f788891ae23e84078886a9113039c18f82a11605219621f8bd88e67377418b82430b7a1cca424c465080d1d7610c846d00a203d48a683351e46020c0048def0d0241d2399c2810e921e148b945518a563cea046c0a70b6e0a8c39f87490ee21e6c31286291bce023479d42f186220a8c2db879b0c4a19dc14087490f3a1e14338827d08ce0bc410181f90aa237546ec8485080e06246f48de51dfa212233bc6710b6e0a8c0048311009a09040068015000a090c6ee832d05de0bd417b83b10682375c3ae8fad0e0a450402f8de51ae219dc6f6846703fe0cea33bc057065a11dc10c8733229a37a4078845b0cee07cc6ec479b8012418c229846508b6119c2308de51bd237b46f380570f36090c6ee832d216a21aa3cdcded0ce216dc32382a30bde0c4413e82810e921f6c305879b1ae23bfc26884dd12b237ac263859903c210aa3cdc7490fb6182c7c687030eb70e8451e42f18ce216dc1518311067601e403b800d1bba375c79c828107620cb417b874905e21dc4312865286770c440268f790e321d6c12082430f720bdc6ee8653227a3d243128a9a811b0a8c0f880b1011a11f419d91511bb207cc0fc88a0867711c402b86710b6e191c1518009062245346ee873f0e8a1d247c68f2f0ee21c0c329862520b610fc6f190b11ae23fac4328f35095205a46ea833b06e203fc0a9408d8ce216dc05881f1062237a44378de500ae11c43cd88a51bc222248a68ddd0e7e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3782156c0ab016601c46ed81f108ce21d46f6821704321ae46f0422b9f1a1c4438e80b300e2376c11585b10e7e0a041428ddd048200441568dd506e6378410587f11bb10ab60f880cf019a083c10b8dd71bda117c6f3863905ea10ac1d1907884571c7405580711bb607c41568de1045637b410b820d1baa0eee9488dd8855b082c10a82111bb2375408087f08457117c4904071845601c46ec80e70412247c6b8407180e21cd40be822b84561c741568de1118e08240c4817486df038c06f82cb9bb2039c6b842ad84561c74153c1f1042a08446ea810102a108ae0388703045605760ae8d70845701c411582b71bdd08ae038822b0566377a115c0df147905d610482071baa3e3c6eb415d81ce0a9c6ec407180e208246ec82150c0901c649c848700e1040e2e9829680e3375403881f11ae224ac0ae80dd020637ac0ba82279e5e1c1c031421382e635c20aecdd9041637841068ded00e2084c0ae80f0842737641058de1040e375c03880cf019a031c0608d5d049637741dd83a5130a08ac2908ad1143e151488841039ae201c40b681031be209140ae41039ae205b406e81f110ea121c10980010006125418a831b0206377c4898ddc842705b4038848701ba07c4109805b0016463a109c92b009201c40f880dd090e3fec7ba8dd7064208446f04071853a084c6ea8071126e0dba038c29d017605a411380711ae1089e48e8213853a089c1098d7102e60dba113c29d0176033414a801f044e05a4034892b1ae1089e14e80cd052a007c05d806d06dd084e48c85b1053a02ec15685cf0ba637c46f2821302d201c2109c46501760b2c6f1836901ce37641098de9044e06546f0421388ca0f8c0728213081237843c0821104323cbc08086a71bd90ab66f78717055a377a48cc29d0176033489f436f819a24f46f79179127a37bc2e78df106de375410a821712310dbe49e8def0b9e37c42e98de508ca0dbc6f285b103e20da40aa87270f0a101a49ec2b11ae105762d58de5130e033414a815d1baa0da414b85b103e205543938f2f0f0a1c1c49c8d7100c2001c202493981ce1c5c3d54937819a24dc0ae874c926f02ec0384181841206046ec492d9bd645540bf82091bb124ae0be8dd90412247e0b98dd4923b3754104817d1bb121d623284671bca13446f64735854e35c2344c91d1bb1121e1b4836f819a1cd2109c1f1064211942438f9b00f2003c6ee84090b62464a081c1031bde35c406e80cd048a47dc8bc8de50b62173c6f88465215a378c02385ad0af9040e6b882b11bc20dbc0818df11ae203746f088751bca1a240318ded0e06084c38e8fbb1bad246e1ee8de0820735c406e81031bae084c48cc5cb1bc121d66f085df231a2472344c0dd03e202ec06684630e2a0fe41908313063237a46f88ddf1bba1a24159835386060d4a081cde11232040c6f284651235040e12281031bc2246448d845b08c237a46f381f1018e35c448f83692322378c0238f0710ea17644c1491f9bc23dcc48ec3dd1bbd246e081807703e20dbc24a491986360c8418a8ddd1bc2377c489cf730796370244ac31f0552114c23b846b08e237b46f48de701c22254440490b8b6a2cdc203486d80da35c23ebc5b10cc51e6e7b98dde8ee700243b98de1016602a418680fb1ffe1fec23784691bca37c46f385b507ce1c5c6b88f730f0f0ddc6ea817311c11dce18983211bbe37c407d846f1ffd0a0e15485b905051c5e07982b920d11b966ec867786ee18161ed8de08a6b03dc80d42bd85720af46ef886f1bdd1406073886a854f0ae44364227866203d40738dd903ea3c0c0368de3003e0f8c14b85b1248205520cac0e7118d06261b78dd481e31b946f840e7922600ee078803b1bd606547f5403b81ce14d414e8ddb123237bc00480f100a200ec6f182a71bd211bc0c48de507c6089c6ee91c9065e378485a901b1bda375423183731609089e48c8def01ce0a9c6f4846f0a6a0a7400480f100a2089c194891f1bbd089e6ed8243062e0b242378605044d0a9e0738535053a376c48c8def001203c402885011bca11e448e8ddd062e090c15380d30c0b406c10582071baa37846eb899f06e6242c31285b10cd50a9e07383350652246c6f0418981e20a9c6ea81891fd50a9e0788feb1bb6039c48e8ddd08f214d414e89191bde00240b4891f1bbe40e41948dd7040e238a01dc4f701ce14d46ed89191bde00ec0c48dd506e21b543028de90a02379423c908d123e1e4c6ef8bff054e216a302c9191bde00ec36a8ddb031237541b880e701e211bc3b9887117fd00ee01d871681cf24646f78ddb1be216dc18f8535053a18144958deb057e377c36a860b0fae3e343c38b150502039c6f086770c4a1e6a495c195205d181648c8def0a6a19c415f8dde8a6b376c29a8df10c0a1f6e78a8dde8c0b24646f785b7063e0a8c33892a31bd6459c0c48dd50daa0dc414287490fb6182a29acddb0a6a377c3028de508f2247e48c8def001203c4028891f10fe034a302c9191bde0a8c9518deb062214042dc8de91e06378c8b381891baa0dc458445359bb624ac1b48051123237bc004832901e20d5c7a8868905ee37a43028de508f224748b488e3203637746f082071baa090c29a492b80a224646f78009065203c44c88dd506ae3d4434482f71bd218146f28479123a45a44718ddd1bc2) (ReplayFast.packedGroup 6 0x3fc015803b05ea377418c8de107ae400c1b490b31ba91a46332834d052d18161868343095619ac2a9c5d7162d0d0e1868023004e00ac01d8ddb063e0c4418b8df11bbe3774302855305de0d0c33345539bb60c5c6ee831d1bc21a441d880270046007418f8df1005618dc2a98ded09564c0c27381108aa7376c18b8ddd063e37c431c8de7063a378434883b11bae0e8c1888ddf004e181401191691bb2154c6f480b3015e03fc2b5851d23de1cbc3dd85548d23376c01d831d1bc20c5c86f8ddc8c0b376c18e8de1061a00ec1e9831f1be211d46f384791bca0f9c23d8ded062e37741888ddf063a378405980ff07460ec46eb851d23de1cbc3c784190c4a49da2a9c31f1be200ec23788d28a5311d431a916e8a43159c22d8049193a426c93e8c95090a154c37e43bb8b6e0c7c15482810e921e7444a42418c523772012c0251baa13843658f28804b116c07085b1009600941208ddb0496174c6ee8def00f20c6c33787190f8a1ee43ca86530c4a18a46f38471084a10b42414241804a090403c82471bb9090618f804b08b603841208faf0e860dc414340258052009410181f5040237b46ec8de108ee45a21a2c45b08ca11846f48de51bce020c3fd42cb86323772009c20100960384381877b0016004c3e2831d0626376c6ef87171ae20b2c8c6430987b603dc6ec42cb8b62177c2018de4858b038402e42a78402012c0708001000e000c0a787271f3246343c285b1080637942ef8df10457116c1908fae844b013403c80e1054a0db47bb87431d8a23546f682011baa085e45a806284230c8c115420d85421a42105c3291f7d08260738d711bb60a9432383ff0bce376c2d880e71ae211940c18207840e2c5439f8de11bba0c9c11542078e923e343c287030812001c03041f183163bd20c6c2c50572179a076c31b01d9057e0aa80e71bb240b40af8ddf031a1d7448d418d81ea41a415a8de51be2377c1788dda82bf01446f7800901ce376483b860482ab11dc0738dd900a200ec8c284d109ca37ac6ea81551bb6177c2e98df11bde00240c6815f1bd203d43f988ea82bf116c0af418d80760c3418a820682bf07d402580e10ada19bc184848482ab11dc26e81550ba237ba0aac1f102aa37a423b80e71bb200ec004815f031a0c34188820791c6377a0c6d1850b6213946ea81f5031a378407083c5068a37741128dd683e305546f480e71bb213946ea81f5230a16c4059845b1be249646f7815f06e2248a0c6c37324ce2c4a0afc2a30fb505560738dd908ee13946ea81f5230a16c4028803b01ea057c6f892590eba37bc6f0800906e6034c0aa832f0e4a37740bacf7f23cd057e0738dd91baa07d447688f880e349646f7403b82ea37a401d84591bda08646f0820d118d00ee01d8dd900e235c41ef87da80e300ec6ec81751bd203840388ddb02be01dc000800b1bae083c1088dd51bc205b47c1909c82bf05d46f480e1031a01c46ed81f102be37bc15482a7100d065603187030e3a41720afc15f1bca033c0ca8df10b9a3c120cac1751bd203840af8de500e2376c02681f112560c7c7d787051f4601746f1802f000616b41fe90f70efe039626c8dd4807705d46f480e100e2376c0f8803b0412082c6b88dd526163782070c0e101ca0b2a0c6c5b102be26e46f2415f80e2376c0ca8dd5042a378418e81751bd208246ec80e502be35c422b81bf0b7a06346f841bf854a1bda0c6c1751bd206546ea82091bb203941078dd700ee07c40388ddb009a08546f0831d042e37b4294866d019e03340c0c5b10cd1057e0ca8dd502be06340df415f82ea37a40ca8dd50412376410b8ded0ad616240c0815f13a506066f58195030237520dfc0bb1fd506560ba8de9037e37640728457032a37841088dd7040e05bc1a2420780e2376c1888ddf02ea37a40df8dd908ae03941fc82ac832b05d46f481bf1bb2115c07283f9032906fe0ba8de908ae01c46ed803b040e082c6b88dd71bc2038440a4175837e377c0ba82ad9e2a35c20cac1951ae106fe0ba81b18a0235c20bac0711bb605d46f08215042206fc6ea8dd703623cbc82e41b1836237bc0ba8de1043237b4108820b1bb203741dd8de50a42375c03b80711bb601340f882ad016914862338487a4b237c2156c0711bb6033418b831105590eee0ba8de10422375c03b820b1bb2037410c8ded042a37540df81b11bde01c46ed81f1019a118c4ca91711bbe0c5c1158ddc82eb05d46ea8209118d05d649580711bb60dcc18e81f1077605d46ec80dd1e790eee0388ddb0e4a3dfc15280711bb60dcc0d88def03e203342f58f7701be0ab66ee8ddf04570c0c39e41b180e2376c15481b101ba37641048207041637546eb8de106e624ac0ba8fdd1e5e00143838060836308ac0388ddb055207c40d88de50b7222a4153c31d1bc206fc11382a6836324ac0d841bf841608546ec816d1ba906c60d88de700f608ac0388ddb05520eec6f680630e061c1438e8ec5054e37820d8c0711bb60aa41dd85ef019e03347938f350b6206c46f1803300be1c0c7c6873f1bba0ab479d916f095206fc8c082f4855b166431c85e483633c9c21f86db20b638f42cc81b0845701c46ed82a9055a37c405583bb1bda118c6f2822b0e06117c6f3806300be24b401780331bc610fc80086da877701c46ed81f1042e08641068dd50776)) (q (ReplayFast.packedGroup 6 0x38c6f2847708e211e46f685371bce37c40ff851d0c521c6438d8f790bae3dfc3c785b715ee3ddc1f28def04ca186c5e0838b1a65038e0c68ddb01be0b2c6ee8453009a042c6eb807702ba038c104cdf108f611d46f68de703fe3ebc7d686fe81c7090c229810b1bae05748fe85bd0e920f143c281ff0c6a37b41f384731bcd037e0c68ddb0216375c086803b01c20d0c6f48df108d611b42348de51bda14dc6f385bd0a3a0ab40718d7101be03746ef8dd903e237ac1048c9281c7375c0708de908d2379c2368ded0a3a11ac6f880e3205a179a071c0e71bb2038c6ef8ddb01c237a42358de50b7a0afc57a42cb88a606346ed810b1bae057416581ff03e637b46ec847b08ee039c6f88de51ae216f40df42cb88a602fc0c68ddb009a042c6eb807702ba02d438c8faf0e361cb47bf87b91f5a1e3c1658df10b8611c46f285bd0c6a00548fe829d1156377c32f86250ca619b41ab465f80560c0c177463588a610222e1c10b1bae01dc0ae8453031a376c02680b50e5a1c6c3c782cb1be23ebc7d680ff0056379c2eb82f5074647bc2e145d79bce37c4229807702ba013438d878f1f5e3eb431290ef07ca14742e1cded08ee45d46f243f587ce10221f2c453003a106420b83e5085a0fec6f142cb88a603fc015847908f611d46f28ded1bce14748f783e705950c360c68ddb009a042c6eb807702ba03fc01583bd03fa0c341a185d70e5a0fd4229847908f611d438d8de51bda379c3c7851d23de0f9c1d285c308310fd62eb872d061a0d0c0858dd703fa0ef40c68ddb00ee04340ae802700560fd42d885d50b8a37946f782a30cbe37748ff86350c4a18e46f68de708c61474399465f83fa057407f8243074a0f1439f81af08ba1d0428b8de71f2a10ac31282dc854700ec15182a91bbe238c6b84635a3fe18dc31a43f5861a1a241a1810b1bae06346ed810d004e008c01d80d30cbe19ac026862509ce1abc31b83f48d130c341a1810b1bae01dc0ae81fd031a376c026810d004e008c01d80d30cbe1c6c3c785d70e5a0ef407f802b1bda1a246f3851d23de0e946ee91ff0c6e1894357841907ce13a46f246899bae1a24388c53108551a2602686250c720fd61fa8ddc8cbf197c6f6846308be37946f385298a52147a32fc4e51bca115c6f4865f08ba379a32fc669091e477c31ac4e70d5d175e18683430216375c0fe818d1bb6013403b810d02ba02d42eb8ded0c6a115c32ac4e51bc918d6086830d0216375c0fe807702ba06346ed804d068602d401380230076114c06985d71bda37a48a890130d11175e2318de50baa42321a1c023004e00ec06a80e101a611bc6f4430d8046009c01d8df106860354070830d01a5170e31291ff1bb90d0e6f8810b1bae07f40c68ddb009a01dc0ae831b0e323ebc7bf8fad0ffa37942de8409002a3e5a156c8ab054a0ab46ef431b8216119c2328ded1e7e37920c6c03b031a05641bb8de106360a3c1ec83db1bbe41ec6ec431b831a0ddc6f083d9231a377a18cd15101f61eaa186cde908da172a15cc465053a0af46b8884105761bec2da8dee831b0434015829b031a3794113c5d90bc21aba0c6c10d00560a6c2a98df10b620a540858dd702ba089c0c68d71061a0ae40ff8ded08da37a47b98840861b119407f802b01c2037c6f48ddf08d211b415d8de71bda37bc1f3851d0812229c3be8ddd0e561e248f782cb88320e8c47e42b98aa606346b88df108ca0a742d880770df506361ff80e7031a1eaa113c10d00560a6c2a98df1052a008c013803b01a6089c6b882bd01ea37a2113c027004600ec06980d5021a00ac14d85531be2119414a829d0b62042c6eb807702ba1bec01380230076034c0ff81f31bda37648a88e7910810576015830d06860c6c6f8815d0536089c6ea810d0aa5089e013830d004600ec165831b1be200ac1a1815d0536197c06985cf1bde195414a80af01fe089c15c8d7102e6054215cc0e7057203d40338dd91bbe37a40b7867513b5089e186802b0686057414d8295053a16c418c8de5016602a43938f2f0f0a1c1c204800700be1d346b8415d863637c41a1815d0bae260a0aec369068602bc054830d01fe00ac14b829d231a377c1898de106ee37540ae8173044e053a18dc3191bca0b2c1a180b301520c34015864706420c546f08ddf0636379c1f38f7306ee3754857829705720aec6b88def02e616d4470431b86423784186803b06360f5218cc2cb06860c646f386051be20c842e18de08c0b00ac04586351305170e013830d004600ec18c8de708e2034c4d983191bce0c6e165831b1bba18ec4c143198686170c18c8de106ee18143888df106360c546ee8dc11bbd1c466ea84ab02ee044218cc2cb06420c646f88ddd0c6e260a37ec3b11bad1b6e011802701ea4052302c34306ce103c3028df10bbe4232302c2cb003a00ac323831b21de377417382788b87103c1658343061a00ac14d808b215d0b2e1a182cb1be20c6c18a8ddd1bbe0c0c7a3437d86fa055a165c343061a03fc015860508f211ec23a8de51bda379c36d829b06d20b2c6ea86a706fb3cc437f42cb80560d0c18686db0536042c086837d06ee37842e182ca8db7181423c8de508ea379c1f3847b1bda0d0c05980ff0b6210243be872b0db60e8c8f78553021e375a36dc6050b6211d46f3847b1bda11e46f28343061a) (q (ReplayFast.packedGroup 6 0x80c06f8dd702ba03fc01d832906860bd43bf8fb9067605a41b483731bb2378407b83cd036e08d217ac0df1bae00ac03c807b1bba0bd46f3433b8636377c1948343009a3754101815d01fe0e9218dc04d1baa080c0ae80ff06de0c6c6b880e71bb20e2c6f8833b074b05bc3bf433b805601e403d8ddd1bce0cec31c8afc87170dbc0268dd5040604346f2815d06f716f445588a88677037c6eb83b112350c6e1b7831a85eb11d431c82f5038210aa18dc04d1baa05741018f3c82ab04346f2804d1baa03fc01180270076035407080d31bd211b42348ded2166379a086c155021a376c2f085d926010c3602683711ba904360268dd506e20432146c2a51bb50a1e0268dd50046009c01d828682ab05547824287a0ee03ec6f08fff06e6376a114c66d0ce6419c6f842138066038417c84831bce10b48f44189876237720aac10d06d201346ea802b01a20a6c1b88dda821b043423b8ded009a3754229820308d637a407080ff02ba11c46f3807b092a05a405f801d00d6084a086c04d1baa057400e803b1e0a16c40868de902aa35c407386db01ea3764036806b03ea0a7414681691246376a0aac1551bbe12ac782804d1baa03fc0c484d11bda080c0ab8f2f02e60dbc2d8815d08860c320c4c1551bbe0dbc78285b109563cd4026815d09de45541148f2f0e0e110c6ed85d3147a37ba0aac10d1bd23c1401180270076062407d87fb041640140f0410d9e0a16c40268dd502ba038418d8ded09a237ac0aa8d71067608a48aa8ddf0e4a3cbc0868f7f0e0e376c02e8005050d0556073815502e2376219dc31b1bda1344026815d04521c9479791551efe1c1c17882cb1bb50c6e0708f050b6212ac0268dd502ba03fc10184591f7215fc186c2271bb50bc61b78a3d05ab1db46f7410d804e00ac01d8189064a3ffc3fd8345021a37a2142c28500bd0b2e150820d050b001413f4229809a375407f84d122aa054a104c2a911063c3a0c4c04d1baa03fc0c48325064e0c8c6ed8de11bba3c142d891e503fb1c8c8f34189809a37540ae80ff0046009c01d80d311c6035407b8d711bb205b40fa814f092a3cbc000870700b9043622a8df11bce177c3028690821701340c440e388ee11c46f6851d1bcd037e0d1804d045102d614d836923d901360ae80ff021604346eb8077016a037c0718df106520cd419783331bbe37846ee8ddb06de0e9402681fd1bca13946f685291bce47bc22f8f8883fb02d40718df10652377c1998ddb053e0cd46f0832f1bba41f405a80e31be20ccc6ed804d0216375c19a8de1065e37741d282430652377c1b780df01a201dc0ae80ff0e821d0c7ca872b1f5e0b740d7845d0c4a07f2071c0b501c6377c1938323064a37846ee8ddb04121d0414285b106da479a142c2090e8202d40718ddf064a376c1938de1064637741428de506da203a142c0b501a21032104c10b1bae02d40718ddf064e37841918ddd074a0c946ed824301be03440ae80ff1f2a1cac16e81af0c4a18a40fec5170856379a071c0b501c6376c198879681c702d405e801d01c60a74150886c81c70dbc06f80b501a2042c6eb807702ba038c6f6846703fa35c41048de520d60dbc1e28ddd065a495c6f0420991420bc46f441fd81be01340858dd700ee05747d78fad0e323dfc0fe8de50b7a22920fec0df0216375c03b815d016a03440c6d06b100d038e07184650ca9038e026836f01be02d40858dd700ee057438c8f7f01c6378406f810b1bae01dc2728de50b7a495a071c32d1bba090c8fe865481bf02d406880bd0216375c0ae8023004e029c0ff81f303fa37b46ec8de11e46039c8b483311be235c46ef8ddb054213945818de4816b042c6eb82cb1bca02d40ff889a816b009c011803b01be034c05a8dd922a20a146f885351bbe19cc22d80e301aa0c346f0818d1bb6042c6eb807704120cea05ac2851be20c6c05a42098596379406f906a816b042c6eb81f301be0b2c6f2906b031a376c026810b1bae01dc0ae8027004600ec06f80d301aa02d439682cb1bca08246f380e3061a378408680ff1e1e0f141b48ddd07ae0e8c0d78517085618ec28f42cb850a37c40718027004600ec06f80d301aa06346ed810b1bae05742de8465059637640f988a885970354156c0e7160635c2104c2851be2118401380230076037c06980d5061a37840c68ddb009a042c6eb807702ba03fc1048de502c63cfc1eb8ded074607fc7c491ee84130a146f8818d1bb616f4104428580760c346f0810b021a0a1415686af02c60b52156c03b061a37841bd83d4850b038c01380230076037c06980d5061a37840c68ddb021a042c0ae89eb0cce16c42ea866d1bca08246f38711084a10b424792511bd20da422b8483207e0a12104c0e3004e008c01d80df01a603540c68ddb0216375c0ae845d115207cc6ec80e70dee35c2071c02701be06346ed810d054637bc07185d11bc9038e013803b01be06346ed80e31be222ac6ef88e3057d038e08680df004e06346ed82a31bde17143348683053e377a06fc18d1bb601340858dd700ee057422980df01c60b2c6f282ad04110b2e071829d031a376c06f82cb1bba114c05f804d0216375c03b815d08ee11c423c8ded1bce37c40ff851d0e361e3c40e87eb057f0a946b840e3831a376c06f82cb1bba090c229804d0216375c03b810d02ba) (ReplayFast.packedGroup 6 0xca46f885b70646377439f8f8d0e061d1479783271bc205cc84f800300c1040601d80d501c237a4004836f1bbe082c6f887fb01a63794234914107ce379a07fc325052a0ddc6ea817301fe379414b85b100760f8c01981011be20d14856840901c21e146f4870b00c23f9c1588dee820316c402a803b0b9e37bc080800900d237a2080c0e108ae1e1a07fc325052a0ddc6ea829706d216c402a800f007616ac08182271be237bc38b8345001221546b887fb005a05cc1588de9005e03841628ffb0e121c2c6eb87d90f3a425c30384831bd6168421680ff1bc610bc238852d084503fe26083f681eb118419891790ef616c42e983f51bc903c61e88dd680d303ec105404d9ae202ac05880b300d2037c01d804d0652404a06fc00f0052006c04180091bce37bc22e8de50b9a47ea034c05511fd01366ec8ddf123637646b8804d1bb6114c025814b00d24a1406f92551bce11746f285df09a2414c6f58199221e1bbc3a940df82da02ac00781010fe23cbc38382ab118501a60a58453007615dc050849120ce177c2ee8de508ba379c59184f0809b02ac05880b31e79012e19983351bb648dc6f0400f8076009c011804d1baa04346f280df1bae003c229846508c6117422b8df11bda379c6f4852b08463c0492a8dd90aee02846f5833306520cd40b88ddb1bbe37840af92371ae1003e06f8dd7009a37540ae80ff0046009c01d800f1bda054c0348df105ea11ec069804b1bd2454480f80f51bb2377c6b8816d2489012e0a9800f1bda01a46f882f501e201346ea815d01fe012c6ec81f50749012e0aa815300d237c417a800f1bda03c40858ddb021a37940268dd500960574011802701ce078c6b88ddf20aa055c3c187851efe1c2c165814d00c5055e0868de50216376c013802300d237c40078ded03c6377c0aa80e71ae20b6c2d8804d1baa0574025815301e20bd482a803b08f6034c06f8dd70dfe10046f380150a5608c4211415580d237c40858ddb001e37b40118027053a05546ec80e703c635c41508dde82ab054c0348df105ea003c6f680f1021a37940268dd502ba03fc00e81f507f205dc3bf4069801e37b40a980f101be375c0868de5009a37540ae80ff003a008c013803b02aa377c80f8de902ae0a740ba8dd903ea0fe46b888e301e611cc0348de702d201ec3bf417582ae0a740a9800f1bda008c0aa8ddf0216376c0ae810d1bca16f40138e7901ee11cc351835722e6379c33687830f720c0c120865282af054c0078ded021a37940858ddb0b7a03c40268dd502ba22a40fa82ad1bb105560868de50216376c2de800f1bda054c078804d1baa05740118027115622a40fa8dd901ce42d46b888891bd1054e0858ddb021a37940268dd502ba054c0ab81551be216f43288de1064e0cb46ef8ddd1156073439f8de90e921e148bb88371bce3bec6f1415781a2042c6ed800f1bda04346f2804d1baa03fc05380e106de37a46ef828706520c8c0ab8df11bba1c942de817482ab042c6ed804d1baa057407f8335065e37846ee820106e640320a9c10b1bb6003c6f680df1bae01346ea815d01fe14ac6f3807b02a605546f883351bc208047fc415582a6037c6eb800f1bda14ac6f385170216376c0868de5009a37540ae85bd0ca2205c6f08629065a37720a9c0d1001e37b40268dd501fe029c070836f1bd2377c14383290646055c6f88ddd0e3e1e240aa410b82a616c40268dd50096042c1928ddf06de05741958ddd00f20cc46f082011f5e3eb408684071bc905de0b4806f1ae1054e085832b1bba01e40ae83251bbe0dbc0268dd50662378410080ff02a60e946ec415581be375c0868de50a2e14ac40d8de682a7039c6b8810b064a377c1b7804d1baa0cc46f082010656377403c83331be202f40078ded01be375c0868de502ba03fc0158fb90efe0da40b491550532408c42081b91e0237a2085c00f1bda037c6eb810f009a37540ae80ff005603c40858df10aa60bd414d83691f7208040bb8de08217042c0078ded01e204346f2804d1baa03fc01581551ae207f42d884070f021e14797870b046a0a541b4817302a508d60268dd5053a05cc03141fd82aa35c40868de500560a5c8c6884082ab037c6eb810f021a379401582bd052a0a5c8a385c91bde1c5c4378dde8217003c6f680f1009a37540118027007637a485a846d1bb2034c0fa80f51ae205b40868de502ba1c52078c023004e00ec06a80e101a611b46f4400f83fa376c007836901e20dbc3cd40f181be375c078800f06d200ac0fe8ddb06620a6c08785531f8a377403c8df10b620a540268dd5040604346f2804b02ba03fc011877f0e360ae43c28de91002379c0b782d91bb1003e0fe8ddb01e20cc40268dd5040604346f280df1bae043c0ae80ff00561a9c393878502163ee403c807b001e37746f38409076216c4708829b0c760de4357410b821a3794015836f068605546ef82351be103c60fe8ddb021a37940118027005600ec6f0810b01e20354070836f1bd2377c10583251be2055411ac5b50b6237bc15d829681e3378407f804d1baa042c3538f9903fa376c101804b02ba3ee446a8ddd06560bd407841fd861a0c6c6ef810d1bca08d46f885bd03fa01346ea820302ba03fc0aa857f1f7107f60268dd501fe0c8c1938ddd1bc20dcc0fe86a6846b0c6c6ef804d1baa)))) (q (q (ReplayFast.packedGroup 6 0x3e547c6870301ce017c06e8de900d2015c0028def02ee35c401d840f08aa08946f0832701a6223c2e385cd0c8a37c4314889081cf090c02f8ddf00d2034423884791bce37c437c80ec81c3017c06e8de91bbe01a402b80051bde05dc6b8803b200a040c93284710cda378c6f3803305f1017e6ef800500bd03766ef80051bde0b0401d80051bde01a423580dd1bb6015c8028ddd04861a3c0308df1004a0d5c1a8832705ee378407087411f2a03b416b8de71bae3c9c6f88b250aa2172a070c177020235c206ec2bb064a174c4e24069800a37bc070868f00d2376c15d893280d337940028def00d2038434780e71bce042c6f183e300c237c407280dc821710fc24b40e79bca001407080611be211946f7868f004a0f9c204877d01ba3e5414e835706a20c8c17b8ddd048603b206ec465088a090c06e40e19bca00940028def02ee35c46f480e108ae039c6f38ff71f5a1e640858ddd030219b4241926522b1042e16480e71bce37946f48069000a37bc01d81bf1bb60aec907810b1ffe191453d8df0837f00940bb8d711fee1e0c7bf8101854a1cfa073cde901ce04020c0c32306060d52080c0690076020c7ff8ddb1bca00940808df103021a546ee418188ae05dc6b880e1062e06fa081c32306a5039e034803b01063ffc6ed8de91bca00146f781771ae21a0c0738df0820305dc6b880e7863e0a940bb8d7101c22c0a072c177057d01a6002805f01a203946f7405f858237ba012c0051bde0b040128ddb0b6200146f7805f1be216f46f280691e0e37a2034c0051bde01a419180e58d1a0d5a054c57b1bb1029e2b390870e5101a607080051bde017c6f880251bb616f46f285b11e4e379c230807b063e05dc6b88ddd048618a478291850d4637b417b864101da14843a88deb23d6039202fc683030100962d8918c800b00142d88069000a002401d85b70b7237c46f28329109500160028909000a01540298117000a01546ed8053251a3752002c1771ae20ac402f8df1001217bc0bb8d71007604040128ddb0bce0c7c002900501a6377408183270e7e37847c6870300c61ff46ea915504020dcc43a8208804b040402f8df1001200ec7ff8453004a37940738de908d211b43b98de71bda3dcc0bb8d7100f605d437d80a9014d039e0bb8d710012003c12291491bc6039c01981cd8f0a1c2c394402588a60c94004800f00761fec23b84711bd237b46f381cd005e009479641cd82ee35c4192800900761fec6f4866f01c21ca417c87090e16378c3ec879d0c0e121424185a10ace10b41fb8deb0982089a080c10100d1060e12682968203017c6f8800902ee35c401d831f000a034c0818f051bca119437b4005863e00240bb8d710076034422980050dee37943fd847708e237a46f68de70cde22041dd81ff040a090c6eb8de11bba0ec46e0400582ee35c4007803b014e0404002878302d23dfc832816680bf002401d832900be034a034d18d1bb5017e01d800900d237a40bb8d7108ea379c23c8de51fee1e1438587831efe3eb403d847b1bda114c07083290306376c0e6817100bd073600788bc8373378c0d8c2452291060e0bb8d7100763b1414190171bc10606194835682ef14043ed40e788ae4122027cde51bb60c4402780e108a622846f8847508f6379c6f6807b07ce039c7d78fad0801039e007803b03f2080c6ec8dd501ce35c437f87830f0a3dfc3858063050a05a40ab40b59bbe09142388de708ee37b423c8df106de003c14d8297053a05d405a81b082eb080c1028906816b01ec18a84530f4200bc7964059a31a13446f5847700aa012401d8ddf09ca178c6ea915505e21c0c382871d02ea02d46eb807f01a6016416a417581c20cc419583331bc237746f8820100f208aa0b8c2b1124e37ba0afd0991bd901666ef85ef00b213dc05e81830daa198c1ec8de106ee0de40ce86dd13b90576150831106de003c01d87050e86018c165816922aa055e1b4816682ab0dbc0a9c8b9090a37bc3398486829b37bc2e68df08297375410086b882170ccc2e789c480c301846f7810b08fa45443d5410b9bbe1a04237803b021621fc0a680d3010237740a58ddb0b9e19a20a6c05100a635c40ce9155108d052e14f8deb10fe0dbc340846f029a3e3438183df1bb2039c0a5414d83021cfa0a5cd71021b060c031410b8d0211bc24d8ddf0b0621aa055c4d31ae101866f7868108de03ec05585b1205a173c2e68d711bb6379424b849b00c216046f54061854a060c0308de3087e379c22e820681bb08446ee406180660f8c01d8183054a4a1c0308dd50e06014c3bd806901be1022055c46f1bde1a0478640a986ee219a002c05300b20dbc6ef80e11bd202ac05480d500760024081820b0ff604046f88de50f0616d47bf87d901ba37ac15886d51216182401780050b420a046ed8245056615f206ec0dd1bb203846f4803b03e1029e48f8dd500120dbc6ef80e11bd200ec02c81030ff6379405580a70152042c6f6901308da01546ed82a30b7223cc47884088217247c6ea800906de377c0708de90076016408187fb1bca02ac0858101080e01542dc8dda82171e043c28f2f0e1648f400188ac820735c41b78ddf06520c941918df11bb637742db82a90e7e1d243c2810322e63792081cd7106de377c1948df1064e37843fe8dd506de377c1928ddb0552) (ReplayFast.packedGroup 6 0x139c84c824d22a20a6c22b8586804b0c240024011a2a20682002c011009e379400284771bda080c0258dd4800b013c6f2805702ee35c400280251bb60a841b7803b00d237848a68ddd015616c439f8f8d0e06017c26c810d1bd5017e0bb8d71000a00946ed82a100be37a401d804f1bca015c0348de1229a377405585b10e7e3e3438180331bc600446ea81fb0406375c6f6807f09ba13440698047011902ae0278f051bc9012e02f8de90096013c6f280251bb600140bb8d7109b213946f58ded0ace05743cc8154802302ac6ee808100be37a4025804f1bca015c00280251bb60c440bb8d7106de012401d80111f5e01ec6f38471229a034c6f0832f035a013c6f2807b124100460558ddd0102017c6f4804f1bca015c002803b00223c148a680d31bc20cbc0d640118e8605dc6b88049000a0dbc02580251bb60c440278de508e2379c03d87130e560a8406880ab1bba00ec0348de107aa437c1b483a3076209fc6eb801101c606ba055c04b009e379400280251bb60c440bb8d7105420dbc024803b04860f148bd85b10ea23c9c8468f051bce37c4068862905ba0f048198de0806700cc394405f8096013c6f28057000a00946ed831102ee35c4150836f007611ac02f80610012034c1978ddd01560f142d88f068157017c0278de500ae11ac01d80610012034c19a80aa80bf013c6f2846b20d6017a06fc1f51bb1017e02f8de71be2013c6f2846b0076015c06f80ab229a377431480251bb6090c0258005062205dc6b882a1001e1cfc3a087491f2a1e243b882dd0ca60e8c3368497085a105c28b81ab01e1037e00280251bb60c441b7805f1bce01ec0bb8d710096013c6f2846b05420632055cde10402081444f405f809e379479385b11be2017c6f0804f1bca012c002836f004a376c18886510ffa375202fc04f1bca11ac02b81771ae200140128ddb054200ec8a68ddd1e4e16c402f873f1bc63e3401987030419012e0278de5009637a406f80e71be21184490404b81c237b400280251bb60c441b781771ae20a84055804b029637840278de500ae116c22a8df11bce020c79140e78076013c6f2805701be37c42308de71f3e114c00280251bb60c441b781771ae20a84055804b029637848a681e081bf03846f68005004a376c188836f02ee35c415080ab0096052c6f0804f1bca015c06f8f2281c300140128ddb06220dbc0bb8d71054202ac025814b1bc2013c6f2805700761164233845f1bd237c46f383351f3d012e0558dd508a6013c6f28057000a05dc6b8803b10ea37c40708ded08b2117c6f48de71f3e3c9c025865d204a3762070c04f09a23792055c04f1bca015c0bb8d71000a00946ed82a1001e00ec055816706d213842728ded08b2119c22f8de91be2379c06f8f9f065e37747bb8f8d0e06083401791d91e0d02ae0278de500ae05dc6b88005004a376c150836f007605a42728ded08b2119c22f8de91be2379c03080df1f3e28f47c3832f0e0637848448ddc809f013c05880aa809f00946ed804f1bd202d4002831102ee35c4150836f0ded02d62de80e0815702ac02980e708ba02d46f340e7809e37a400280251bb60c440bb8d7105420dbc454837b01c316e40308df0816b013c6f4803b1f3e013c6f48005004a376c18881771ae20a841b78b031be2018419785b91bba1cfc3a48f8d0f0a1c0c2028007041902ae00280251bb605dc055404f87fe00140128ddb062205dc6b882a106de00ec444804f08ae37c437b85b10b7237bc05a8ddd01020cbc06980531baa039c41a80e081cf08040768de0816b00946ed81771ae20014150831108ae0dbc37b85b91bde16c44448df107fe013c12180b51bc20cd407380ed1baa422c03f80831bae379c0ff83e71bda13544f5815d0c4a1d3c3c582dd03561062076c2031bda19fc83340e7804a376c03c845702ee35c4002831105420dbc070c04920a902d60128ddb0486115c0bb8d71000a00946ed8311054202d413f87491f1a1c0c1068007212902d6012836d1bb5009601283311bc201a61ec800480bf042c5748864804b015400281771ae200ec0128de91f3e379c0348de50556017a034c0251bd2015401d846b01a600246f785d31e0d017e0128de900aa00ec02f8ded08da034c0048def056e221a02fc45d00f600946f48055000a0dbc0bb8d7100be37bc0308df1062a01a437d85b122f101a60bb8d71001e00ec0ba8205040637846ea80f502ce1c0c7d3405f87ce00141b781771ae200ec00480d308de37c42da867110f645043ec87850c161c2c3ad402580aa001419c81771ae200ec0128def00120abc069805f016a37944378df1048a11ec23a829b1bda379c1b4817500d2375406ec3770f2d01a61be86ff0006073202fcdef00be102c6f2405f8b62114c0bb8d71000a19d41b7803b10de37c423d84751bda379c7fb8fad0f0a1e6438588b9104628f42b28dd902d208f2012c005067205dc6b891f71bca45e42d885cf1be2210418a8673004a0aac1b781771ae21ca401780070066100c6f187830b5a09143af827505ee0d02012c7030ef62122002cddf000a37bc03480251bb6174c8c6402582ee35c415280dd1bd2377c0348057004a05dc6b8803b01c2377439f87411f1a3e5438180e700be379c04180d306520c9c6f88de108b6089202fc0e11bba377c012873f0e82)) (q (ReplayFast.packedGroup 6 0x36000800d1bca02c40038dd5000a035405f80bd016e05dc6b88369002a376c012845b1be200bc07b8dd902da1d1c1518070805f00041b480151bb6009422c8ded001a379405880071baa001406a81771ae2377c150874709a24552012c0071baa00140bb8d711bd2454407d8dd90fde377a00ac00500220c646f44011801a37940bb8d7108b2116c6f68df10bbe0162006c0071baa00140bb845708ca118c6f491511be201346f64003800a091414e80b9016e05dc6b8800f22920aac6f180ff1bbd000600280b9016e05dc6b8800f000600346ed8001053a0aac6ef8245001706c407f8de28003001c6ea81771ae205cc0038dd50002037c00080250e061dec0068ddb0016379400280b9016e003c0d890711bc5002e0029151000e37541018ded02ee35c402c84dd044d0006001800d1bb6000400280d502ee35c4024802f1ee900060038dd5000a035405e81771ae200ec03c8077015a00040058ddd1bae016c1d887030e3a413c0a7400d82ee35c40038dd502e600446ef80e50006001c6ea8005017a05dc6b8803b002a00340fd820303ea375c6f68dd922a20094381870b1f1a1e740198de5111237c4928836907a63ddc0c44033800a001c6ea81f51bb245441018ded03f6375c0728003017202dc0bb8d71001e13740198de3042619d4339814d045100ce023802d09c63ca2012c00501aa05dc0318d70801b03940068004802b001c6ea800501aa05dc6b8807900ee02b46ee8dd724861d1a008c0071baa001406a81771ae203dc6ec81f51e79003606a81771ae201248374003800e375400280d502ee35c40248de1040200446ef80f71bb205b40068ddb06e617ac15480031bdd00360088ddf001a3dca008c00d02ee35c400882a1002a09146ed4011800a03540bb8d710092001c6ea8de1040200447d787430f8a1c0c0128ddb06e60b2a012c025005f00bc1228005017202dc007802c804b001c6ea8de1040205dc6b88049000a03547d28011801a37840038dd5000a02e40bb8d71001e01e403d8001001637746f38247082a378c00a80110e061c740b9909e802b001405e81771ae20a7415082951bb5004600280d502ee35c4007803b0066016c8a880a8801b378400280b9001e00346ed801100f201ec6ee8de70496005420a8de2802b0044005800106d2001c6ea8201000a03540bb8d71002a377c07b8dd902da463c02e40158022002c0038dd50402001400a9151121d00561b480071baa05dc6b880150e3a05cc0a7401582ee35c438182ab006500460038dd5040205dc6b88369004a1c846ef400380221f1424a870300060172008c005000e375406a81771ae201e40058ddd029e49947978de30e0e3e8a006c00704fa0dfa003c00502ee35c400380f71bb205f403480151f1a001400380d5017e02f40bb8d7100960da4367804f1bb6004414e83471eee3774006831f1be23d2c35788e909c23792006c04f1bb600547c6804b06d2004414e8f771bba0014003805f0d9e01a407b8dd901aa05dc6b8804904fe00343e2838103e61bf2008c04f1bb605dc6b882a5002101a60028903000d00460278ddb009605841b480151f1a001400380f71bb203ec6f480d502ee35c40248011107a3ddc3828ddd00be01a46f081f716260c7411585b10f8a37c48f984550c72379a034c161000a001c07b8dd907620d9c0f386ed0de206ca02fc04f1bb600547c6804b06d23ddc6ee8dc1000d013e0258005000e03dc372404b8096013c6ed404b8076003c0b38005000e03dc0bb804b002a1dec002800701ee376407d8de901aa05dc6b8800f08ae45cc37f84071be2379c2d885b91bde2c646ee83170e2a07e40af404f9ee6001a025c1a109b2379200ac005000e03dc6ec80d502ee35c4007803b0e0600546ed918d0d96012c6f584cf049a013c7e9857b00bd013e002800701ee376400a86771bb5012e00281771ae2001c00a8ddb0e0603dc6ec80d5017202dc007817f1f4606e200ac70302ee35c41528011800a001c07b8dd901aa05dc6b8817d00c5001e0038de509ca37b426c8deb02ee35c46ef80111bb6001406a815d0f3200546f484590ace054a00acddf000a03e443540079bbe00446ed831102ee35c4150804b0e061dec7c68007016a0a0400a8404800f013c6f5804b0e061dec37f8de71bbe00446ed831102ee35c400280d505422c0c6f88f8d017a02e4007803b1aba37a422b907105b610046f185bf0b76001c00a83e904fe0da420a82471bba0dac1b688031bc21f8c928848b1bda46fc053404f80961c0c7c6877b1bbe00446ed831102ee35c41508005001e00ec26a8ded08c6013c20080b5002a03f413f818b02ad012e0bb8d711bbe00446ed82a1000a0354007803b00963e9c0b3404b82ee35c46ef80111bb60a8400280d506d2012c10b8dec80970c440bb8d7105420014231804b03f237648a887290596001c84a87488097001406a81771ae2012445480b51bd2415400087288023377c008803b001e03740b340119bbe001406a80bd017202dc0bb8d71001e05840258de509b2138427484e51bd609348f88ded0536022c14e85d31be200b46f78467005e19c40538010809705840b4800501aa02f40bb8d7100961c0c122829500bf0a74031404b8ef605840258ded000a02f43eb804f88c61dec203404b800a02f40bb800f09be) (q (ReplayFast.packedGroup 6 0x14c137422d80a608b214ec05314190a6e02983068533014c56940a180a6028214ac05320a10a360298824850f014c77c40d380a6034a142c399254d0a0e1cb8b9085030fb44e6427f8a76151c63a427d8a92151c52d427b8a921504530424d872e2e32125c12d226103e607c88da84870e5c1ca898680bb14ec02e406d80da21f2120cc430bfa312211ac7570f9a3b542d282c90b1618fa118c39117c908ae1d089da84532ff42fe8bfe844f0e645ca406d80da1f42112c395171d085e1c88bf0842732341828ca8805b014c016421187322e4a107c0cb0d5d078e1cb8b968197014c2ed40c98a0e443a063c0530d2d01d6029813713c9015e43189dd071e2ffa02ac54100e9014e02b805300aa042c32b91d080af015c48a839111ad015e90386ef018e235c0f185ef1222241402b9341105e1c0433c833f110a1854306890880af015c02a86470c9a192c48482d31219031e46b80c9018e0f540f180cb0c36185c2af820f0cd20f0c02a838d111a19347408658841f23941c6889283c7032406383d503c6235c4828389071a22dc132888483c7078c377891083c719b410788d712120f0c2f881e2841f032c064805700aa1b1485141e380aa014c0f18e7e841b486c35690ea841716342f885a284132b9465785f51951081e28586c70e6d08167608eb90c523a5a101c8fb2605008e01182fc83eb19bc33a8eb083cf0b346a987ad1ab501be2858f1e80db1d6417d405180a224fc9378ca680a332d493785ff15c900e60288039048a0ad403681e7016e02f43d4806f0bb2285a037c24500720ad4036806f016e01440768f15056a00e403680bf03ea02f43d4824503ce1b3405d806f206a09c40b082030dde199c18582e721be0e0a101c2b514f907d615a803900da02f43d4805100de02dc12281e703ea172450b420190ee192c43c41ffa446285a0fec6b30d6a342a0fdc6af03f312b401641f783ee30cc1cf8aca83ef0e441c68b0683eb091493d80ed04ed03f6033823301f907ce2ce82e50c7d07c6779827b0701060e0c18f2083cf01b405e829483c70dc471b41e18a96151c52e41db895213ba0e6d17d0a92151c53c41cb96d22dbc3878b6a837310840dc41c99da219c475641bf83b20f3a0dcc5590a6506c6226924f088d06be20f90ae835b26ac5c884fb1719043e0e481c725b6043c06781ab9e0a13d20d0c7690f5e0eac3528ee28067048c0194195805a16748e941939e0a18ca0c8c54f015d06362ae851283170b2459241898d5a058c088404f8d9e013a0c1d185244502be0d4853f015d013e278804f0662042a0c0c6cf1efa43fa0bfc5c71e0905de2c28b9a82eb150451d41719aca359c3378d6282db08843fb41699a9213ec68b4157a136155c0ab41679f86153480e410382062a5c10e8a0482bf281c110897e82bb25cc1118a6082af12a489290a509d9055626a90a5224904ce8668b928247048c099802c81cb17c4072415389462c820a7c20f039505362a387ce8297007481d412f825e0d6a098c6cf060104360218f6682171aac1c241038446143a080c3c7262503fe35a8fd081f70f643fc40f98a8e2e2207bc35f20b103d6252892f20ad01061fe8041089903c60788d590c9e356a078c64b0c9a355a077c6cb09e103b63f0813106cd039e359849e81cb163498c874b0b81038e321863d065e19a2070c4c30089037e278810503b503761ae836481ab06ec54d40b987060e141988182816b05840308afe81670d9c0989018816312dc64540af9eb620ac3b487af0a460eaa056c39d071a26f200fc01f00560502055c137024a4972022c04507f902a61688b80814f042401640918ab6162423584f2811b43a47b4408b820e071203dc42910b901e62a78af880ef064c41440718056007413a406f807201ba034c7e51a49018e87f826902c600b202fc1610a1221c4147829100be018602180390339017e01681210af901762a48a5e80b72cb44f7405980b238bc0b98d9e80b305f40b78d8e809f1aac1c1404d9abe4442025c055036101264ef85b28077128c26240338a0e43da017c0890a9612fa012c41f0c8500565a485490a8a340a009c4b9188e340a008c447089e03bc04f400f8d520e02006c6490b220642005c3c31375001e2208bd8800b458c8b2926b1969000e330866908ea190a000c00106d200546ed8f73000600446ef4001802a376c0038dd502ee35c40068dd902da000400280d5001e002c6ef80fd062a0c3c1898df11bba3784030824b147a009438190371bad002e00a8ddb000a02e405b81771ae2003c0098de1048a0acc0054013800a03ec6f480151bb6000c0038dd502ee35c40068dd902da000405980af01aa0c841538df100b61c0c009921e804b45b4048913c802b0034000800f063a0c5c6f08ddd002a375c0f7916c802b001c6ea8005000605dc6b8800d1bb205b406a8194800705dc6b8828d000205dc6b880031bc20c4c1908ddf02e237c2006c001000a03dc6ef83110626376c6f080030002001407b800d1bbd0046000800d862637841878ddd062a37c41888ddb016602bc0038dd5000a035405b81771ae2003c0b988c312021c0a000c0071baa001406a81771ae20004058800d00224542006cdd9002a377c006800507ba26cc6f04015800202c40038dd5000a03540bb8d7101f637a4008c01111fd) (ReplayFast.packedGroup 6 0xbe4029420380a20b9436786d1012600242f782f107e60bdc12a8871005a0a2c87984ab05f220b410c82f5055a11ec4f5859504050ab600485ef0d260d34156834908e606c217ccf271e0e15841a6834903610bde17287de85e3058436782e500a21b4400485ef0b5e41fc35682f110e20e0c14582b30ac220b410c82f50d2611ec4f542f5891e122406942f180a217bc2d7824913f20b960288a3f0b261b3400485ef1482260c025817707090b667a78610859f151c53940ed882222ea028c0510de603b2166ccdb1a950b2e39882b59e9e260a076c2b501da0b2c7ab821081db0b2c64d80ed056b0b2c15f40ed81da0b2c15a86b1001221c48798c8505120ef42a0839917260d9c1318121055e460c0658ca48297280427c89ec81db0b2c0a582b500120e645e8825301da18b2165c14b0be60b2c1d089d68597052c2f982b500120e645ca82bd84a603b215dc54b197504ee254813a856b052c158c2b105962b7214ac6d90c810a361e483cb01a50a1635684c7042f04f410b427d8b361ab409184c680830104223414b84fa052c0048285052203b413d4285829621c413d427d8296249213dc39f0742261a120c6ad0bb213d2118c07506cd087e58f84c6829710e40a541ff82a6140c1fd909082ef1ab427085e88297052c93a41758a9205d2028c6d1000a1b440288399051e1b340ff86d1001206bc0bb41ff8da2001436786d10012087c02889d5051e06bc0ff42298aae2c4210fc43900a1085e094802c83cf152429d8a8a83c30e8450741db852a0d9a0a5c25d00121b3414783850296031a0d7c36725ea031a0d3ca570a922a4a0d0c28d06cd06461b3825304c609740538191055602ac2cc81290242062a0c8c0a7256d062e1318f4106ce05460838140820309ec0808a5c815f0e445fb8229015e05441428f5700ad05465228bfd0d7623643588bf10a9237cc1cc881f073e0aec5b887cd158a0d9c13182530242029c15592a117f1025e1e380970a9e06a40d0882a804b03245ff8ca9004a32840578c4b14d6151435983c70d86069440c8fb502a23262064c391004a015c10f8285015e05ec5f28a45057a2fd41cf8191158a2fcc0c581350191062e5fa819117e6088435d86b113fe0d642a6818b095243ac297840f04ba2fec2c782cf164d062e5f886b117de0fb4868881f066e059e3e684b2804b1bcc012410184f6151464140f78aae076a057c0890509009601280af19522ffc62586b3020229ac0b38c99031620642a28ca1050a03dc02b418b878e3b743b38f630a9a062c4d1410182020a120d2c54f2421062e0d19260815f02bc1424167835214fc16640af872202ba07bc135237502be0808231004a2fdc114817b01ee13dc057813500ad02be522910f17e602bc2a78e3d17e903de5fe86bb148a0bd46f9854b01ed04064678025804a0a1207bd2e126263dbc32382f6804b039c07b8025196a2ffc6258c8d0d860f1c0b3876f0201059e41986e10dd22e1489185470c8e32bc65981af18fd04061e386c31f86068c080854115de3282080c8e71f6900960128b2f056a03dc12086bb0202484c2a482f101ce0f1c40c8fb502a31d9c0b3410185e20f1c00280e7194e298c17c854910561ba4891864703ce20643b3818b1d6d009610b80f7056a009408084f701ce07840a88157262d05461e386bb02a21dbc41986e10dd22e14891827d0a92191c53281af14cd05461e3835f09fa13e435d85171f863adc0d182d90a922b0459481a5034e3ed43b284670c9a0e4c2aa87b71f321d0c0a8873f06e90b665778a6083c313dc0ab89fe820313dc0ab865a804b039c16c86bb1c9e202c40487691dba0b945f88c8b078e3adc08091230fd20b246438c8903c216640128c7285cb393c40582e505f62b0453442fb878e3dbc3238e4f10123b7440586bb0202448c5d58ac114ca299c0d7827c85f332145608a6285cb2b0452242d9987e294c2a48baa856b0b9407b82b5072213dc4ff82d905750ad607b817b043e0ad435d92e11ede4c4c32382f901f2085a17cc39105ef2fec5fc81af17dd0b66117812d0aae426c0f78b390b110b3640c87671f850aee5f884fd137903de0bd808901ee0b94044817b01ee039c17b821f0da60e4402e817b17e22ff45f28bf3148a0aec25081a9105620645c286e922463d4c3b382cd0c8e2fec29383ad0b32477202ec05d05b2297215dc2bb047d0bde0bd808905ee03de0738c8d17fe312c64c8a6b00ba03da17bc39105eb0aec5d542f184522fda172c21f072208a216ec22f03d2053c0cd42db873e0e4456242d98a9214fc64040899ec2015a026c2210112013216bc6b321710b561ce83951355090e1218ab1073a26aa169c39517250b366228fc317f10b2e2fd8ca2858b04f409484a305550b0665482bf8742275215eca450a8a2fd215dca450a7e2fca142c28513c50ae615c8389072e26f215ccb71071e26aa15ac39117f909061208c4a856318042f98ade83ff0e6c5c9405380a607fa0fdc05303f507e602981f8855f014c50b420380a6080a019c053006506560298194821b014c086412380a6048a076c05301d90ab6029886880bf014c02f406380a6018a053c053014d0aae02988ae8157014c05542a980a64762153c05322910a9602990da8063014c01842a380a64c0a150c0530fc10a7e029885684df))))) (q (q (q (ReplayFast.packedGroup 6 0x25da1a9c413055d0d360fb8f2d0cd10d1635986b51a110ce619c8345254228421a2c339254234a469e88611a150d0e50a8d1109f6350a0b4c16914350d0668492271a4d0cee6ac8d351a921b040d2431187da345a120c24106210ce669792271a210cde5b78d5b18e2352461e8ebf1a2d0cd66528cab0e1e32c2198c25704610cbe6268c0719ba3afc5a3432b8902320a18fcb67063e34ea194cc2318be34e48d48b5e863f30c46848d511d7e31a2015c6ad0056032c28a815a83230be40cc8190850f2ff41438bee829b273c4ea814d13990c662cc8311958600b2187c42f086a38720c3c599030d0c0665a8c7f08fe328217ec9db139a11fc4e942dd82de38ea143c47f17e9080698692e683a30744100427f93ae276c0c789d4815f02bc4ee424b93922ca44de4003800618fa0fbc63f0c82020c06541a9993e06a453441efa38221f20e4c1c91da63abc3398ece83d32fe42f88bf683cf0b445ab41dd8a9214ec54841a998922ff404b8c9683330d9c0218f18832317641c2418f9e564a8207bc6cf0a12058407b414f89ee08a413f412d99ee14fc54240c983ba149205ec0bd147214ec51b40bd8a9214fc5d640a398b214ec628403b83ce33c429f8a7e800f001c1c88bfa806b0f6433c400783d200ec1c888630146143418f8509000e303c18085470a92155c84d8c07149e1e94117812d088207ba003c03b0a1a028c4318391063e0324003832b0de6426c2078035017a15245288a29067a471425a87b4817b218c1c8803b0146143418f8007073e0cac8d182bd158d00d619591a30341001e284822f025a07bc05e80350232001c16e40bd845e142412580bd0aae426c5ec8588817b24d417e40a38a1a0e4436886b1031e07dc1028c2d0b22193c42f918305920ef41d984d680f706a4579403b8722218c3688199014602f401d81911ec201ea05ec39110c61b4428680bd1eae27fa05ec50d01460e44064814f065212ec35e80bd0a8230941cf8205159102f61cf8286814706641c888630da2143405e80a313fe0cc2143c391158e081435f4199833207a6187850c83330e4443180bd06323d6418840bd8a1a1ac4402880d029e063c1c880c90da207dc05e820523aa30b20c7c0c90f61053e4318f570a1902f65ed8c0e8147063c09a8286807f01f405b80c301b100d6284822f025a07bc0f480350332001c0a7803f014602f44d984ea800f142484d8557000e1e92125c22f04950c9619288c50a763462143c3ef050e132218bc3b9117e022a186c56f07650b6665d847f19f5049e09c812705490ac616c8140842b1b7c10a42418d520902104c2b1041107f635881fc80f314e403c430797c625e41118a92842b4b1c51d420584ca06bc10a86f3060e08141868f61062d0c36064830d17550c1e7ab8204850b128c71e8153060d081610286f3042908161428205065e0c5a142c6d1040a1d4c1984205850a233c1024333816e030411e8020860f04a41554285866213dc1838abb0509085605781af842a2aec0d742158d9a0a3c1c08385042a0f4c06181af8d9a0a3c0d740af8da202ba198c0c917550cbe5d081da86570cac2a4853b14950cae605853f14910ca6607854118450c9e1e092e0864b231467d4305884e0c142a58cd4840b0e441d089710a8a27020fac3c1040907260fa81c880570a8401580c683bb14ec0ee431f826a38f2167c2cf0a82152454a42cf99fa1514540408f863e023c167432386462a0c2a38a74864715242a58cbe86130c24660854b15090c568868cbb0a7a33c2180c301181d0aee18a82ba864331446078d0724662d3a15dc2bb14fd0c7e0478a80863b01441c883a11385052e301814a863705241b34319863230142a38c0c8633150c2a08c0080f7184c2a0807a8433086410a84f286230c442a2854b18090c5e1c88191832230342a28a48862b15242a38a7080e30d9c03886868623291c2a18a4c860b109c54b427980c209e20d3ca57034e33ea064c305062203241c8805117ee17cc5fc4287894e0a1a142c1870b360a12189c21706cd032618280c906230144187c26505b50c363688992861315242a38a7685fb302c29e8c008323152446f40c9860a0bf402886d10012064406443078da20322182c0510a190c0629d8c1885fb014416d42fb848a0a5a17cc611028105d60ba8a370a8a2eba178c4ab02b50a9e61082f10fd908a684d905b04510a4e5958d0109fe27ca0c1c0090bde042e83f829304aa0a9a028c10b00a209940c182f9037a17dc11342f98b26260c00482f784aa099c01642f18a9a26a20eec5471999042e0c1810b0da249e457185fb1959042e028810b030609ac1cc8c0882170144085859300120a6a085c0510b261b342f7810b24060a44371410b8d1601442c9800903ba451c02584e102150776028859303b90b968a28aea83071bcc0c142938b2a260a05cc1630171080e366865d052617920c1c051040609940c1927482b71b3c0ad42ad92f608741108a0283070b948c4805104060994368805105ca060c04981610d7601442f786b1073228cc5c58b9521f2165444b8b97077a193c5a9838684070b9417b820283070144156818304ca49d2156c18305ca080e1d089870bf6275a091c5970245060e02881830077141c01d418380a20b940b086d1012600242f78203030616bc1f987df04aa) (ReplayFast.packedGroup 6 0x21c401c88f5051200b201cc1210071002e02c84f7000e002c55d836704a6098c1a980a702b6032a034c3d90f19002e02c800700a201a4129826306a6162c079800b050e076c11d80d70529002e079800700a20164034825304c60d4c35684f702ba06340e3800b04360622079c24f00b201a427b815705261efc02d80f30295086e084815a82bb1ac424e82930f7e016c096c64d069501a6131836702420af404080830186031483a81f6807305640cb803903390166102806906ce2aec0ae805880d301640038253025a233c0288f5706ce01a410d421d8016474a034c6bb0dae202476e88110e02202c3e481e10fa601a410b421b80a208620f0c62d05020782096c0590147074c057406990e614fc49d4059800e06bc096825300b22aec1184059800e04b47b08051175609fc10d82870466028c72783c1043a016429d8068850f094c726823085030ebc326894f166508764048edd10221c0410e8d0884ff04b4127c367024a092e8d180c684671aec36b84bb10161f243e98d2b0a76343210dc219035218bc18a4219926237cc106c6bd0c5906a68e6853b0a8e3322096c007025a06a41478199022d06a6096800700a206a41b3873104a6042408383b515360ef410c90f5041908661ab8baa835304b40038051035208365d5816987420d52096c1690259079635e84ba825b08140d4800700a2083424e8a5503ca04b419e8e4f0782204440988270e021ddc2a68ed907c211f410d85090b11083611980068353001c02886bb0dae202476e823303520c2410c8d0f18aa0f0490a916b0a9a191c10681848433152453441a98d761b5c4048edd10221c04127854904320ebc1e09215043a06a404742198432092c629424f8d761b5c4048edd10221c041278327075e0f0490a808f153e06a60d48f6e849f086452c824b8c9a253a119c051175508760c2894f16620ebc5a84219945615245984201a1e621c41458a3510624492096c12d0a9214ec54741e583ca152429f8b4a83cf29b43f441e5945a14ec51741dd9576085a0ecc21d04462a620e7cd5319c2353c5768d2883930c5c127808b9536033404541bf9302151450440cd819a0bbc45f40e3a3c6107c07141a98a9a191c1064057939e0a044ea404983fa015c024400b8b3a002a0a6d1cf2442284a005c0cb001602040fb4089829a2762003c00703521bc404441b59a2e14ec69a41ab9576076a0d4c16f000d067e1ef867a831734540f38c56830b4c1c987417d8a8232120b9c2cd1a9635343c88d3682df076c0b3c3bf174102ee40f82f302ce2322005c661019618dc05d4007800e002c0b4cabb0579019e0338233033d00be63c8b41005e29920afc5a91aa903ce19e878c8017097400540df994a310c59f80a9194d027e0ee8cf90a7e2a1a005c2650015025e6358d55075e353a03bc7b10b522df4644400b80160a1c3778007012e0a1c13280df00ee29b41e78aa50d3e027c3778793092619840bd815f063e03cc19486e10ede0c84197847f04023af20afc66107ee29b4359881f0fc6080419a8e051d6a18ac3d88433016217c463c40f38d6a0b646b540df850e001c04f86ef0f26094c13182a10102009c05dc0c30699027e143850b000d025e13182531afe0a8203bcf57000d01ce0e980c680b30c747b7405780b6052c3878292809300541a1841b02d100de2a08974804b163414a4007800e1bc402b400b8de20092003c239000e02dc55d88f51fd6002c0398185018a030411c8563006e037c02c83c1232e23ba01bc84310a2211441d8097109d002e0c2807d00fe05ac00581cf1075001e12e8049015e062c0578049006e0d9c1e7823900ee3fac41480f30586001c377875303c9001e0039145013e1b1c36e409f8ea6072419b4077879e001c04f86ef0ea602ec005807681770f3c11c86991b8e05f472f409f833209940af40778ea600544d389cb138e28646b683a8806f0d9c05780550092145413286c7079e08e40b78feb205600dc03b80f3017645140a0831b058600e417c80450b163d3c2f38451036a134453681730d66207c0bd81a9013e1f341af85a704420caa0b9c3cf04720c1c18f84d706b6398a0b7c0af04ca0154024819902bf0f3c11c817b0202039c06f824b13b6192c4ec415d84a6085a024c25d0091037e06f817d02de361a06fce2b02e6366a04fc23902b9012602486ef015e012413183670282041c02a826304ca094c18c821880ab1bbc28a404984c601541b380af0282041c0cc826504a60ff404f80490f26037c0df83b481bf1e4c13181410212034436380de8093094c1328263015e0ff402a83670332027c0a081070472057c0ec80bb1fd601220afc0af0ea6094c132826307fa01541b38199013e0c6411c80050c3a39b416e815e813f0504084810721ea145436383190356034427a8f091e6e027c228405580ae1bbc1328263015e29b4129831901ce09fc1c7805517e906ae0ec80cf107e06aa14ac6b30ad10346782908d1e4e034414a415d933a05747304219837e0ed401241bf837e26e410c43658d660692143c265004902be129831280930124057415f879e08e40058e6302be0c1c38782ac80ab0a1c02a8bf086bf395c73286731cb90d6e72b86751cb90d6643e92a11aad0bb66ad87b11aa9000e176800286af0aec184870f011d0d5693f85490a76)) (q (ReplayFast.packedGroup 6 0x2aec1318253055e0d9c053811304ca097400f800b03ba032c01c815d02a2058c0c082b3056e0ee41da90f5059218ec7a583bd0796003417a8692801b027c0fe81cb10421b8440f87a70eb21f3417f8085001a0cec0248338801b028422640038006094c00686f302ce08c2006c00b004a0114003825d04ca008412981fd01ae013400681b50a7600ea006c80505da1f2c1ac800c809b0994002404580060094143801e807b446454e400d98d6353c5b4800d1aa500ee6978c5d16ba34cc006c33d0019008662b80211a2100964678003800e0094001826500b6001c1b382630d9e0ac2001c007004a000c12e815d03190096003825d00161b3c01281f100760a2c15b80af0106031400488f511ee259c33581f48077001c367838111ea02ba012c367027a04a400f800704ca000c005819500e623044b088f712b6250c4aa86c107820d92001c00704ba002c001866101e21b3c0f8802500ee094c13280d7013e201440c87cb1dba025c002803a804b000c0038265004900ee1ac82ec8007001c12e815d0d9e0d9c01d80f30516000c356826300571b3c0a08105011d00865ab8d0b1a2e345419e85f100d9007e00f81ab003e00840038265119e00ac37786c90de200f407485ef056e0e041de833501ce27c43d887e9194e328c4158b84807b007c1b3813704a6008414f8007003e3d841b381370056097413288cf04a61bc43778021022613dc5d082af0b16051c07380891032207c3ee87cd007a169c19580b104464a841718c78807b037c0b98d22805f20c484781ea80570084003801f04a60994467800b0426035c0e1803c8043007c010800702ba0d9c09b812504a60d4c5d080ca8043007c0058f5f0de21bcc13283670226049412581c30099007e00f8abb04a609941318007055e167c00f800704c62aec12982af0042031c0e083b90c763fa2010c01f06ce044c12e826304ca094c55d831701160b24003803902ba0d4c15b858b1e96032c189816321fe0ef401086f10dde03a427b8239092600ac1a2806902e100ae53681e71042207c41587a70f9a00bc5c283410162169a010c01f000e094c12e83670116098c55d83530626099418b82c90226002c01586f303fa084c0e68005008a207c0af8b690eae3b5200fc021000e015436480a306ce0804079801f05160664131805921fd0156010800701460d9c02a8265056a023443880a5851205a2046c01f01ad0156003825d00420d9c05281130016028c0e684a904ca057404683f7042601540688aef02620522051c0a3004101ce09480728043001c13280ed00b603b4003826500420b2a079c00703320e12076c3670042001c367825d02ba098c01c814103320a2c084808fa1fe28d406884f4811b002c02640778d6a062c6b44021894600841328505043e0fec4db4021811e3d5c12e800b06ce044c052826500ee1acc07986f3255200840ec80ed18da2a840468d2e81db32cc63f80ed193103ce33080f1000a18740ff823900420764738408f800e002c132836703fe474c094813d0b3a032c8fd8f2d0182158c08a8916807b01dc359803c80ef4bbc0e7404d83fa1fa440f882b0f9a025c02283a725420132001c2890516000a02ac2390ea6015401081d91cd101a635986b5157e29fa026c31119d90116410881f0f4e1f342d386a10b1a12f468840218472008201ecf2b0b4e457c2c68d5680434aa44d389e713020134504400b84ba09941028021000e002c012c0af005201a2005c00b0de605bc00580250042001c03b805506ce007c02280d7043618c401e814080ef008402d800680bb1b5c4058101221100960108007001600947ab86f300ba0d9c0948b1b018d01764678051175633445a68304804b001c010825304c601747b080770da2009406b82c11ec2014407981a90fa61f1c1d08edd0fba22cc0a787d50fda14644f4402580a20a7c012407780a2086402880d704660c5202ec0070042014402d808f09ee052c11480510da2017403b82c08297023c53680f30295023e10c832305760794047405b84a60ad40b44025828e071c02d80250295071e6f98077041905a613190f311ea00b202cc8f503f20162010c25300420d9c0ee81c6804300840b4826304a6002c00386d100723bcc0c683670252085c0fb807d01061a14226418d8de605bc131825306ce0504068818c80731b3c1c2838102c600e2010c253038e001c467816900a2002c1b081ff04720d9c10b802116362eaa0e3c00704c6094c00586d1038e2aec1a986f30055071e131800704a60d4c0b4800b0da203440c6873101961bcc5d0418d86ce0d4c013821b25b215e40154169800e057687988f50579055e1de81d480b320c451a853080170814003800b04a60164034c59f23a50166003800b06ce00ee094813d0439002e102800a807323d4063400b800e0144368800b00721b3c01d83671e82098c15881bb05820464034403b80720afc003800b00720144079822b000e014402c800b007200ec1b3812504a604dc06b86cf0cc213dc36880c9058e016c053818d0c3a1ce445983d1067a192c0f78e5500da146c62d40c98e1e1de42ba406981e603240d480690e1d00ee005800700a200e4358825301ae055c01d87e90fea20ac0f0415782d203ce3d882950b1a0e8450940d78b3e233201cc00704c6016427b86cf21e6) (q (ReplayFast.packedGroup 6 0x16844ed89cf13a627643f4864b012e1fd400b83eb00ae103c223847d033e453a020c01f001a010437880050006021c04680850a820a0a046c6c90a0a128c21e82f10219021e02086f1010e001405040878de21bbc00285a10a0a128c4db808b07d605343e38edd0fba021c4ec82a713ad010637886ef000a000c2d0828f0f26185428280410142023404e84370276136405740a1939e15044e94041851e2ddc08b83c909b2179c17289e121c242a40208146813b0e5c0ba40798be201da006c01f0dde1bc40028003016602740508085012a01dc2f8800d00b6193436086b3072e02c40d68b910416150411183eb235a01e423e87c10111027604e801e8167007c37786f1000a000c359809d0142275c04289db0be21b0432689d30a82031a050c50509460bc410f8194813b0a3c3c986150b3213342f44095872e2e62046c397011902261cb8b8e810f274429c89d2810b09344e7405b80b62e2a03bc3971729016e1cb89cc801b1acc2a3800c806329bc14c83f10272132a00fc003000a1e7a00aca090a8227d2002c0050de2007a002c005018a030c06080b7001e005400f850b006222c200fc005001e245a00ac7e7122d001600a86f3002a1bc421c85a1000a021402d801f001e021c03b809501760b9c86788bf07920a34050841d0081021e64680bd0a92151c5358c7f045e0274566405b802a1bcc21c8085002a007c378800f00b6168400286b3196a2d0c0968cae80ef1684109808680b7003c3788c8d0b420014059854918fe02f4535822f023202240dd805b037201da05ecc8d0a76326205dc6b3103e1c3465940b38a8e0fb42d44085802a1bcc04240878b42021a042c439002a1bc4001800f0d6602145cd8c4b195e32d41e0835d0d82163432683af03aa20ac3e487ff0962082a042c0150de2007c05d402f895e253a00ac0b30872033c377801f0006003c35985a101a20d2400a8b9b194232bc0178213017a29ac08e881f10321b8440287e31dba1cec3b187a3264a021418580dd136a312c1738ccb1c3500be00780b30dde10e4657801f01a2005401740bd869202f2068c0b30dde10e4067807302c2000c00786b30b420344657858d17361b0437088050ec61e8c06989b509ee09e2069c6b306c500be2c686b3207900561a480730dde2abc00a802f237a0a2c16f82e103be216a068c5411941033e00f80b30dde02ea065c64d2359031e40f80fb03a902ee0078c8c8167002c37a40b18f8e1f2476e87f5006902be2f3904116ed025e35980ba811f207c40c87011dba00d2005c50b001621c2045c5ef01d20012043c0050b51007e21c9188801f007c00d8029001e168413a801f00060d3a00fc01f010e49d400fc00f0b42007c033c8710087000c059401f924a1684007801f0086019c07b8439012e1bcc063406780861684007801f00a201540478baa8087010c0b085090872019c117809111621574069828b10e1010e2d0800f003e015402880431c9d01b61488870803f128c28381610d9e018400f40458c8e08d2021c80b07322e345c88541047d00fe3878b94801f022c0408043008a000c01f80450116003c061800311ea3e4417d907300a21aec55d804300da02c405786f3045622cc0a281d68163010c2d081fe807f230401f408b81160114043c00304f5010e0218045001e000c040803f06c20ccc35d8051163637ca021c04504ae08c4022800f0da2095c1b3804300a2001c0a081990212018c1de87530a2a209c2a68498801f01141b381351ec2000c02880870606022c47a803f05d21ec4007839f1121003e8398413231a003a045c1a10089021e02280870341013e0c080b0808b49d44928439124a022c379808b02c214240338045045e468404888b10a9a1574069804f07fe06f40728226808b022c02280f7012e031e0de803b044d02562468095068e03f205ed1bd005e0a2c196885a805f094412f822d013a00bc879408b81163d6402886bb00aa1b5c40587c90fa6089a058c3d3146a033c0c9408ba312014402a86bb0dae202c3e4808a815f12ec07c88dc814b1b3c12b819900c63dc41c240a38d9a0664398811702121724357409f8052006c13b409988721e7a01dc64d167a0f6401d4097873202f2047c39902e9022e3e982cf126101de065808b20a601da046ccff11462eba045c63f05d600b2044c12b013101de13782eb076501ce144887080db0e841cf898880d3000c06d401f803e412a02dc1b7023e0564770811080b31abc09184c6808b462402240558da22592026c1610a120672024c6ad024e1322022ce3d02a6128c281815b027d00ee35886bb03a900d6326803522d500e600187de8057000c010804a804b0a940fd402389b60e12010c07d016e036200fc00320ad00461c68bfe801b0fb459a400784ae0c4a001c007035e000c378816f00422aec15e800300421b1c55d825306ce098c05386af001a0974132801f01e60ac40a882b707721b7431d80e1002100860038367004221c409080a48043001c1b3800d00061b1c079828b04ba09941318141095600ac15a400d80061bbc378801f025235fc063400b856e03a2001c01f0016000c55d800704ba099412982630d9e0abc00688cf004607f4065811b0232035421d80f11072342c69483bd0a760752006c0031576001c1318253055e09942cf8003000e) (ReplayFast.packedGroup 6 0x145c9839713a9003e35a86b71719003635a86b71761001e0b582fc800b16840078005001a011400380290102006c013807d0106030c004889904ea0d9c00a86cd20e6259c47a839d070221643d88f61026a10c4015844f039900560038029000a030c14b88f51f21001e02285a1002a001c02f8038800f005402280050b42001c00b833106ce04dc0929019022e1b34086862302ed005e0038015008a005c142826906ce095c0538199022e1b340c882410af203ba00bc007002a011400285a1050a01c2003c015001a001400786cf000e005c03b801e802f2c2c06486f3161d001e022800706ce04dc0928015000a1b3c006800f0b421bcc10780631512187c0538017066209141a88fbd0c4d001e0038005002a003400785a10079001e3678015008a00142d0800700e238f409484a302a6083a003c007014900f600f86f31511007e379806301e2005c3b0808c802f01e45854015808a005c0d08045002e09a412b801506ce029c00f81250555007e00f8045002e09a412b801506ce1b3c00681990546064428a9222803f011400a82c506cd0056022801704ae09a41b380a70d9e0034002800f0b4200f40528125041e082400f80150f62023200fcb0d003e1ec201ec045002e095c1348367014e1b3c0068005001e1acc2d088cf0252083c104803d011a21f43e6806d103d00f601e87b11619005e02285a100ce005c2f78041008a003400286cf00d20d9c03a8249048e09141c0838502ca01841018ae900320f4a034c017000a003402285a100c201c4006800f0d9e001403480450b42061c07a807b06ce07248e9407b8d66265c40c876700f60e744ee407b944e2b54586807b15f501de2fa808480d301a455640618b42082200bc0450b42019c020800d008a001400785a10d9e01dc4678367022604dc03a901924c609241c088cd077a004c0308ae9047e0a54415801680c3004c030408d873a286203bc045000a168403b8070810b0e7450a4077801a003c36780050b4203d44cb82950b16474a030c2950d4216340304015873a0052036c39d037d01a61ce89a680c72c3c1ce8a1a80c30d0c07f8d10808b00340078b9b072a0014006800f15c9010600686f4807b2c042a28a26803f2c042a08af0801b003400d8029000a168400f806904e900c637881d3018a030436485050946158c36e86af02fe045200fc5a1000a027c006c6f1001a01040d0801e801b0184377803d0a820034044803d000a0212006c6c900621b74002803d001a16840318f59007a00142d08395008a254a031c5450a723d645118045808a1882018c03d000a0034288808d0109003601e85410a8a14e42a1800500c601dc006806d012e02ac01880a0812f0e54051406d812e026c0368031894a00c2055c395015502861ca80a081570e744d640a3873a26c204dc989072e2aca04bc98d072e2ada031c6c9000a16840318077807a1504002850505aa01b60578ab4801b00344b68397143900f6020801f034200f2031c6210db900f6377801f0d9200142d0850b0dba1884030806d007901860028094807b1b2400f850b0dba01840438041003e142c36486dd00c2168400286210bde1acc01e8395067e1b8440f867d00ee1ddc386856d07c22e5c1e08063170501de359881f012e19f438683eb08fa33945cb84510b32026c157403d803e00f428586c90dba022403040638b32018a030c5a1000a18842f7806080c721c42e790d280c3058400286b3103e1c34570859913060184016403d803e1b2400285a10a221b7437780570c41007e3778041003e0d9c134825700ee028c05386c901660c6415782a90b1602ac0318163020e06448808181146a0ee416480b10bfe169401e839d13b102ce002804106620292058c39d13b5028e0028adb000a028c3778ae2814700140208077003e19b41b3825704d21b2405182af0dba13dc05386b301922b7c15480ab02c60644880854d02da2882051c36704d2095c05385a10c42028c05591d0815f0e5c4c540a1873a26ba04bc8c90d420b5a03bc01f000e01062d0804100ce01da04acadb072a2e42046c54101130e545c64087872a2e62042c54115ad01e605887d280ef1684002827280af128c5378032808b144413e84a522b901063778040806f151401b40418082015c03b839d13b61acc2ff89cf1336150402240578082001456d86b3130e088c5718aa915ae150411f881f0eea1d5c0f68ae707822b3a020c005003e010402b8077873a274a02dc2c90b162aaa02bc0050082233c359839d13b625cc4cd85ff0a8a01162f6881f069601144ec404195b61acc46781b315c62aa45108b3b067a15143ba8eed07c20b241de83c107662b3a00fc2d5000a261c1cb8ab0801b0e741ca896e800b000c002800d025e1bc400680c301822aec00f83d316ed007e3778005001a009c001801b018202dc11e9195027e1684062808300fa00a48fd849b003e0ff4426844b061e016a00fc00d018a03040e985630229005e34d858f208e1baa006c01f001a010400b86ef00061acc02b809500f2023c03b4057803e1bbc0068041002e001435989d7031e276a01ac7f5105600d200bc6f10dde001400186b30f2613dc2828057010e02140f1864b002e103c14188210f8602247a185710d3a05e407f40898a9a153c8538088810f000c04a40578d66)))) (q (q (ReplayFast.packedGroup 5 0x5640cb89f70705003e36780b900590036002802b0017001c130800500161bbc099400b800e0984006800704c21bd40058014801b00143788132800f001c0068509016a001c006807302c2142421c8013000e003428480730872003a00bc6f114f9003e178800e802708bc44e819b012201944588053014e49c2007c03325060134032802c801b001c378879e800f00340038a7c801b003c00683991721003e006801700260074028800701261e7c113800f0d7a015402e4013801a0e6400c8541000e004c3cf9189171900660068399002606f401d8b94802f00340028210801b001c650800d006e007c00e80071736024c6578cb30d6e29ac360864f0a8a3d0c00b8448801b001c5cd800d0027001c04c400d800e32d45a180250d6e32bc32686c1002632cc0068c4b00321e7c53590f30a8a055a006c5910d82193435b835d01520b443b587e310be068c417800d11ce1b9a009c1830b2a00f42a08013191900f665786c1196a19347a180cb0a9e0c040718c98806f001c012c0051951007e30c810a803b03ac17b4017802e095400e80471535007600e826704aa1b3c01240178b2a2332009c59523a5003e02b9188801b150c29c80131252333c1f7804923a5001e0068095000e1bbc0438ae2800f003400386c9006e003c29c8541002e0224288801f0449005e3648ad715b2144400f400f800e003401b80230d9200f40078017072a2e542fc808e802f005c2f78572807b00dc00380232311005e56f8017156100de006800500570b4c56e40238c1e01ba00fc4a500b1003600382070019005e35b808e801b1bbc00380050fce142c0459189001a007c69d8b5f1a6e1b04326808f005e069c00b8324803f001c3f39189000a05f400280070a161f9c8c4800d0dde022c653808f1945005e1de83c12452317a003c2430dde001c00a80170056006417b801d82c612ac02790fe800f1b2400a80070c1e164c36e9235002e1a2c0258022802f1b242c9828f14620bda003c0070506274a003c243002a00dc364861b04aa00f42ca86ad129603340748505003e050c27b8239000e005c02240078b2a1ab40208047038a4b6c00e914f236211f42a684f51e0a3cec05f806b0362001a023c1c105ed00de00a861b01d2141400f8037002e00ac022c1030fd220ac15686c10c9e0f6c3744037802a186c0748505003e13dc11c86c9006e05548e5854d0ae21f0c41080419aca060c0204037802a186c074850509ee095411c86c90056010401b803c8083198435a81851acd00de00f91b10a9a043c01b403d8b5e011c15740378286062417b402b8c36042a00fc09d006d005e35b8214802b) (ReplayFast.packedGroup 4 0x1400182db0de22ffa003c02f006a0ef4003817a800b000400182db071a2b9400286f115b500161c6800300162b7c4438009078648bc4198777000a09ac55481ed04420a745104005871a000c00580010009002e001800105b60e34572838f130e142c0058f1f0bde3d5c56b8541071a002456e83c30d86003455486b303aa06943708fb50c8e192c56c876f0a9a2b84892859921a6068c7e18ace801b1acc19e823f1f6a19f43ba856b07c1002e3628bc6801300045fe800907122e62004c00315c600041c68bfc800f1d54186400595ba2b8c5628adf07861c3a000c007076e001c0008003000a221c1cf8916800b001c01380310de22e843984001800e00145a280c50186006c0408029025e1bbc0008667170e008413840018486001c0028b45018604bc37780c50cca009c00d861b0de22e8409f843d0012030405b807d00fe08dc4268e19000238a40e88e0c800b001c0028853072e0e7446580031115001e00680070016164c14d400b800e002c43881a100850036003800d0006234412d800f0535003600380390017001c00180050f79001e00580170016001c3778a7c800f001c0068259001a004c366800b0032002c00a850b14f900665e38a7c80271bd4003800b001a0054364826d002500560058242801f1ab40074013805a)) (q (ReplayFast.packedGroup 3 0x2fe40f48078801b00043d9400b800e17bc0008389072a2b1430d861517ee01e45fc400780022dc41c6839115622e6c1e180071726002c30a803e801700045b8839117360f0c15c850b1e3e00fa003c00116e20e445cd838d1562081c15c4005800200140018ac5015a002c5fa8009067e001c5fb8f5717e215040068b270002000c56285ff0d66236440f87010e1a19e45fd864703e609a4150400d8bfe1acc19f85ed06960a54776805b17f5001e000800500062b14056800905b62ffc13580070bde17e40378bf8800f0004002800900062b1419f80ad05b62ffc593800700462fe2003c0010c9a1b04003400b8002) (q (ReplayFast.packedGroup 1 0x1bbc002400995ca000400840078006000416d400580120014003800d00020ae41c48395158a002c1038bf6801700040038389001a002c15c85a100de) (ReplayFast.packedGroup 0 0xa0004001850d000e000e00580030011002e0068b9a800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33458 : (runProg 6 (evenMask 217) (s33458,get4 s33458 0) p33458).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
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
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6257 := (m.poolC false [12, 30] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 54] [57] 0 0 (by decide))
  have Z6489 := (m.poolC false [20, 54] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h36 h54 h63 h64 h82 h89 h94 h97 h100 h107 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u92 := (R u28 Z1394 28)
  have u96 := (R u32 Z1606 32)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u63 Z3211 63)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s33458 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3837,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u7 Z722 7),Z4883,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1787 u36 36) u43 43),Z5454,(R (R Z1787 u36 36) u43 43),(R (R Z1787 u36 36) u43 43)⟩,⟨Z2681,Z6981,Z2681,Z2681⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4128,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z940,Z5016,Z940,Z940⟩,⟨Z2045,(R (R Z5664 u36 36) u100 100),Z2045,Z2045⟩,⟨Z2910,Z7604,Z2910,Z2910⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4486 u36 36) u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1102 u18 18) u30 30) u54 54),Z5176,(R (R (R Z1102 u18 18) u30 30) u54 54),(R (R (R Z1102 u18 18) u30 30) u54 54)⟩,⟨(R (R Z2267 u36 36) u43 43),Z5771,(R (R Z2267 u36 36) u43 43),(R (R Z2267 u36 36) u43 43)⟩,Z3335⟩,⟨⟨(R u28 Z565 28),Z4749,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R (R Z1389 u89 89) u92 92),Z5325,(R (R Z1389 u89 89) u92 92),(R (R Z1389 u89 89) u92 92)⟩,⟨(R u128 Z2497 128),Z6748,(R u128 Z2497 128),(R u128 Z2497 128)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3877,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u32 Z774 32),(R (R Z4909 u36 36) u100 100),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z1911,Z5486,Z1911,Z1911⟩,⟨(R Z2715 u100 100),Z7158,(R Z2715 u100 100),(R Z2715 u100 100)⟩⟩,⟨⟨Z295,Z4224,Z295,Z295⟩,⟨Z976,Z5049,Z976,Z976⟩,⟨(R u57 Z2089 57),(R (R Z5691 u36 36) u100 100),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2945 57),Z7698,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z469,Z4544,Z469,Z469⟩,⟨(R u7 Z1149 7),Z5204,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2316 u61 61),Z5821,(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3425⟩,⟨⟨(R Z598 u92 92),Z4777,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u32 (R u28 Z1413 28) 32),Z5366,(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,⟨Z2560,Z6806,Z2560,Z2560⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3988,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z811,Z4948,Z811,Z811⟩,⟨Z1954,(R (R Z5525 u36 36) u100 100),Z1954,Z1954⟩,⟨(R (R Z2769 u118 118) u125 125),Z7331,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z324 71),Z4276,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u82 Z1009 82),Z5085,(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨Z2164,Z5714,Z2164,Z2164⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7796,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z488,Z4640,Z488,Z488⟩,⟨Z1205,(R (R Z5253 u36 36) u100 100),Z1205,Z1205⟩,⟨(R u62 Z2360 62),Z5844,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3500⟩,⟨⟨Z644,Z4806,Z644,Z644⟩,⟨(R u63 (R u32 Z1557 32) 63),Z5393,(R u63 (R u32 Z1557 32) 63),(R u63 (R u32 Z1557 32) 63)⟩,⟨Z2634,Z6837,Z2634,Z2634⟩,Z3760⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4068,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u82 Z903 82),(R (R Z4995 u36 36) u100 100),(R u82 Z903 82),(R u82 Z903 82)⟩,⟨(R u7 Z1993 7),Z5568,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2872 u127 127),Z7458,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u7 Z341 7),Z4348,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1053,(R (R Z5134 u36 36) u100 100),Z1053,Z1053⟩,⟨(R u107 Z2230 107),Z5741,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R (R u62 (R (R (R Z3194 u30 30) u54 54) u61 61) 62) u64 64)⟩,⟨⟨(R u107 Z529 107),Z4704,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1288,Z5294,Z1288,Z1288⟩,⟨(R u107 Z2440 107),Z6257,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3566⟩,⟨⟨Z680,Z4853,Z680,Z680⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z5413,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2659,Z6892,Z2659,Z2659⟩,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3858,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u71 Z736 71),Z4887,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1791 u43 43),Z5462,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R Z2690 u36 36),Z7038,(R Z2690 u36 36),(R Z2690 u36 36)⟩⟩,⟨⟨Z267,Z4148,Z267,Z267⟩,⟨Z945,Z5029,Z945,Z945⟩,⟨Z2059,(R (R Z5668 u36 36) u100 100),Z2059,Z2059⟩,⟨Z2914,Z7622,Z2914,Z2914⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4494 u36 36) u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u82 Z1114 82),Z5184,(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R u107 Z2275 107),Z5776,(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3357⟩,⟨⟨Z577,Z4757,Z577,Z577⟩,⟨(R u32 (R u28 Z1395 28) 32),Z5336,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨(R Z2502 u110 110),Z6756,(R Z2502 u110 110),(R Z2502 u110 110)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3881,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z788,Z4922,Z788,Z788⟩,⟨(R Z1922 u97 97),Z5491,(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨Z2735,Z7172,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z305 7),Z4240,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z980,(R (R Z5061 u36 36) u100 100),Z980,Z980⟩,⟨(R u121 (R u107 Z2121 107) 121),(R (R Z5696 u36 36) u100 100),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u121 Z2955 121),Z7704,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z476,Z4566,Z476,Z476⟩,⟨(R u71 Z1165 71),Z5212,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2334,Z5826,Z2334,Z2334⟩,Z3441⟩,⟨⟨Z609,Z4784,Z609,Z609⟩,⟨(R (R Z1469 u30 30) u61 61),Z5370,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2586 u18 18) u54 54),Z6812,(R (R Z2586 u18 18) u54 54),(R (R Z2586 u18 18) u54 54)⟩,Z3729⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4004 u36 36) u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u82 (R u65 Z847 65) 82),Z4956,(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨(R Z1972 u110 110),(R (R Z5529 u36 36) u100 100),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2826,Z7352,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z328 71),Z4290,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1023,Z5095,Z1023,Z1023⟩,⟨(R (R Z2187 u110 110) u122 122),Z5727,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R u121 Z3048 121),Z7826,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z492,Z4656,Z492,Z492⟩,⟨Z1221,Z5264,Z1221,Z1221⟩,⟨(R u62 Z2367 62),Z5850,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3506⟩,⟨⟨Z650,(R (R Z4814 u36 36) u100 100),Z650,Z650⟩,⟨Z1590,Z5398,Z1590,Z1590⟩,⟨Z2643,Z6855,Z2643,Z2643⟩,Z3776⟩⟩,⟨⟨⟨Z188,Z4082,Z188,Z188⟩,⟨(R u82 Z907 82),(R (R Z4999 u36 36) u100 100),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨(R u71 Z2007 71),Z5574,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2876 u127 127),Z7464,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u71 Z361 71),Z4364,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1060,Z5150,Z1060,Z1060⟩,⟨(R u107 Z2235 107),Z5747,(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z546,Z4722,Z546,Z546⟩,⟨Z1341,Z5301,Z1341,Z1341⟩,⟨Z2461,Z6489,Z2461,Z2461⟩,Z3591⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z4860,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u1 Z1674 1),Z5424,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2663,Z6896,Z2663,Z2663⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3862,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z745 71),Z4892,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1879,Z5468,Z1879,Z1879⟩,⟨Z2696,Z7073,Z2696,Z2696⟩⟩,⟨⟨Z287,Z4176,Z287,Z287⟩,⟨Z958,Z5034,Z958,Z958⟩,⟨Z2076,(R (R Z5681 u36 36) u100 100),Z2076,Z2076⟩,⟨(R u128 Z2924 128),Z7642,(R u128 Z2924 128),(R u128 Z2924 128)⟩⟩,⟨⟨(R Z436 u89 89),(R (R Z4502 u36 36) u100 100),(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R u7 Z1135 7),Z5193,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2284,Z5781,Z2284,Z2284⟩,Z3382⟩,⟨⟨Z585,Z4763,Z585,Z585⟩,⟨(R u32 (R u28 Z1401 28) 32),(R (R Z5356 u36 36) u100 100),(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨(R u57 Z2518 57),Z6766,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3885,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z799,Z4937,Z799,Z799⟩,⟨Z1928,Z5496,Z1928,Z1928⟩,⟨(R (R Z2744 u54 54) u61 61),Z7218,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z315 7),Z4254,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u28 Z990 28),(R (R Z5076 u36 36) u100 100),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z2141,(R (R Z5702 u36 36) u100 100),Z2141,Z2141⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7729,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z480,Z4582,Z480,Z480⟩,⟨(R u71 Z1172 71),Z5225,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2344 u110 110) u125 125),Z5832,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3451⟩,⟨⟨Z626,Z4791,Z626,Z626⟩,⟨Z1487,Z5376,Z1487,Z1487⟩,⟨Z2613,Z6818,Z2613,Z2613⟩,Z3737⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4024,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u82 Z891 82),Z4963,(R u82 Z891 82),(R u82 Z891 82)⟩,⟨(R (R Z1976 u110 110) u118 118),Z5545,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u63 Z2839 63),Z7369,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u71 Z332 71),Z4306,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1032,Z5108,Z1032,Z1032⟩,⟨(R u107 Z2220 107),Z5732,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨Z3071,Z7845,Z3071,Z3071⟩⟩,⟨⟨(R Z515 u43 43),Z4664,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R Z1230 u96 96),Z5272,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u63 Z2411 63),Z5857,(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3524⟩,⟨⟨Z654,(R (R Z4841 u36 36) u100 100),Z654,Z654⟩,⟨(R (R Z1602 u96 96) u127 127),Z5403,(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨Z2647,Z6869,Z2647,Z2647⟩,Z3783⟩⟩,⟨⟨⟨(R Z192 u100 100),Z4098,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨(R u82 Z911 82),Z5006,(R u82 Z911 82),(R u82 Z911 82)⟩,⟨(R u71 Z2016 71),Z5584,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2885,Z7488,Z2885,Z2885⟩⟩,⟨⟨(R u71 Z365 71),Z4400,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1073,Z5155,Z1073,Z1073⟩,⟨(R u107 Z2239 107),Z5762,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u128 (R u126 Z3302 126) 128)⟩,⟨⟨Z553,Z4736,Z553,Z553⟩,⟨(R u28 Z1349 28),(R (R Z5315 u36 36) u100 100),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R Z2477 u64 64),Z6713,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3613⟩,⟨⟨Z705,Z4864,Z705,Z705⟩,⟨Z1756,(R (R Z5444 u36 36) u100 100),Z1756,Z1756⟩,⟨Z2667,Z6900,Z2667,Z2667⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3873,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u71 Z751 71),Z4899,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1897,Z5482,Z1897,Z1897⟩,⟨Z2705,Z7080,Z2705,Z2705⟩⟩,⟨⟨Z291,Z4184,Z291,Z291⟩,⟨Z967,Z5040,Z967,Z967⟩,⟨Z2080,(R (R Z5685 u36 36) u100 100),Z2080,Z2080⟩,⟨(R u57 Z2937 57),Z7659,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨Z456,Z4516,Z456,Z456⟩,⟨(R u7 Z1143 7),Z5200,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2297,Z5817,Z2297,Z2297⟩,Z3388⟩,⟨⟨Z594,Z4769,Z594,Z594⟩,⟨(R u32 (R u28 Z1407 28) 32),(R (R Z5360 u36 36) u100 100),(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨(R u121 Z2544 121),Z6773,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3691⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3974,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R Z807 u96 96),Z4944,(R Z807 u96 96),(R Z807 u96 96)⟩,⟨(R Z1948 u54 54),Z5503,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z2761,Z7264,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4268 u36 36) u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1002,Z5081,Z1002,Z1002⟩,⟨Z2157,Z5710,Z2157,Z2157⟩,⟨Z3018,Z7785,Z3018,Z3018⟩⟩,⟨⟨Z484,Z4628,Z484,Z484⟩,⟨Z1182,(R (R Z5248 u36 36) u100 100),Z1182,Z1182⟩,⟨(R u62 Z2351 62),Z5839,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3456⟩,⟨⟨Z632,Z4797,Z632,Z632⟩,⟨(R (R (R Z1498 u89 89) u94 94) u125 125),Z5380,(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R (R Z1498 u89 89) u94 94) u125 125)⟩,⟨Z2623,Z6826,Z2623,Z2623⟩,Z3756⟩⟩,⟨⟨⟨Z141,Z4044,Z141,Z141⟩,⟨(R u82 Z897 82),Z4974,(R u82 Z897 82),(R u82 Z897 82)⟩,⟨(R u7 Z1986 7),Z5560,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2855,Z7440,Z2855,Z2855⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4324 u36 36) u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1046,(R (R Z5130 u36 36) u100 100),Z1046,Z1046⟩,⟨(R u107 Z2224 107),Z5736,(R u107 Z2224 107),(R u107 Z2224 107)⟩,(R u128 Z3102 128)⟩,⟨⟨Z522,Z4686,Z522,Z522⟩,⟨(R Z1234 u96 96),Z5286,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2429,Z5866,Z2429,Z2429⟩,Z3534⟩,⟨⟨(R Z676 u30 30),(R (R Z4845 u36 36) u100 100),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u32 (R u28 Z1611 28) 32),Z5408,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨Z2655,Z6886,Z2655,Z2655⟩,Z3799⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4112,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u82 Z915 82),Z5010,(R u82 Z915 82),(R u82 Z915 82)⟩,⟨(R u71 Z2022 71),(R (R Z5658 u36 36) u100 100),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z2900 u54 54) u64 64),Z7586,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4472 u36 36) u100 100),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1079,Z5169,Z1079,Z1079⟩,⟨Z2254,Z5766,Z2254,Z2254⟩,Z3319⟩,⟨⟨(R u28 Z558 28),Z4745,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1385,Z5320,Z1385,Z1385⟩,⟨(R u128 Z2486 128),Z6725,(R u128 Z2486 128),(R u128 Z2486 128)⟩,Z3620⟩,⟨⟨(R u7 Z714 7),Z4877,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1760 u97 97) u100 100),(R (R Z5449 u36 36) u100 100),(R (R Z1760 u97 97) u100 100),(R (R Z1760 u97 97) u100 100)⟩,⟨Z2673,Z6964,Z2673,Z2673⟩,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3839,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z723 7),Z4884,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1788 u36 36),Z5456,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2684,Z6983,Z2684,Z2684⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4136,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z941,Z5017,Z941,Z941⟩,⟨(R Z2053 u36 36),(R (R Z5665 u36 36) u100 100),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2911,Z7612,Z2911,Z2911⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4488 u36 36) u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u82 Z1103 82),Z5178,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u107 Z2269 107),Z5772,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3351⟩,⟨⟨(R u28 Z566 28),Z4753,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R (R Z1390 u89 89) u92 92),(R (R Z5328 u36 36) u100 100),(R (R Z1390 u89 89) u92 92),(R (R Z1390 u89 89) u92 92)⟩,⟨Z2498,Z6749,Z2498,Z2498⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3878,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u32 Z777 32),Z4913,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R Z1919 u97 97),Z5488,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R Z2718 u100 100),Z7163,(R Z2718 u100 100),(R Z2718 u100 100)⟩⟩,⟨⟨Z296,Z4226,Z296,Z296⟩,⟨Z977,Z5051,Z977,Z977⟩,⟨(R u121 (R u107 Z2112 107) 121),(R (R Z5693 u36 36) u100 100),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u57 Z2946 57),Z7699,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z470,Z4560,Z470,Z470⟩,⟨(R u71 Z1158 71),Z5205,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2318 u61 61),Z5823,(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3427⟩,⟨⟨Z599,Z4780,Z599,Z599⟩,⟨Z1447,Z5367,Z1447,Z1447⟩,⟨(R Z2581 u54 54),Z6807,(R Z2581 u54 54),(R Z2581 u54 54)⟩,Z3710⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3992,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u1 Z823 1),Z4950,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1957,(R (R Z5526 u36 36) u100 100),Z1957,Z1957⟩,⟨(R (R Z2770 u118 118) u125 125),Z7334,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z325 71),Z4284,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u82 Z1012 82),Z5086,(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z2177,Z5715,Z2177,Z2177⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7809,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z489,Z4644,Z489,Z489⟩,⟨Z1212,(R (R Z5256 u36 36) u100 100),Z1212,Z1212⟩,⟨(R u62 Z2362 62),Z5845,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3501⟩,⟨⟨Z646,Z4807,Z646,Z646⟩,⟨(R u63 (R u32 Z1560 32) 63),Z5394,(R u63 (R u32 Z1560 32) 63),(R u63 (R u32 Z1560 32) 63)⟩,⟨Z2635,Z6849,Z2635,Z2635⟩,Z3762⟩⟩,⟨⟨⟨(R Z166 u36 36),(R (R Z4074 u36 36) u100 100),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R u82 Z904 82),(R (R Z4996 u36 36) u100 100),(R u82 Z904 82),(R u82 Z904 82)⟩,⟨(R u7 Z1995 7),Z5569,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2873 u127 127),Z7459,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u7 Z342 7),Z4352,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1054,(R (R Z5135 u36 36) u100 100),Z1054,Z1054⟩,⟨(R u107 Z2232 107),Z5743,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u63 Z3228 63)⟩,⟨⟨(R u107 Z535 107),Z4712,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u28 Z1291 28),Z5296,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R Z2451 u127 127),Z6329,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3570⟩,⟨⟨Z683,Z4855,Z683,Z683⟩,⟨(R u1 Z1663 1),Z5415,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2660,Z6893,Z2660,Z2660⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3859,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u71 Z739 71),Z4889,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u107 Z1808 107),Z5465,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R Z2691 u36 36),Z7059,(R Z2691 u36 36),(R Z2691 u36 36)⟩⟩,⟨⟨Z269,Z4168,Z269,Z269⟩,⟨Z948,Z5030,Z948,Z948⟩,⟨Z2070,(R (R Z5669 u36 36) u100 100),Z2070,Z2070⟩,⟨(R u128 Z2921 128),Z7626,(R u128 Z2921 128),(R u128 Z2921 128)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4496 u36 36) u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5185,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u107 Z2278 107),Z5777,(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3359⟩,⟨⟨Z579,Z4758,Z579,Z579⟩,⟨(R u28 Z1398 28),(R (R Z5352 u36 36) u100 100),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2507,Z6758,Z2507,Z2507⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3882,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z791,Z4923,Z791,Z791⟩,⟨(R Z1923 u97 97),Z5492,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7193,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z306 7),Z4244,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u28 Z987 28),Z5063,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R (R Z5698 u36 36) u100 100),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u121 Z2956 121),Z7717,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z477,Z4568,Z477,Z477⟩,⟨(R u71 Z1167 71),Z5214,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2336,Z5828,Z2336,Z2336⟩,Z3443⟩,⟨⟨Z615,(R (R Z4787 u36 36) u100 100),Z615,Z615⟩,⟨(R (R Z1470 u30 30) u61 61),Z5371,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u82 Z2596 82),Z6815,(R u82 Z2596 82),(R u82 Z2596 82)⟩,Z3732⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4010,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z849 65),Z4958,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1973 u118 118),(R (R Z5530 u36 36) u100 100),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u63 Z2827 63),Z7364,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u71 Z329 71),Z4292,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1025,Z5096,Z1025,Z1025⟩,⟨(R (R Z2188 u110 110) u122 122),Z5728,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7831,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z493,Z4658,Z493,Z493⟩,⟨Z1224,Z5269,Z1224,Z1224⟩,⟨(R u62 Z2368 62),Z5853,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3517⟩,⟨⟨Z651,Z4824,Z651,Z651⟩,⟨Z1591,Z5399,Z1591,Z1591⟩,⟨Z2644,Z6863,Z2644,Z2644⟩,Z3778⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4084,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u82 Z908 82),(R (R Z5000 u36 36) u100 100),(R u82 Z908 82),(R u82 Z908 82)⟩,⟨(R u71 Z2010 71),Z5575,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z2877 u127 127),Z7465,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4376 u36 36) u100 100),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1067,Z5151,Z1067,Z1067⟩,⟨(R u107 Z2236 107),Z5748,(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R u28 Z549 28),Z4724,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u28 Z1343 28),Z5305,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2463,Z6581,Z2463,Z2463⟩,Z3594⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z4861,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1712,Z5425,Z1712,Z1712⟩,⟨Z2664,Z6897,Z2664,Z2664⟩,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3864,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z746 71),Z4894,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1893,Z5469,Z1893,Z1893⟩,⟨Z2697,Z7077,Z2697,Z2697⟩⟩,⟨⟨Z288,Z4178,Z288,Z288⟩,⟨Z961,Z5036,Z961,Z961⟩,⟨(R Z2077 u100 100),(R (R Z5682 u36 36) u100 100),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R Z2927 u118 118),Z7653,(R Z2927 u118 118),(R Z2927 u118 118)⟩⟩,⟨⟨Z440,(R (R Z4504 u36 36) u100 100),Z440,Z440⟩,⟨(R u7 Z1137 7),(R (R Z5196 u36 36) u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2287,Z5783,Z2287,Z2287⟩,Z3384⟩,⟨⟨Z587,Z4764,Z587,Z587⟩,⟨(R u28 Z1403 28),(R (R Z5357 u36 36) u100 100),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R u121 Z2535 121),Z6767,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3886,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z802,(R (R Z4940 u36 36) u100 100),Z802,Z802⟩,⟨Z1931,Z5497,Z1931,Z1931⟩,⟨(R Z2745 u61 61),Z7239,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u7 Z316 7),Z4255,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u82 Z997 82),Z5077,(R u82 Z997 82),(R u82 Z997 82)⟩,⟨Z2145,(R (R Z5703 u36 36) u100 100),Z2145,Z2145⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7731,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z481,Z4584,Z481,Z481⟩,⟨(R u71 Z1174 71),Z5229,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2345 u110 110) u125 125),Z5833,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3452⟩,⟨⟨Z628,Z4792,Z628,Z628⟩,⟨(R (R (R Z1495 u89 89) u94 94) u125 125),Z5377,(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R (R Z1495 u89 89) u94 94) u125 125)⟩,⟨Z2616,Z6820,Z2616,Z2616⟩,Z3738⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4028,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u82 Z892 82),(R (R Z4967 u36 36) u100 100),(R u82 Z892 82),(R u82 Z892 82)⟩,⟨Z1977,Z5546,Z1977,Z1977⟩,⟨Z2848,Z7382,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z333 71),Z4308,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1038,Z5111,Z1038,Z1038⟩,⟨(R u107 Z2221 107),Z5733,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R u28 Z3081 28),Z7851,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨(R Z517 u43 43),Z4666,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1231,Z5273,Z1231,Z1231⟩,⟨(R u63 Z2417 63),Z5858,(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3527⟩,⟨⟨Z657,(R (R Z4842 u36 36) u100 100),Z657,Z657⟩,⟨(R (R Z1603 u96 96) u127 127),Z5404,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨Z2649,Z6871,Z2649,Z2649⟩,Z3784⟩⟩,⟨⟨⟨Z194,Z4104,Z194,Z194⟩,⟨(R u82 Z912 82),Z5007,(R u82 Z912 82),(R u82 Z912 82)⟩,⟨(R u71 Z2018 71),(R (R Z5653 u36 36) u100 100),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2888,Z7571,Z2888,Z2888⟩⟩,⟨⟨(R u71 Z366 71),Z4408,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1074,Z5165,Z1074,Z1074⟩,⟨(R u107 Z2240 107),Z5763,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u128 (R u126 Z3304 126) 128)⟩,⟨⟨(R u28 Z554 28),(R (R Z4739 u36 36) u100 100),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1358,Z5316,Z1358,Z1358⟩,⟨(R Z2478 u64 64),Z6714,(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3614⟩,⟨⟨(R u7 Z707 7),Z4865,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1757,(R (R Z5446 u36 36) u100 100),Z1757,Z1757⟩,⟨Z2668,Z6923,Z2668,Z2668⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3874,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z758,Z4901,Z758,Z758⟩,⟨Z1899,Z5483,Z1899,Z1899⟩,⟨Z2707,Z7081,Z2707,Z2707⟩⟩,⟨⟨Z292,Z4189,Z292,Z292⟩,⟨Z969,Z5044,Z969,Z969⟩,⟨(R Z2081 u100 100),(R (R Z5687 u36 36) u100 100),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u57 Z2939 57),Z7672,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z458,Z4524,Z458,Z458⟩,⟨(R u7 Z1145 7),Z5201,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2304,Z5818,Z2304,Z2304⟩,Z3390⟩,⟨⟨(R Z595 u92 92),(R (R Z4772 u36 36) u100 100),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u28 Z1410 28),(R (R Z5361 u36 36) u100 100),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u121 Z2548 121),Z6784,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3976,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z808 u96 96),Z4945,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R Z1949 u54 54),Z5504,(R Z1949 u54 54),(R Z1949 u54 54)⟩,⟨Z2764,Z7288,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z320 71),Z4269,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1003,Z5082,Z1003,Z1003⟩,⟨Z2159,Z5711,Z2159,Z2159⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7786,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z485,Z4632,Z485,Z485⟩,⟨(R u32 Z1193 32),(R (R Z5250 u36 36) u100 100),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u62 Z2354 62),Z5840,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3458⟩,⟨⟨Z635,Z4799,Z635,Z635⟩,⟨(R (R Z1499 u89 89) u125 125),Z5390,(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,⟨Z2629,Z6830,Z2629,Z2629⟩,Z3757⟩⟩,⟨⟨⟨Z162,Z4058,Z162,Z162⟩,⟨(R u82 Z899 82),(R (R Z4991 u36 36) u100 100),(R u82 Z899 82),(R u82 Z899 82)⟩,⟨(R u7 Z1987 7),Z5561,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2857,Z7441,Z2857,Z2857⟩⟩,⟨⟨(R u7 Z338 7),Z4330,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1047,(R (R Z5131 u36 36) u100 100),Z1047,Z1047⟩,⟨(R u107 Z2225 107),Z5738,(R u107 Z2225 107),(R u107 Z2225 107)⟩,(R u128 Z3114 128)⟩,⟨⟨(R u107 Z523 107),Z4688,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u57 Z1239 57),Z5287,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u107 Z2432 107),Z5869,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3545⟩,⟨⟨(R Z677 u30 30),(R (R Z4846 u36 36) u100 100),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u32 (R u28 Z1612 28) 32),Z5409,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨Z2656,Z6888,Z2656,Z2656⟩,Z3800⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4114,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u82 Z916 82),Z5013,(R u82 Z916 82),(R u82 Z916 82)⟩,⟨(R u71 Z2023 71),(R (R Z5659 u36 36) u100 100),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z2902 u54 54) u64 64),Z7587,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4474 u36 36) u100 100),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R Z1098 u18 18) u30 30) u54 54),Z5170,(R (R (R Z1098 u18 18) u30 30) u54 54),(R (R (R Z1098 u18 18) u30 30) u54 54)⟩,⟨Z2255,Z5768,Z2255,Z2255⟩,Z3322⟩,⟨⟨(R u28 Z560 28),Z4746,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1386,Z5321,Z1386,Z1386⟩,⟨Z2487,Z6728,Z2487,Z2487⟩,Z3642⟩,⟨⟨(R u7 Z716 7),Z4879,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1761 u97 97) u100 100),(R (R Z5450 u36 36) u100 100),(R (R Z1761 u97 97) u100 100),(R (R Z1761 u97 97) u100 100)⟩,⟨Z2675,Z6970,Z2675,Z2675⟩,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3840,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z725 7),Z4885,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1789 u36 36) u43 43),Z5457,(R (R Z1789 u36 36) u43 43),(R (R Z1789 u36 36) u43 43)⟩,⟨(R Z2687 u36 36),Z7008,(R Z2687 u36 36),(R Z2687 u36 36)⟩⟩,⟨⟨Z247,(R (R Z4142 u36 36) u100 100),Z247,Z247⟩,⟨Z942,Z5018,Z942,Z942⟩,⟨(R Z2055 u36 36),(R (R Z5666 u36 36) u100 100),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u128 Z2912 128),Z7613,(R u128 Z2912 128),(R u128 Z2912 128)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4490 u36 36) u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1105,Z5180,Z1105,Z1105⟩,⟨(R u107 Z2271 107),Z5774,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3353⟩,⟨⟨Z573,Z4754,Z573,Z573⟩,⟨(R (R Z1391 u89 89) u92 92),Z5333,(R (R Z1391 u89 89) u92 92),(R (R Z1391 u89 89) u92 92)⟩,⟨(R u128 Z2499 128),Z6752,(R u128 Z2499 128),(R u128 Z2499 128)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3879,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z780,Z4914,Z780,Z780⟩,⟨(R Z1920 u97 97),Z5489,(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨Z2719,Z7164,Z2719,Z2719⟩⟩,⟨⟨Z298,Z4228,Z298,Z298⟩,⟨(R u28 Z978 28),Z5052,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u121 Z2115 121),(R (R Z5694 u36 36) u100 100),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2947 57),Z7701,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z472,Z4562,Z472,Z472⟩,⟨(R u71 Z1161 71),Z5206,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2319 u61 61),Z5824,(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3428⟩,⟨⟨Z602,Z4781,Z602,Z602⟩,⟨Z1461,Z5368,Z1461,Z1461⟩,⟨(R (R Z2582 u18 18) u54 54),Z6809,(R (R Z2582 u18 18) u54 54),(R (R Z2582 u18 18) u54 54)⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3996,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u82 (R u65 Z840 65) 82),(R (R Z4954 u36 36) u100 100),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨Z1963,(R (R Z5527 u36 36) u100 100),Z1963,Z1963⟩,⟨(R Z2771 u125 125),Z7342,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z326 71),Z4286,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1015,(R (R Z5090 u36 36) u100 100),Z1015,Z1015⟩,⟨(R (R Z2183 u110 110) u122 122),Z5725,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨(R u121 Z3046 121),Z7812,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z490,Z4650,Z490,Z490⟩,⟨Z1215,Z5258,Z1215,Z1215⟩,⟨(R u62 Z2364 62),Z5847,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3503⟩,⟨⟨Z647,Z4808,Z647,Z647⟩,⟨(R u63 (R u32 Z1563 32) 63),Z5395,(R u63 (R u32 Z1563 32) 63),(R u63 (R u32 Z1563 32) 63)⟩,⟨Z2640,Z6850,Z2640,Z2640⟩,Z3763⟩⟩,⟨⟨⟨Z181,(R (R Z4076 u36 36) u100 100),Z181,Z181⟩,⟨(R u82 Z905 82),(R (R Z4997 u36 36) u100 100),(R u82 Z905 82),(R u82 Z905 82)⟩,⟨(R u7 Z1996 7),Z5572,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2874,Z7460,Z2874,Z2874⟩⟩,⟨⟨(R u7 Z343 7),Z4358,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1056,(R (R Z5136 u36 36) u100 100),Z1056,Z1056⟩,⟨(R u107 Z2233 107),Z5744,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u63 Z3231 63)⟩,⟨⟨(R u107 Z538 107),Z4714,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R (R Z1313 u18 18) u30 30),Z5299,(R (R Z1313 u18 18) u30 30),(R (R Z1313 u18 18) u30 30)⟩,⟨Z2454,Z6341,Z2454,Z2454⟩,Z3574⟩,⟨⟨Z689,Z4856,Z689,Z689⟩,⟨(R u1 Z1666 1),(R (R Z5419 u36 36) u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2661,Z6894,Z2661,Z2661⟩,Z3808⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3860,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u71 Z740 71),Z4890,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1814 u97 97) u100 100),Z5466,(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨Z2693,Z7066,Z2693,Z2693⟩⟩,⟨⟨Z270,Z4170,Z270,Z270⟩,⟨Z950,Z5032,Z950,Z950⟩,⟨Z2071,(R (R Z5670 u36 36) u100 100),Z2071,Z2071⟩,⟨(R u128 Z2922 128),Z7631,(R u128 Z2922 128),(R u128 Z2922 128)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4498 u36 36) u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1129,Z5188,Z1129,Z1129⟩,⟨Z2280,Z5779,Z2280,Z2280⟩,Z3372⟩,⟨⟨Z581,Z4760,Z581,Z581⟩,⟨(R u32 (R u28 Z1399 28) 32),(R (R Z5353 u36 36) u100 100),(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨(R u57 Z2509 57),Z6760,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3668⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3883,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z795,Z4927,Z795,Z795⟩,⟨Z1924,Z5494,Z1924,Z1924⟩,⟨(R (R Z2741 u54 54) u61 61),Z7198,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z308 7),Z4248,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u28 Z988 28),Z5071,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u121 Z2128 121),(R (R Z5699 u36 36) u100 100),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2961 121),Z7723,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z478,Z4572,Z478,Z478⟩,⟨(R u71 Z1169 71),Z5215,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2339,Z5829,Z2339,Z2339⟩,Z3446⟩,⟨⟨Z621,Z4788,Z621,Z621⟩,⟨(R (R Z1471 u30 30) u61 61),Z5374,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u82 Z2602 82),Z6816,(R u82 Z2602 82),(R u82 Z2602 82)⟩,Z3733⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4012,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u65 Z853 65),Z4959,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1974 u110 110) u118 118),Z5536,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u63 Z2830 63),Z7366,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u71 Z330 71),Z4298,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1027,Z5100,Z1027,Z1027⟩,⟨(R u107 Z2217 107),Z5729,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R u121 Z3059 121),Z7841,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z499,Z4660,Z499,Z499⟩,⟨Z1227,Z5270,Z1227,Z1227⟩,⟨Z2401,Z5854,Z2401,Z2401⟩,Z3519⟩,⟨⟨Z652,(R (R Z4838 u36 36) u100 100),Z652,Z652⟩,⟨(R Z1600 u96 96),Z5400,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2645,Z6866,Z2645,Z2645⟩,Z3780⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4092,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u82 Z909 82),Z5002,(R u82 Z909 82),(R u82 Z909 82)⟩,⟨(R u71 Z2012 71),Z5579,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2878,Z7484,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z363 71),Z4392,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1070,Z5153,Z1070,Z1070⟩,⟨(R u107 Z2237 107),Z5750,(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨Z551,Z4733,Z551,Z551⟩,⟨(R u28 Z1346 28),Z5308,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2472,Z6585,Z2472,Z2472⟩,Z3595⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z4862,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1729,Z5429,Z1729,Z1729⟩,⟨Z2665,Z6898,Z2665,Z2665⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3866,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z748 71),Z4896,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1894,Z5471,Z1894,Z1894⟩,⟨Z2701,Z7078,Z2701,Z2701⟩⟩,⟨⟨Z289,Z4180,Z289,Z289⟩,⟨Z964,Z5037,Z964,Z964⟩,⟨(R Z2078 u100 100),(R (R Z5683 u36 36) u100 100),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u57 Z2935 57),Z7654,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z452,(R (R Z4506 u36 36) u100 100),Z452,Z452⟩,⟨(R u7 Z1139 7),Z5197,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2294 u100 100),Z5784,(R Z2294 u100 100),(R Z2294 u100 100)⟩,Z3385⟩,⟨⟨Z590,Z4766,Z590,Z590⟩,⟨(R u32 (R u28 Z1405 28) 32),(R (R Z5358 u36 36) u100 100),(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨(R u121 Z2538 121),Z6770,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z3927 u36 36) u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z805 u96 96),Z4941,(R Z805 u96 96),(R Z805 u96 96)⟩,⟨Z1937,Z5499,Z1937,Z1937⟩,⟨Z2757,Z7258,Z2757,Z2757⟩⟩,⟨⟨(R u7 Z317 7),Z4260,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u82 Z999 82),Z5078,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z2147,(R (R Z5705 u36 36) u100 100),Z2147,Z2147⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7775,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z482,Z4622,Z482,Z482⟩,⟨(R u71 Z1175 71),Z5233,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2346 u110 110) u125 125),Z5835,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3454⟩,⟨⟨Z629,Z4793,Z629,Z629⟩,⟨(R (R (R Z1496 u89 89) u94 94) u125 125),Z5378,(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R (R Z1496 u89 89) u94 94) u125 125)⟩,⟨Z2619,Z6822,Z2619,Z2619⟩,Z3739⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4032,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u82 Z894 82),Z4969,(R u82 Z894 82),(R u82 Z894 82)⟩,⟨(R u7 Z1981 7),Z5548,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2852,Z7397,Z2852,Z2852⟩⟩,⟨⟨Z334,Z4316,Z334,Z334⟩,⟨Z1041,Z5113,Z1041,Z1041⟩,⟨(R u107 Z2222 107),Z5734,(R u107 Z2222 107),(R u107 Z2222 107)⟩,(R u28 Z3091 28)⟩,⟨⟨(R Z518 u43 43),Z4668,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R Z1232 u96 96),Z5274,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R Z2423 u43 43),Z5860,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3528⟩,⟨⟨Z663,(R (R Z4843 u36 36) u100 100),Z663,Z663⟩,⟨(R (R Z1604 u96 96) u127 127),Z5405,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨Z2651,Z6884,Z2651,Z2651⟩,Z3789⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4106,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u82 Z913 82),Z5008,(R u82 Z913 82),(R u82 Z913 82)⟩,⟨(R u71 Z2019 71),(R (R Z5655 u36 36) u100 100),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2897,Z7577,Z2897,Z2897⟩⟩,⟨⟨(R u71 Z367 71),Z4412,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1075,Z5167,Z1075,Z1075⟩,⟨(R u107 Z2241 107),Z5764,(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u128 (R (R Z3315 u96 96) u127 127) 128)⟩,⟨⟨Z555,Z4741,Z555,Z555⟩,⟨Z1367,Z5317,Z1367,Z1367⟩,⟨(R Z2480 u64 64),Z6715,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3615⟩,⟨⟨(R u7 Z710 7),Z4866,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1758,(R (R Z5447 u36 36) u100 100),Z1758,Z1758⟩,⟨Z2670,Z6931,Z2670,Z2670⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3875,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u32 Z770 32),Z4905,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨Z1900,Z5484,Z1900,Z1900⟩,⟨(R Z2713 u100 100),Z7146,(R Z2713 u100 100),(R Z2713 u100 100)⟩⟩,⟨⟨Z293,Z4190,Z293,Z293⟩,⟨Z970,Z5045,Z970,Z970⟩,⟨(R Z2082 u100 100),(R (R Z5689 u36 36) u100 100),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u57 Z2940 57),Z7677,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z459,Z4532,Z459,Z459⟩,⟨(R u7 Z1146 7),Z5202,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2310,Z5819,Z2310,Z2310⟩,Z3422⟩,⟨⟨(R Z596 u92 92),Z4774,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u32 (R u28 Z1411 28) 32),Z5363,(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,⟨(R u121 Z2551 121),Z6789,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3979,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z809 u96 96),Z4946,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R Z1950 u54 54),Z5506,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R (R Z2766 u118 118) u125 125),Z7298,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z321 71),Z4272,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1006,Z5083,Z1006,Z1006⟩,⟨Z2161,Z5712,Z2161,Z2161⟩,⟨(R u57 Z3020 57),Z7790,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z486,Z4636,Z486,Z486⟩,⟨(R u32 Z1197 32),(R (R Z5251 u36 36) u100 100),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u62 Z2356 62),Z5841,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3469⟩,⟨⟨Z638,(R (R Z4801 u36 36) u100 100),Z638,Z638⟩,⟨Z1553,Z5391,Z1553,Z1553⟩,⟨Z2632,Z6833,Z2632,Z2632⟩,Z3758⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4060,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u82 Z901 82),(R (R Z4992 u36 36) u100 100),(R u82 Z901 82),(R u82 Z901 82)⟩,⟨(R u7 Z1990 7),Z5564,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2858,Z7456,Z2858,Z2858⟩⟩,⟨⟨(R u7 Z339 7),Z4340,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1049,(R (R Z5132 u36 36) u100 100),Z1049,Z1049⟩,⟨(R u107 Z2226 107),Z5739,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R (R Z3121 u92 92) u122 122)⟩,⟨⟨Z525,Z4696,Z525,Z525⟩,⟨(R u57 Z1242 57),Z5290,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u107 Z2434 107),Z6029,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3547⟩,⟨⟨(R Z678 u30 30),(R (R Z4847 u36 36) u100 100),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R u32 Z1614 32),Z5410,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2657,Z6889,Z2657,Z2657⟩,Z3801⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4116,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z917,Z5014,Z917,Z917⟩,⟨Z2030,(R (R Z5660 u36 36) u100 100),Z2030,Z2030⟩,⟨(R (R Z2904 u54 54) u64 64),Z7602,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨Z386,(R (R Z4476 u36 36) u100 100),Z386,Z386⟩,⟨(R (R Z1100 u30 30) u54 54),Z5174,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2258,Z5769,Z2258,Z2258⟩,Z3326⟩,⟨⟨(R u28 Z563 28),Z4747,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1387,Z5322,Z1387,Z1387⟩,⟨(R u128 Z2488 128),Z6731,(R u128 Z2488 128),(R u128 Z2488 128)⟩,Z3644⟩,⟨⟨(R u7 Z719 7),Z4880,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1762 u97 97) u100 100),(R (R Z5451 u36 36) u100 100),(R (R Z1762 u97 97) u100 100),(R (R Z1762 u97 97) u100 100)⟩,⟨Z2677,Z6971,Z2677,Z2677⟩,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3854,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z733 71),Z4886,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1790 u36 36) u43 43),Z5458,(R (R Z1790 u36 36) u43 43),(R (R Z1790 u36 36) u43 43)⟩,⟨(R Z2689 u36 36),Z7021,(R Z2689 u36 36),(R Z2689 u36 36)⟩⟩,⟨⟨Z265,(R (R Z4144 u36 36) u100 100),Z265,Z265⟩,⟨Z943,Z5019,Z943,Z943⟩,⟨Z2058,(R (R Z5667 u36 36) u100 100),Z2058,Z2058⟩,⟨(R u128 Z2913 128),Z7617,(R u128 Z2913 128),(R u128 Z2913 128)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4492 u36 36) u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u82 Z1108 82),Z5181,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u107 Z2272 107),Z5775,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3355⟩,⟨⟨Z576,(R (R Z4756 u36 36) u100 100),Z576,Z576⟩,⟨(R Z1393 u89 89),Z5334,(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨(R u128 Z2500 128),Z6755,(R u128 Z2500 128),(R u128 Z2500 128)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3880,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z785,Z4919,Z785,Z785⟩,⟨Z1921,Z5490,Z1921,Z1921⟩,⟨Z2731,Z7167,Z2731,Z2731⟩⟩,⟨⟨(R u7 Z304 7),Z4236,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u28 Z979 28),Z5057,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R u121 Z2119 121),(R (R Z5695 u36 36) u100 100),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R u57 Z2948 57) u61 61),Z7702,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z473,Z4564,Z473,Z473⟩,⟨(R u71 Z1163 71),(R (R Z5210 u36 36) u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2320 u61 61),Z5825,(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3430⟩,⟨⟨Z605,Z4782,Z605,Z605⟩,⟨Z1464,Z5369,Z1464,Z1464⟩,⟨(R (R Z2585 u18 18) u54 54),Z6811,(R (R Z2585 u18 18) u54 54),(R (R Z2585 u18 18) u54 54)⟩,Z3713⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R (R Z4002 u36 36) u100 100),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u82 (R u65 Z843 65) 82),Z4955,(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨(R (R Z1971 u110 110) u118 118),(R (R Z5528 u36 36) u100 100),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2825,Z7344,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z327 71),Z4288,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1021 u92 92),Z5092,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R (R Z2185 u110 110) u122 122),Z5726,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7822,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z491,Z4652,Z491,Z491⟩,⟨Z1220,Z5262,Z1220,Z1220⟩,⟨(R u62 Z2365 62),Z5848,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3505⟩,⟨⟨Z649,Z4811,Z649,Z649⟩,⟨(R u63 Z1566 63),Z5397,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2642,Z6852,Z2642,Z2642⟩,Z3775⟩⟩,⟨⟨⟨Z184,Z4080,Z184,Z184⟩,⟨(R u82 Z906 82),(R (R Z4998 u36 36) u100 100),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R u7 Z1997 7),Z5573,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2875 u127 127),Z7463,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u7 Z344 7),Z4362,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1058,Z5149,Z1058,Z1058⟩,⟨(R u107 Z2234 107),Z5745,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z540,Z4716,Z540,Z540⟩,⟨(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122),Z5300,(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122),(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122)⟩,⟨Z2459,Z6345,Z2459,Z2459⟩,Z3589⟩,⟨⟨(R Z699 u94 94),Z4857,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u1 Z1672 1),Z5423,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2662,Z6895,Z2662,Z2662⟩,Z3809⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3861,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u71 Z742 71),Z4891,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1871,Z5467,Z1871,Z1871⟩,⟨Z2694,Z7071,Z2694,Z2694⟩⟩,⟨⟨Z271,Z4172,Z271,Z271⟩,⟨Z952,Z5033,Z952,Z952⟩,⟨Z2072,(R (R Z5680 u36 36) u100 100),Z2072,Z2072⟩,⟨Z2923,Z7634,Z2923,Z2923⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4500 u36 36) u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1132 7),Z5190,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2281,Z5780,Z2281,Z2281⟩,Z3373⟩,⟨⟨Z583,Z4761,Z583,Z583⟩,⟨(R u32 (R u28 Z1400 28) 32),(R (R Z5355 u36 36) u100 100),(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨(R u57 Z2512 57),Z6761,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3670⟩⟩,⟨⟨⟨Z35,Z3884,Z35,Z35⟩,⟨Z797,Z4929,Z797,Z797⟩,⟨Z1925,Z5495,Z1925,Z1925⟩,⟨(R (R Z2743 u54 54) u61 61),Z7199,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z314 7),Z4253,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z989,Z5073,Z989,Z989⟩,⟨Z2136,(R (R Z5700 u36 36) u100 100),Z2136,Z2136⟩,⟨(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),Z7728,(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125)⟩⟩,⟨⟨Z479,Z4574,Z479,Z479⟩,⟨(R u71 Z1171 71),Z5218,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2342 u110 110) u125 125),Z5830,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3449⟩,⟨⟨Z625,Z4789,Z625,Z625⟩,⟨(R (R Z1472 u30 30) u61 61),Z5375,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2607 u118 118) u122 122),Z6817,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,Z3735⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4020,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u65 Z856 65),Z4960,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1975 u110 110) u118 118),Z5543,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u63 Z2836 63),Z7367,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u71 Z331 71),Z4302,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1028,(R (R Z5103 u36 36) u100 100),Z1028,Z1028⟩,⟨(R u107 Z2219 107),Z5730,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7844,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z514,Z4662,Z514,Z514⟩,⟨(R Z1229 u96 96),Z5271,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u63 Z2404 63),Z5855,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3521⟩,⟨⟨Z653,(R (R Z4839 u36 36) u100 100),Z653,Z653⟩,⟨(R (R Z1601 u96 96) u127 127),Z5401,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨Z2646,Z6868,Z2646,Z2646⟩,Z3782⟩⟩,⟨⟨⟨(R Z191 u100 100),Z4096,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R u82 Z910 82),Z5005,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R u71 Z2013 71),Z5582,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2884,Z7487,Z2884,Z2884⟩⟩,⟨⟨(R u71 Z364 71),Z4396,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1072,Z5154,Z1072,Z1072⟩,⟨(R u107 Z2238 107),Z5761,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u128 (R u126 Z3301 126) 128)⟩,⟨⟨(R u28 Z552 28),Z4735,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u28 Z1347 28),Z5310,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R Z2475 u64 64),Z6597,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3596⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z4863,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1755,(R (R Z5443 u36 36) u100 100),Z1755,Z1755⟩,⟨Z2666,Z6899,Z2666,Z2666⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3868,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u71 Z749 71),Z4898,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1895,Z5481,Z1895,Z1895⟩,⟨Z2703,Z7079,Z2703,Z2703⟩⟩,⟨⟨Z290,Z4182,Z290,Z290⟩,⟨Z966,Z5038,Z966,Z966⟩,⟨(R Z2079 u100 100),(R (R Z5684 u36 36) u100 100),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u57 Z2936 57),Z7658,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z453,(R (R Z4508 u36 36) u100 100),Z453,Z453⟩,⟨(R u7 Z1141 7),Z5198,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2295,Z5786,Z2295,Z2295⟩,Z3386⟩,⟨⟨(R Z593 u92 92),Z4768,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u32 (R u28 Z1406 28) 32),(R (R Z5359 u36 36) u100 100),(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨(R u121 Z2542 121),Z6772,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3966,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z806,Z4942,Z806,Z806⟩,⟨(R Z1945 u54 54),Z5501,(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨Z2758,Z7263,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4266 u36 36) u100 100),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u82 Z1000 82),Z5080,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z2151,Z5709,Z2151,Z2151⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7779,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z483,Z4624,Z483,Z483⟩,⟨Z1177,(R (R Z5247 u36 36) u100 100),Z1177,Z1177⟩,⟨(R Z2347 u125 125),Z5838,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3455⟩,⟨⟨Z631,Z4795,Z631,Z631⟩,⟨(R (R Z1497 u94 94) u125 125),Z5379,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2620,Z6823,Z2620,Z2620⟩,Z3753⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4042,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u82 Z895 82),Z4971,(R u82 Z895 82),(R u82 Z895 82)⟩,⟨(R u7 Z1984 7),Z5549,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2854,Z7435,Z2854,Z2854⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4322 u36 36) u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1044,(R (R Z5128 u36 36) u100 100),Z1044,Z1044⟩,⟨(R u107 Z2223 107),Z5735,(R u107 Z2223 107),(R u107 Z2223 107)⟩,(R Z3092 u64 64)⟩,⟨⟨(R Z519 u43 43),Z4680,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R Z1233 u96 96),Z5275,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u107 Z2428 107),Z5864,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3531⟩,⟨⟨(R Z675 u30 30),(R (R Z4844 u36 36) u100 100),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R Z1605 u127 127),Z5406,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2652,Z6885,Z2652,Z2652⟩,Z3793⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4108,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u82 Z914 82),Z5009,(R u82 Z914 82),(R u82 Z914 82)⟩,⟨(R u71 Z2021 71),(R (R Z5656 u36 36) u100 100),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z2899 u54 54) u64 64),Z7581,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z368 71),Z4416,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1076,Z5168,Z1076,Z1076⟩,⟨Z2242,Z5765,Z2242,Z2242⟩,Z3318⟩,⟨⟨(R u28 Z556 28),Z4743,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1384,Z5319,Z1384,Z1384⟩,⟨Z2485,Z6722,Z2485,Z2485⟩,Z3619⟩,⟨⟨(R u7 Z713 7),Z4876,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1759 u97 97) u100 100),(R (R Z5448 u36 36) u100 100),(R (R Z1759 u97 97) u100 100),(R (R Z1759 u97 97) u100 100)⟩,⟨Z2671,Z6937,Z2671,Z2671⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3876,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z771,Z4907,Z771,Z771⟩,⟨Z1905,Z5485,Z1905,Z1905⟩,⟨Z2714,Z7147,Z2714,Z2714⟩⟩,⟨⟨Z294,(R (R Z4208 u36 36) u100 100),Z294,Z294⟩,⟨(R u28 Z975 28),Z5047,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z2083,(R (R Z5690 u36 36) u100 100),Z2083,Z2083⟩,⟨(R u57 Z2941 57),Z7681,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z467,Z4536,Z467,Z467⟩,⟨(R u7 Z1148 7),Z5203,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2313,Z5820,Z2313,Z2313⟩,Z3424⟩,⟨⟨(R Z597 u92 92),Z4776,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u32 (R u28 Z1412 28) 32),Z5365,(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,⟨(R Z2556 u97 97),Z6790,(R Z2556 u97 97),(R Z2556 u97 97)⟩,Z3707⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3986,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R Z810 u96 96),Z4947,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1951,(R (R Z5522 u36 36) u100 100),Z1951,Z1951⟩,⟨(R (R Z2767 u118 118) u125 125),Z7325,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z322 71),Z4274,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u82 Z1008 82),Z5084,(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨Z2162,Z5713,Z2162,Z2162⟩,⟨(R u57 Z3022 57),Z7795,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z487,Z4638,Z487,Z487⟩,⟨(R u32 Z1200 32),(R (R Z5252 u36 36) u100 100),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u62 Z2358 62),Z5843,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3498⟩,⟨⟨Z641,Z4803,Z641,Z641⟩,⟨(R u32 Z1554 32),Z5392,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2633,Z6834,Z2633,Z2633⟩,Z3759⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4064,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u82 Z902 82),(R (R Z4994 u36 36) u100 100),(R u82 Z902 82),(R u82 Z902 82)⟩,⟨(R u7 Z1992 7),Z5566,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2863,Z7457,Z2863,Z2863⟩⟩,⟨⟨(R u7 Z340 7),Z4344,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1051,(R (R Z5133 u36 36) u100 100),Z1051,Z1051⟩,⟨(R u107 Z2228 107),Z5740,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u62 Z3189 62)⟩,⟨⟨(R u107 Z526 107),Z4700,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R u57 Z1248 57),Z5292,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u107 Z2438 107),Z6041,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3550⟩,⟨⟨Z679,Z4851,Z679,Z679⟩,⟨(R u32 (R u28 Z1623 28) 32),Z5412,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨Z2658,Z6890,Z2658,Z2658⟩,Z3803⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4124,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z938,Z5015,Z938,Z938⟩,⟨Z2044,(R (R Z5661 u36 36) u100 100),Z2044,Z2044⟩,⟨(R u128 Z2909 128),Z7603,(R u128 Z2909 128),(R u128 Z2909 128)⟩⟩,⟨⟨Z387,(R (R Z4484 u36 36) u100 100),Z387,Z387⟩,⟨(R (R (R Z1101 u18 18) u30 30) u54 54),Z5175,(R (R (R Z1101 u18 18) u30 30) u54 54),(R (R (R Z1101 u18 18) u30 30) u54 54)⟩,⟨Z2261,Z5770,Z2261,Z2261⟩,Z3328⟩,⟨⟨Z564,Z4748,Z564,Z564⟩,⟨(R (R Z1388 u89 89) u92 92),Z5323,(R (R Z1388 u89 89) u92 92),(R (R Z1388 u89 89) u92 92)⟩,⟨Z2489,Z6733,Z2489,Z2489⟩,Z3645⟩,⟨⟨(R u7 Z720 7),Z4881,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1765,(R (R Z5452 u36 36) u100 100),Z1765,Z1765⟩,⟨Z2679,Z6973,Z2679,Z2679⟩,Z3835⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33458 ok33458)
