import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s42190 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3350935) (lf 8191264189316566958122) (lf 90117)) (node (lf 12282306727) (lf 1116985075021316136) (lf 12282306727) (lf 12282306727)) (node (lf 1777861) (lf 15704342618) (lf 1777861) (lf 1777861)) (node (lf 131407411765419) (lf 1130500274902138922) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 95118293049477) (lf 3244399) (lf 95118293049477) (lf 95118293049477)) (node (lf 90673421238057828838834188) (lf 9150593961442522431532) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12544308434414017740820) (lf 8634085149367948017748) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 974931) (lf 7453151213295266594824) (lf 974931) (lf 974931))) (node (node (lf 118209782145171) (lf 16107044875) (lf 118209782145171) (lf 118209782145171)) (node (lf 3691405335) (lf 1117015860944044084) (lf 3691405335) (lf 3691405335)) (node (lf 12765696389844702937114) (lf 1080990362862747750) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 2056379) (lf 7305766414088694906892) (lf 2056379) (lf 2056379))) (node (node (lf 6375596059) (lf 6862963506918730334248) (lf 6375596059) (lf 6375596059)) (node (lf 12819325111) (lf 1053942376819408950) (lf 12819325111) (lf 12819325111)) (node (lf 55531981545509) (lf 1130514567077117972) (lf 55531981545509) (lf 55531981545509)) (node (lf 3211543) (lf 7453250302382673575962) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1597603) (lf 3391821) (lf 8191246185913173721150) (lf 1597603)) (node (lf 3288670245) (lf 8633895976193365557292) (lf 3288670245) (lf 3288670245)) (node (lf 15705145547) (lf 131956831289446) (lf 15705145547) (lf 15705145547)) (node (lf 7315693613) (lf 1103500667773452336) (lf 7315693613) (lf 7315693613))) (node (node (lf 9961593097067841011718) (lf 3408249) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 8707655931444491223180) (lf 918834384642424884) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 65427317907527) (lf 1035945568885227606) (lf 65427317907527) (lf 65427317907527)) (node (lf 2023635) (lf 7969849198544423469064) (lf 2023635) (lf 2023635))) (node (node (lf 118757994446984) (lf 1080992560946429959) (lf 118757994446984) (lf 118757994446984)) (node (lf 1107989974220161174) (lf 837769592289312822) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 52232909938767) (lf 1130480481410842632) (lf 52232909938767) (lf 52232909938767)) (node (lf 1941693) (lf 1071933684510949388) (lf 1941693) (lf 1941693))) (node (node (lf 2886000675) (lf 100066832859176) (lf 2886000675) (lf 2886000675)) (node (lf 15235342531) (lf 8412634134196832010298) (lf 15235342531) (lf 15235342531)) (node (lf 61029942616135) (lf 1130494776270176282) (lf 61029942616135) (lf 61029942616135)) (node (lf 3277089) (lf 7453223284083444187168) (lf 3277089) (lf 3277089)))) (node (node (node (lf 13221568645) (lf 3440987) (lf 8781623067663315697738) (lf 13221568645)) (node (lf 96768366002312) (lf 126455380754476) (lf 96768366002312) (lf 96768366002312)) (node (lf 8707854107422429315212) (lf 8855401037858544992332) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 69826572574823) (lf 1103492972534120516) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 14161191059) (lf 3408255) (lf 14161191059) (lf 14161191059)) (node (lf 62125695672361) (lf 737332) (lf 62125695672361) (lf 62125695672361)) (node (lf 9076798001593970114710) (lf 1053965465221333082) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023543) (lf 7010429357724455305228) (lf 2023543) (lf 2023543))) (node (node (lf 12483518610) (lf 1080949679992504348) (lf 12483518610) (lf 12483518610)) (node (lf 32439015923739) (lf 7822338321638029361206) (lf 32439015923739) (lf 32439015923739)) (node (lf 193520556818520) (lf 1130525561388253192) (lf 193520556818520) (lf 193520556818520)) (node (lf 3187075) (lf 7453178242589612261398) (lf 3187075) (lf 3187075))) (node (node (lf 1351717) (lf 116559507521576) (lf 1351717) (lf 1351717)) (node (lf 125908377182403) (lf 1080966173606936634) (lf 125908377182403) (lf 125908377182403)) (node (lf 1108016365720846534) (lf 1130493677161185312) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3309867) (lf 972865487422292000) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1188972292462395396) (lf 3506533) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1053944578930204834) (lf 8265096202707324796972) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 5704933443) (lf 9150639015030982262860) (lf 5704933443) (lf 5704933443)) (node (lf 62129856946225) (lf 138002266128458) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 14295408787) (lf 837769590141796359) (lf 14295408787) (lf 14295408787)) (node (lf 12282388643) (lf 116554273030196) (lf 12282388643) (lf 12282388643)) (node (lf 16711885015) (lf 9150639026026098540640) (lf 16711885015) (lf 16711885015)) (node (lf 16577650871) (lf 8191048000041778364428) (lf 16577650871) (lf 16577650871))) (node (node (lf 103914654638221) (lf 117658213859356) (lf 103914654638221) (lf 103914654638221)) (node (lf 4094124061) (lf 9150548930943806783542) (lf 4094124061) (lf 4094124061)) (node (lf 6913024067) (lf 1103489670241091596) (lf 6913024067) (lf 6913024067)) (node (lf 3260681) (lf 8191210135125922136086) (lf 3260681) (lf 3260681))) (node (node (lf 125905424130181) (lf 954855488435683368) (lf 125905424130181) (lf 125905424130181)) (node (lf 12027664488512300269574) (lf 126458065109076) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 13282196222757368004648) (lf 1130514568150859812) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3178809) (lf 7453367402570055188518) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 155659) (lf 3195205) (lf 1071950177185366058) (lf 155659)) (node (lf 127005875298467) (lf 918828887084269612) (lf 127005875298467) (lf 127005875298467)) (node (lf 118760544960648) (lf 125359358771296) (lf 118760544960648) (lf 118760544960648)) (node (lf 9224444023324234301610) (lf 909820591069544490) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 94568470126724) (lf 3375473) (lf 94568470126724) (lf 94568470126724)) (node (lf 97318390292621) (lf 9150611975841031946284) (lf 97318390292621) (lf 97318390292621)) (node (lf 9003002018649834406084) (lf 9150611997831264501844) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1007667) (lf 7969687068957837836296) (lf 1007667) (lf 1007667))) (node (node (lf 14563860629) (lf 1053954470104891403) (lf 14563860629) (lf 14563860629)) (node (lf 7986405415) (lf 1117018059967332404) (lf 7986405415) (lf 7986405415)) (node (lf 15101304989) (lf 1117021358905032810) (lf 15101304989) (lf 15101304989)) (node (lf 1711434936395595836) (lf 7453367388276404027404) (lf 1711434936395595836) (lf 1711434936395595836))) (node (node (lf 1318945) (lf 8633850937998068514856) (lf 1318945) (lf 1318945)) (node (lf 5033730115) (lf 112162668904506) (lf 5033730115) (lf 5033730115)) (node (lf 107598678076773038304280612) (lf 1130491477466808342) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3326231) (lf 7453340374375221149722) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1409359877) (lf 3375445) (lf 8191264200311683235902) (lf 1409359877)) (node (lf 7046766629) (lf 102266124582956) (lf 7046766629) (lf 7046766629)) (node (lf 59928551710733) (lf 136355146301546) (lf 59928551710733) (lf 59928551710733)) (node (lf 15906726093) (lf 1130511271360757822) (lf 15906726093) (lf 15906726093))) (node (node (lf 2214731785) (lf 3506553) (lf 2214731785) (lf 2214731785)) (node (lf 1450155) (lf 1026920777309929524) (lf 1450155) (lf 1450155)) (node (lf 103367511405016791359471638) (lf 8855446079352376918102) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2056371) (lf 7969903241739952013320) (lf 2056371) (lf 2056371))) (node (node (lf 50031738724379) (lf 6715371533333206204444) (lf 50031738724379) (lf 50031738724379)) (node (lf 3691421737) (lf 837769594705231926) (lf 3691421737) (lf 3691421737)) (node (lf 69825364418639) (lf 1130491476527284232) (lf 69825364418639) (lf 69825364418639)) (node (lf 69826975227967) (lf 7453205263087864905748) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 6644129827) (lf 8264961092519480180776) (lf 6644129827) (lf 6644129827)) (node (lf 1613893) (lf 963872583295090746) (lf 1613893) (lf 1613893)) (node (lf 61029808365607) (lf 1130511268944838682) (lf 61029808365607) (lf 61029808365607)) (node (lf 3195173) (lf 7969759139746015428640) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11074183301) (lf 3244383) (lf 1071978764487688286) (lf 11074183301)) (node (lf 58827831877675) (lf 11543756844) (lf 58827831877675) (lf 58827831877675)) (node (lf 6375989319) (lf 1053954470105006156) (lf 6375989319) (lf 6375989319)) (node (lf 69826438324303) (lf 1130525565414785092) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 12013756563) (lf 3539327) (lf 12013756563) (lf 12013756563)) (node (lf 11216124826914660876304) (lf 15704342580) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 66526963769431) (lf 1080990361923141722) (lf 66526963769431) (lf 66526963769431)) (node (lf 8121147447) (lf 7969660049559096819724) (lf 8121147447) (lf 8121147447))) (node (node (lf 33537319477275) (lf 7527091322972686172188) (lf 33537319477275) (lf 33537319477275)) (node (lf 103916399648923) (lf 8633995060882726027318) (lf 103916399648923) (lf 103916399648923)) (node (lf 15101321437) (lf 1130484879725854732) (lf 15101321437) (lf 15101321437)) (node (lf 3252619) (lf 7969714098252183502870) (lf 3252619) (lf 3252619))) (node (node (lf 29140078370853) (lf 125355600674856) (lf 29140078370853) (lf 29140078370853)) (node (lf 15369674949) (lf 13690945612) (lf 15369674949) (lf 15369674949)) (node (lf 1108016365720617126) (lf 1130507970812559392) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3522861) (lf 792723701350400036) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1384585) (lf 3424615) (lf 1384585) (lf 1384585)) (node (lf 26941055131661) (lf 954857687458938924) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107586627) (lf 1117004866230616140) (lf 6107586627) (lf 6107586627)) (node (lf 13577312605488510992432) (lf 134704670769240) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14295408773) (lf 12482723847) (lf 14295408773) (lf 14295408773)) (node (lf 837769598262853778) (lf 117653784674356) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 16711885013) (lf 8855473108646722584676) (lf 16711885013) (lf 16711885013)) (node (lf 13872496543863466164312) (lf 8191093036038052151308) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 6936696433977169445004) (lf 126454307012636) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12685107373) (lf 1116992771199811638) (lf 12685107373) (lf 12685107373)) (node (lf 15772459235) (lf 1130514566540247052) (lf 15772459235) (lf 15772459235)) (node (lf 3244301) (lf 8781541974282720559126) (lf 3244301) (lf 3244301))) (node (node (lf 8412490009117514285188) (lf 1116985074618417192) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 98531217821735768159698950) (lf 14228111444) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61030211084363) (lf 1130500274633703462) (lf 61030211084363) (lf 61030211084363)) (node (lf 3309881) (lf 7969903258232626429990) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 548883) (lf 3260743) (lf 7453376415266868084784) (lf 548883)) (node (lf 2751782949) (lf 1116987273641361452) (lf 2751782949) (lf 2751782949)) (node (lf 58829979607107) (lf 136354475212896) (lf 58829979607107) (lf 58829979607107)) (node (lf 7584194667) (lf 1130522265135022122) (lf 7584194667) (lf 7584194667))) (node (node (lf 918828892453707908) (lf 3482023) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 97318390243469) (lf 1035922480751755308) (lf 97318390243469) (lf 97318390243469)) (node (lf 9003002018649834291348) (lf 1035944470984310868) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 111830139851395718072385586) (lf 7453223270889304653832) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10805747849) (lf 1008923970718318603) (lf 10805747849) (lf 10805747849)) (node (lf 65425170161703) (lf 126452293746740) (lf 65425170161703) (lf 65425170161703)) (node (lf 1826911) (lf 137999447662624) (lf 1826911) (lf 1826911)) (node (lf 2056381) (lf 7969903243938975268876) (lf 2056381) (lf 2056381))) (node (node (lf 10625756950164884652048) (lf 837761893560385576) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 6644392003) (lf 123157785346106) (lf 6644392003) (lf 6644392003)) (node (lf 130307497435301) (lf 1130500273559961622) (lf 130307497435301) (lf 130307497435301)) (node (lf 3277083) (lf 7453376403172240179226) (lf 3277083) (lf 3277083)))) (node (node (node (lf 2483134469) (lf 3490133) (lf 972881980096708670) (lf 2483134469)) (node (lf 7046766601) (lf 8855274919476792344620) (lf 7046766601) (lf 7046766601)) (node (lf 1495254455082844172) (lf 16644030584) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 16175177901) (lf 1130514569895690302) (lf 16175177901) (lf 16175177901))) (node (node (lf 1543675923) (lf 3391869) (lf 1543675923) (lf 1543675923)) (node (lf 1400999) (lf 100064014286900) (lf 1400999) (lf 1400999)) (node (lf 122609976533143) (lf 1035945570495938646) (lf 122609976533143) (lf 122609976533143)) (node (lf 9224480056518695862450) (lf 972852293282758664) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 85232590831888008332066826) (lf 9150341751067296202780) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 171527438237736) (lf 12214550582) (lf 171527438237736) (lf 171527438237736)) (node (lf 105785658223678075989245982) (lf 1130507969201946632) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 14093884496544902529086) (lf 7453250299084138692628) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12013838499) (lf 819747499614322728) (lf 12013838499) (lf 12013838499)) (node (lf 55531042086981) (lf 1008908579568877626) (lf 55531042086981) (lf 55531042086981)) (node (lf 108203214782563847118798918) (lf 909811795379175450) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3227943) (lf 7453367399271520305184) (lf 3227943) (lf 3227943)))) (node (node (node (lf 73735) (lf 3408225) (lf 73735) (lf 73735)) (node (lf 10994736881380117200906) (lf 8265060173910305767468) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1843405) (lf 8634103159368411021388) (lf 1843405) (lf 1843405)) (node (lf 13503584176538450182222) (lf 1130514570432561222) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 46731190509587) (lf 11543085063) (lf 46731190509587) (lf 46731190509587)) (node (lf 16174686377) (lf 112156226453556) (lf 16174686377) (lf 16174686377)) (node (lf 14564384981) (lf 128651317035098) (lf 14564384981) (lf 14564384981)) (node (lf 7986798679) (lf 7010438364923710062604) (lf 7986798679) (lf 7986798679))) (node (node (lf 10478020867438799962132) (lf 8855256896282189807644) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 9224227824150620029098) (lf 8486457137089800208438) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15101321377) (lf 738667312957390860) (lf 15101321377) (lf 15101321377)) (node (lf 3326211) (lf 7453232285785140805654) (lf 3326211) (lf 3326211))) (node (node (lf 88253503491431971867082756) (lf 136350717116456) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 117111747289221) (lf 128656551526476) (lf 117111747289221) (lf 117111747289221)) (node (lf 57731273498665) (lf 1130534359092019232) (lf 57731273498665) (lf 57731273498665)) (node (lf 3260721) (lf 8191327236412815376420) (lf 3260721) (lf 3260721)))) (node (node (node (lf 614411) (lf 3309929) (lf 614411) (lf 614411)) (node (lf 33538124898317) (lf 9150548925446248644652) (lf 33538124898317) (lf 33538124898317)) (node (lf 14430134467) (lf 8855401042256591503444) (lf 14430134467) (lf 14430134467)) (node (lf 17248952559) (lf 138003608305758) (lf 17248952559) (lf 17248952559))) (node (node (lf 10256632915856606773254) (lf 14362001419) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 4094074917) (lf 117656200593460) (lf 4094074917) (lf 4094074917)) (node (lf 1843417) (lf 9150639028225121796196) (lf 1843417) (lf 1843417)) (node (lf 136905708437720) (lf 8191102043237306908684) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 8117414155484147122316) (lf 10470015004) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564735) (lf 8855446061760190873654) (lf 1564735) (lf 1564735)) (node (lf 15504007363) (lf 1130534357749841932) (lf 15504007363) (lf 15504007363)) (node (lf 3244303) (lf 8191327228716233981974) (lf 3244303) (lf 3244303))) (node (node (lf 1368103) (lf 9150611973642008690728) (lf 1368103) (lf 1368103)) (node (lf 127008023044291) (lf 126458199326806) (lf 127008023044291) (lf 127008023044291)) (node (lf 59930564976683) (lf 909818392046288934) (lf 59930564976683) (lf 59930564976683)) (node (lf 3473723) (lf 999890383721447462) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1335429) (lf 3260747) (lf 8191327243009885143088) (lf 1335429)) (node (lf 57727649128487) (lf 7822239236948668891180) (lf 57727649128487) (lf 57727649128487)) (node (lf 99740291233317385788735498) (lf 131956697071716) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584194661) (lf 1130507971886301232) (lf 7584194661) (lf 7584194661))) (node (node (lf 647185) (lf 3473779) (lf 647185) (lf 647185)) (node (lf 103915460010125) (lf 9150666019036560490540) (lf 103915460010125) (lf 103915460010125)) (node (lf 48934106587159) (lf 9150666041026793046100) (lf 48934106587159) (lf 48934106587159)) (node (lf 2007251) (lf 7453250292487068925960) (lf 2007251) (lf 2007251))) (node (node (lf 87970997764232) (lf 128649974726663) (lf 87970997764232) (lf 87970997764232)) (node (lf 135802505322647) (lf 1117024657037197364) (lf 135802505322647) (lf 135802505322647)) (node (lf 53332690034719) (lf 138001997799494) (lf 53332690034719) (lf 53332690034719)) (node (lf 2105533) (lf 8191327223218675843084) (lf 2105533) (lf 2105533))) (node (node (lf 15033704604) (lf 92365016956968) (lf 15033704604) (lf 15033704604)) (node (lf 14161584323) (lf 131953878499386) (lf 14161584323) (lf 14161584323)) (node (lf 9003074083391570215076) (lf 1130525562327777302) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3522845) (lf 8781559990880253329434) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630814725) (lf 3490135) (lf 8781623065464292442182) (lf 4630814725)) (node (lf 792726454291169416) (lf 117659287601196) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 13758931085) (lf 8634031101774372962380) (lf 13758931085) (lf 13758931085)) (node (lf 1957999) (lf 138001460822078) (lf 1957999) (lf 1957999))) (node (node (lf 5570256915) (lf 3506557) (lf 5570256915) (lf 5570256915)) (node (lf 1958055) (lf 102263037575220) (lf 1958055) (lf 1958055)) (node (lf 8191327264458147414166) (lf 9150666042126304673878) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 958517) (lf 6051198665889813790732) (lf 958517) (lf 958517))) (node (node (lf 102265051635858) (lf 9150359765465805717532) (lf 102265051635858) (lf 102265051635858)) (node (lf 34638710399003) (lf 128655075131446) (lf 34638710399003) (lf 34638710399003)) (node (lf 15034212566) (lf 1103492968507588616) (lf 15034212566) (lf 15034212566)) (node (lf 17249018081) (lf 7453367392674450538516) (lf 17249018081) (lf 17249018081))) (node (node (lf 15235080355) (lf 8633913988392851816488) (lf 15235080355) (lf 15235080355)) (node (lf 14295802051) (lf 1035930177333149754) (lf 14295802051) (lf 14295802051)) (node (lf 127008828350631) (lf 1130522264061280282) (lf 127008828350631) (lf 127008828350631)) (node (lf 3162411) (lf 7969903254934091546656) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1122313) (lf 3375461) (lf 1122313) (lf 1122313)) (node (lf 129204227498147) (lf 8855355984270085161004) (lf 129204227498147) (lf 129204227498147)) (node (lf 16107962572) (lf 8634112166567665778764) (lf 16107962572) (lf 16107962572)) (node (lf 16040943847) (lf 1130534361642156102) (lf 16040943847) (lf 16040943847))) (node (node (lf 10182836931262867980292) (lf 1080958476085461003) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 3691421747) (lf 1080976068271767604) (lf 3691421747) (lf 3691421747)) (node (lf 136904298930391) (lf 9150612004428334268512) (lf 136904298930391) (lf 136904298930391)) (node (lf 16712130775) (lf 6272586616372495335436) (lf 16712130775) (lf 16712130775))) (node (node (lf 88521223397517) (lf 8633913981795782049820) (lf 88521223397517) (lf 88521223397517)) (node (lf 9224227823600260169882) (lf 963870381855916086) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1859683) (lf 792710508083281932) (lf 1859683) (lf 1859683)) (node (lf 3383707) (lf 7969786155846221561878) (lf 3383707) (lf 3383707))) (node (node (lf 125905424130211) (lf 8855355982071061905448) (lf 125905424130211) (lf 125905424130211)) (node (lf 1630279) (lf 117661971955796) (lf 1630279) (lf 1630279)) (node (lf 66528037642341) (lf 1130507971080994852) (lf 66528037642341) (lf 66528037642341)) (node (lf 3424565) (lf 7305766428382346068006) (lf 3424565) (lf 3424565)))) (node (node (node (lf 80999653353768227677749252) (lf 3441003) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 33538393350157) (lf 1116987273641672748) (lf 33538393350157) (lf 33538393350157)) (node (lf 46734814781461) (lf 1035944469373599828) (lf 46734814781461) (lf 46734814781461)) (node (lf 1153054011731837104) (lf 138004682096744) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 84023517546408279781031942) (lf 15301640203) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 93091568025196665124454420) (lf 131948912263220) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 52232909840411) (lf 8855491124144743727206) (lf 52232909840411) (lf 52232909840411)) (node (lf 1007723) (lf 8191120057635816423436) (lf 1007723) (lf 1007723))) (node (node (lf 4228128799) (lf 9150611967044938924060) (lf 4228128799) (lf 4228128799)) (node (lf 1432179320012849182) (lf 8855473083357955145782) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 8634112179769926238370) (lf 1130494775867523092) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3178773) (lf 7969714100451206758426) (lf 3178773) (lf 3178773))) (node (node (lf 10847144912192706764806) (lf 9150638995239772962856) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 13356277897) (lf 14362329174) (lf 13356277897) (lf 13356277897)) (node (lf 109412288176133265261609002) (lf 1130522264866586662) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3211583) (lf 7969849217236121141290) (lf 3211583) (lf 3211583)))))) (node (node (node (node (node (lf 155653) (lf 3547567) (lf 909820590197129258) (lf 155653)) (node (lf 15503532199) (lf 819749693805723692) (lf 15503532199) (lf 15503532199)) (node (lf 1613961) (lf 16107044954) (lf 1613961) (lf 1613961)) (node (lf 129207851638955) (lf 1130507971483648042) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 112710479093893) (lf 3285391) (lf 112710479093893) (lf 112710479093893)) (node (lf 90673421238059478307602444) (lf 1008900882987483180) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12544308436063486509076) (lf 8855446078252865290324) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 974899) (lf 7453160220494521352200) (lf 974899) (lf 974899))) (node (node (lf 117659959222418) (lf 16643981319) (lf 117659959222418) (lf 117659959222418)) (node (lf 4228309031) (lf 123153758814260) (lf 4228309031) (lf 4228309031)) (node (lf 12765696388194831515674) (lf 1117019159881777254) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1007725) (lf 7453340366678639755276) (lf 1007725) (lf 1007725))) (node (node (lf 4228112407) (lf 94569274638376) (lf 4228112407) (lf 4228112407)) (node (lf 12819316918) (lf 9150666024534118629430) (lf 12819316918) (lf 12819316918)) (node (lf 57731139018789) (lf 1130525562193559572) (lf 57731139018789) (lf 57731139018789)) (node (lf 3227927) (lf 7969759136447480545306) (lf 3227927) (lf 3227927)))) (node (node (node (lf 106663500726404) (lf 3457357) (lf 891817186803892286) (lf 106663500726404)) (node (lf 26940786647049) (lf 8855256905078282829868) (lf 26940786647049) (lf 26940786647049)) (node (lf 128656552321218) (lf 136354877866086) (lf 128656552321218) (lf 128656552321218)) (node (lf 7315497005) (lf 1130525564072607792) (lf 7315497005) (lf 7315497005))) (node (node (lf 1140957193) (lf 3424633) (lf 1140957193) (lf 1140957193)) (node (lf 8707709976289488486540) (lf 954863182198259764) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 52232641372183) (lf 1080981565830021206) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023603) (lf 7453367386077380771848) (lf 2023603) (lf 2023603))) (node (node (lf 118757994430600) (lf 1080992560946429963) (lf 118757994430600) (lf 118757994430600)) (node (lf 1107986125593821334) (lf 8486340043499488362550) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 69825364451415) (lf 1130484879457419272) (lf 69825364451415) (lf 69825364451415)) (node (lf 1810621) (lf 7453160227091591118868) (lf 1810621) (lf 1810621))) (node (node (lf 3422871587) (lf 7527091329569755938856) (lf 3422871587) (lf 3422871587)) (node (lf 14161633475) (lf 8486421110491804434490) (lf 14161633475) (lf 14161633475)) (node (lf 61029942616103) (lf 1130496975293464602) (lf 61029942616103) (lf 61029942616103)) (node (lf 3293473) (lf 7969732118148251156512) (lf 3293473) (lf 3293473)))) (node (node (node (lf 10000375941) (lf 3473755) (lf 1071967769371410506) (lf 10000375941)) (node (lf 96768365985928) (lf 128654404042796) (lf 96768365985928) (lf 96768365985928)) (node (lf 5302214727) (lf 9150548943038434689100) (lf 5302214727) (lf 5302214727)) (node (lf 62129856897103) (lf 1130514570298343492) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 10403111059) (lf 3441023) (lf 10403111059) (lf 10403111059)) (node (lf 62125695672337) (lf 15033172020) (lf 62125695672337) (lf 62125695672337)) (node (lf 1777753) (lf 1117015860944044122) (lf 1777753) (lf 1777753)) (node (lf 8523817079) (lf 7231790286609372577804) (lf 8523817079) (lf 8523817079))) (node (node (lf 1286173) (lf 1116978477548339228) (lf 1286173) (lf 1286173)) (node (lf 94905178124558541550665770) (lf 918834385582129206) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1585320401457315872) (lf 137997836943368) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3195139) (lf 7969687076654419230742) (lf 3195139) (lf 3195139))) (node (node (lf 29140078338083) (lf 117659019165736) (lf 29140078338083) (lf 29140078338083)) (node (lf 14295867589) (lf 1116994970625966138) (lf 14295867589) (lf 14295867589)) (node (lf 1108016365720846502) (lf 1130494776672829472) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3375405) (lf 7453232293481722200100) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1188972292932182022) (lf 3539301) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 1417261) (lf 8486457131592242069548) (lf 1417261) (lf 1417261)) (node (lf 5704933395) (lf 1053954471447314508) (lf 5704933395) (lf 5704933395)) (node (lf 62129856913457) (lf 1130534361910591562) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 117108525670547) (lf 12214255623) (lf 117108525670547) (lf 117108525670547)) (node (lf 12282388627) (lf 1008922871206674484) (lf 12282388627) (lf 12282388627)) (node (lf 15101272277) (lf 1053965466563592288) (lf 15101272277) (lf 15101272277)) (node (lf 2039929) (lf 8781343810401557757964) (lf 2039929) (lf 2039929))) (node (node (lf 121506840682637) (lf 10469720092) (lf 121506840682637) (lf 121506840682637)) (node (lf 4094074925) (lf 963870384271835190) (lf 4094074925) (lf 4094074925)) (node (lf 7181459523) (lf 1130512367516958732) (lf 7181459523) (lf 7181459523)) (node (lf 3293449) (lf 7453367393773962166294) (lf 3293449) (lf 3293449))) (node (node (lf 125905692565637) (lf 8265105207707556298792) (lf 125905692565637) (lf 125905692565637)) (node (lf 12027736546106338197510) (lf 128657088397396) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13282196226605860044840) (lf 1130525563267301412) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3211577) (lf 7453376409769309945894) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 286731) (lf 3162439) (lf 7453340386469849055280) (lf 286731)) (node (lf 15503646887) (lf 94564040212524) (lf 15503646887) (lf 15503646887)) (node (lf 1663051) (lf 126458870415456) (lf 1663051) (lf 1663051)) (node (lf 9224435015574619766954) (lf 1103492970789290026) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 112160656171140) (lf 3408241) (lf 112160656171140) (lf 112160656171140)) (node (lf 95119232770189) (lf 8634112148975479734316) (lf 95119232770189) (lf 95119232770189)) (node (lf 9003002018649834406036) (lf 8634112170965712289876) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 811091) (lf 7453205256490795139080) (lf 811091) (lf 811091))) (node (node (lf 10805764233) (lf 1080976068271767563) (lf 10805764233) (lf 10805764233)) (node (lf 7986405399) (lf 1053968763756265524) (lf 7986405399) (lf 7986405399)) (node (lf 14832804045) (lf 1117024657439916144) (lf 14832804045) (lf 14832804045)) (node (lf 2105595) (lf 7453376395475658784780) (lf 2105595) (lf 2105595))) (node (node (lf 53328528793629) (lf 8855211866882985787432) (lf 53328528793629) (lf 53328528793629)) (node (lf 5033746499) (lf 116560715481146) (lf 5033746499) (lf 5033746499)) (node (lf 107598678076771388835266596) (lf 1130493676490096662) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3162395) (lf 7969849208440028119066) (lf 3162395) (lf 3162395)))) (node (node (node (lf 2483101701) (lf 3391829) (lf 909831585313407038) (lf 2483101701)) (node (lf 3288670217) (lf 7896044227642150830124) (lf 3288670217) (lf 3288670217)) (node (lf 1495254455082893380) (lf 15704506474) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 15906726061) (lf 1130512370872401982) (lf 15906726061) (lf 15906726061))) (node (node (lf 3288473609) (lf 3187075) (lf 3288473609) (lf 3288473609)) (node (lf 1450151) (lf 1035927976698888244) (lf 1450151) (lf 1450151)) (node (lf 122610110881991) (lf 9150593984532266614870) (lf 122610110881991) (lf 122610110881991)) (node (lf 1859795) (lf 8191264170624869285896) (lf 1859795) (lf 1859795))) (node (node (lf 32437673615379) (lf 92369446043676) (lf 32437673615379) (lf 32437673615379)) (node (lf 8120623157) (lf 112162400469046) (lf 8120623157) (lf 8120623157)) (node (lf 105784551419033653416149022) (lf 1130494775062216712) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 69826975096895) (lf 7969714097152671875092) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 87650737709102135901454371) (lf 8633895973994342301736) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 46734412128323) (lf 1035930175722438714) (lf 46734412128323) (lf 46734412128323)) (node (lf 56631493189671) (lf 1130512368456482842) (lf 56631493189671) (lf 56631493189671)) (node (lf 3227941) (lf 7453277327278972731424) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13221666949) (lf 3277151) (lf 13221666949) (lf 13221666949)) (node (lf 10994520700901422022666) (lf 7822338316140471222316) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 7449731143) (lf 1117004865827717196) (lf 7449731143) (lf 7449731143)) (node (lf 69826438291535) (lf 134703328591940) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 14161240211) (lf 10469212167) (lf 14161240211) (lf 14161240211)) (node (lf 1369155862660448272) (lf 16107044916) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 66526963769429) (lf 126452293746778) (lf 66526963769429) (lf 66526963769429)) (node (lf 8523800679) (lf 8191020978444014092300) (lf 8523800679) (lf 8523800679))) (node (node (lf 15944730714125) (lf 8412535038512355262492) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015911276699) (lf 8855355989767643299894) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101321433) (lf 1130485979237498892) (lf 15101321433) (lf 15101321433)) (node (lf 3260675) (lf 7453223278585886048278) (lf 3260675) (lf 3260675))) (node (node (lf 55528357437477) (lf 126455112319016) (lf 55528357437477) (lf 55528357437477)) (node (lf 14295801989) (lf 123158993305676) (lf 14295801989) (lf 14295801989)) (node (lf 9076870067985174806694) (lf 1130512368859136032) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3178801) (lf 7453340379872779288612) (lf 3178801) (lf 3178801)))) (node (node (node (lf 106507) (lf 3457383) (lf 106507) (lf 106507)) (node (lf 59926672416811) (lf 8486466138791496826924) (lf 59926672416811) (lf 59926672416811)) (node (lf 14430150867) (lf 8265105231896812109908) (lf 14430150867) (lf 14430150867)) (node (lf 1657386792662171696) (lf 118755511042136) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 117108525670533) (lf 12482723851) (lf 117108525670533) (lf 117108525670533)) (node (lf 4094074931) (lf 1008923970718318644) (lf 4094074931) (lf 4094074931)) (node (lf 1777877) (lf 9150621013826612281444) (lf 1777877) (lf 1777877)) (node (lf 1153058410315284696) (lf 738667311682322444) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 8117288054694580748428) (lf 128653330300956) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12685107357) (lf 100064014581814) (lf 12685107357) (lf 12685107357)) (node (lf 15369789635) (lf 999876090942701580) (lf 15369789635) (lf 15369789635)) (node (lf 3293453) (lf 7969903249436533407766) (lf 3293453) (lf 3293453))) (node (node (lf 1026913085091496068) (lf 92367433187368) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 14430036163) (lf 14362034262) (lf 14430036163) (lf 14430036163)) (node (lf 61030211084331) (lf 1130507971215212582) (lf 61030211084331) (lf 61030211084331)) (node (lf 3359035) (lf 8191264187117543702566) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 548899) (lf 3293511) (lf 7969903263730184568880) (lf 548899)) (node (lf 22542605918217) (lf 94566456131628) (lf 22542605918217) (lf 22542605918217)) (node (lf 99739700883462732043010058) (lf 15033417824) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7315742821) (lf 1130525563669954602) (lf 7315742821) (lf 7315742821))) (node (node (lf 139275) (lf 3359091) (lf 139275) (lf 139275)) (node (lf 130304007577765) (lf 8855491092258906521644) (lf 130304007577765) (lf 130304007577765)) (node (lf 1761367) (lf 8855491114249139077204) (lf 1761367) (lf 1761367)) (node (lf 2023669) (lf 738665112659066888) (lf 2023669) (lf 2023669))) (node (node (lf 14563942549) (lf 1035945568885194763) (lf 14563942549) (lf 14563942549)) (node (lf 105015642841239) (lf 1080992560946430004) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332690034775) (lf 137999716098084) (lf 53332690034775) (lf 53332690034775)) (node (lf 2105589) (lf 8191264172823892541452) (lf 2105589) (lf 2105589))) (node (node (lf 10625756950164884652048) (lf 11274715176) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 97322144410151951708749891) (lf 125356808634426) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1099008066820260036) (lf 1130507970141470742) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3293467) (lf 7969903251635556663322) (lf 3293467) (lf 3293467)))) (node (node (node (lf 4630618117) (lf 3539285) (lf 1071961172301643838) (lf 4630618117)) (node (lf 97318121824421) (lf 9150422824656682041388) (lf 97318121824421) (lf 97318121824421)) (node (lf 13758980293) (lf 954875277229064268) (lf 13758980293) (lf 13758980293)) (node (lf 15906676941) (lf 1130522266477199422) (lf 15906676941) (lf 15906676941))) (node (node (lf 1812111379) (lf 3416479) (lf 1812111379) (lf 1812111379)) (node (lf 1564843) (lf 12482723892) (lf 1564843) (lf 1564843)) (node (lf 135804653068439) (lf 8855491115348650704982) (lf 135804653068439) (lf 135804653068439)) (node (lf 991349) (lf 5534689831825006821388) (lf 991349) (lf 991349))) (node (node (lf 85232590957989897477251082) (lf 6715389547731715719196) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 171531867439144) (lf 123157516910646) (lf 171531867439144) (lf 171531867439144)) (node (lf 15034212566) (lf 1103489669972656136) (lf 15034212566) (lf 15034212566)) (node (lf 14093884496544902398014) (lf 7453277320681902964756) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 15235063971) (lf 102265856147496) (lf 15235063971) (lf 15235063971)) (node (lf 46734412128261) (lf 9150611983537613340730) (lf 46734412128261) (lf 46734412128261)) (node (lf 108203214782563847118798886) (lf 1130514567479771162) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3260711) (lf 7969876233336327274528) (lf 3260711) (lf 3260711)))) (node (node (node (lf 188423) (lf 3440993) (lf 188423) (lf 188423)) (node (lf 12550774955) (lf 8412634126500250615852) (lf 12550774955) (lf 12550774955)) (node (lf 1974477) (lf 8855464088253328293964) (lf 1974477) (lf 1974477)) (node (lf 132507192090855) (lf 1130522267014070342) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 46732801122323) (lf 11543085067) (lf 46732801122323) (lf 46732801122323)) (node (lf 132503030833321) (lf 1026932871938015284) (lf 132503030833321) (lf 132503030833321)) (node (lf 136903762043093) (lf 1117024657037197402) (lf 136903762043093) (lf 136903762043093)) (node (lf 7986798647) (lf 7453160222693544607756) (lf 7986798647) (lf 7986798647))) (node (node (lf 10478020865789331144716) (lf 102265050841116) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 9224227824150620029082) (lf 8634031089679745056822) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15101304993) (lf 1130493675819008012) (lf 15101304993) (lf 15101304993)) (node (lf 3350935) (lf 7453250300183650320406) (lf 3350935) (lf 3350935))) (node (node (lf 88255274378863047984037892) (lf 11275321384) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125907840311429) (lf 131955086458956) (lf 125907840311429) (lf 125907840311429)) (node (lf 66528037642343) (lf 1130494776941264932) (lf 66528037642343) (lf 66528037642343)) (node (lf 3309873) (lf 972867686445547556) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1155085) (lf 3342697) (lf 1155085) (lf 1155085)) (node (lf 59926403964941) (lf 963864886713696300) (lf 59926403964941) (lf 59926403964941)) (node (lf 14430134419) (lf 9150548947436481200212) (lf 14430134419) (lf 14430134419)) (node (lf 141303419363505) (lf 1071978764957499486) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10256777031044682629126) (lf 737287) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 4094074901) (lf 123151745499188) (lf 4094074901) (lf 4094074901)) (node (lf 16711950553) (lf 9150666049822886068324) (lf 16711950553) (lf 16711950553)) (node (lf 140754200461528) (lf 7010528436916257636364) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 8117414157133615890572) (lf 918820091930968092) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 34638576148511) (lf 1008906380545622070) (lf 34638576148511) (lf 34638576148511)) (node (lf 15504007331) (lf 1130485979774369812) (lf 15504007331) (lf 15504007331)) (node (lf 3260687) (lf 972859989864153110) (lf 3260687) (lf 3260687))) (node (node (lf 56628540153895) (lf 8855473075661373751336) (lf 56628540153895) (lf 56628540153895)) (node (lf 126458200121538) (lf 128657222615126) (lf 126458200121538) (lf 126458200121538)) (node (lf 61030076801099) (lf 1103492970520854566) (lf 61030076801099) (lf 61030076801099)) (node (lf 3506491) (lf 8781650069469870669862) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1597573) (lf 3293515) (lf 7453367415764194721854) (lf 1597573)) (node (lf 2751782921) (lf 819749696221659180) (lf 2751782921) (lf 2751782921)) (node (lf 129206375243971) (lf 136354743648356) (lf 129206375243971) (lf 129206375243971)) (node (lf 7584194637) (lf 1103489672657010736) (lf 7584194637) (lf 7584194637))) (node (node (lf 253963) (lf 3506547) (lf 253963) (lf 253963)) (node (lf 130303739076749) (lf 1080958477025542188) (lf 130303739076749) (lf 130303739076749)) (node (lf 52232775721031) (lf 1080980467258097748) (lf 52232775721031) (lf 52232775721031)) (node (lf 2007219) (lf 7453277314084833198088) (lf 2007219) (lf 2007219))) (node (node (lf 972865490509791368) (lf 8456454155) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 135801968320663) (lf 131949851967540) (lf 135801968320663) (lf 135801968320663)) (node (lf 69825498701911) (lf 138002266234954) (lf 69825498701911) (lf 69825498701911)) (node (lf 2007277) (lf 972854492306014220) (lf 2007277) (lf 2007277))) (node (node (lf 1335331) (lf 1116985074618105896) (lf 1335331) (lf 1335331)) (node (lf 15235326147) (lf 136351925076026) (lf 15235326147) (lf 15235326147)) (node (lf 1099008066820014244) (lf 1130534358420930582) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3178785) (lf 8191327230915257237530) (lf 3178785) (lf 3178785)))) (node (node (node (lf 9463472261) (lf 3277145) (lf 999907975907491910) (lf 9463472261)) (node (lf 96768366002340) (lf 11543461932) (lf 96768366002340) (lf 96768366002340)) (node (lf 14832738445) (lf 8855392030659290234956) (lf 14832738445) (lf 14832738445)) (node (lf 62129856929895) (lf 1103512763341062206) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 10134659219) (lf 3539325) (lf 10134659219) (lf 10134659219)) (node (lf 1958079) (lf 13690830900) (lf 1958079) (lf 1958079)) (node (lf 9076798002144061571222) (lf 1080981566769725526) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2040053) (lf 6124985642184786214924) (lf 2040053) (lf 2040053))) (node (node (lf 10470252690) (lf 774704906270769180) (lf 10470252690) (lf 10470252690)) (node (lf 33539064422427) (lf 131953610063926) (lf 33539064422427) (lf 33539064422427)) (node (lf 1827030) (lf 909801899774525448) (lf 1827030) (lf 1827030)) (node (lf 17248952545) (lf 8191264177221939052564) (lf 17248952545) (lf 17248952545))) (node (node (lf 12013887651) (lf 9150422822457658785832) (lf 12013887651) (lf 12013887651)) (node (lf 15369543875) (lf 8855491099955487916090) (lf 15369543875) (lf 15369543875)) (node (lf 135805726941383) (lf 1130525562596212762) (lf 135805726941383) (lf 135805726941383)) (node (lf 3195179) (lf 8191264183819008819232) (lf 3195179) (lf 3195179)))) (node (node (node (lf 9740061023700435124228) (lf 3391845) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 129205167038635) (lf 9150503889449974857772) (lf 129205167038635) (lf 129205167038635)) (node (lf 1728595) (lf 9150621000632472748108) (lf 1728595) (lf 1728595)) (node (lf 131957436268774) (lf 1130522267282505802) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 10182981046450943836164) (lf 1116987273641295883) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 3959857203) (lf 1117004865827602484) (lf 3959857203) (lf 3959857203)) (node (lf 15101272279) (lf 9150621011627589025888) (lf 15101272279) (lf 15101272279)) (node (lf 16712130743) (lf 7010456379322219577356) (lf 16712130743) (lf 16712130743))) (node (node (lf 86322065875085) (lf 837755301054070812) (lf 86322065875085) (lf 86322065875085)) (node (lf 1548349) (lf 8486466144289054965814) (lf 1548349) (lf 1548349)) (node (lf 6913040483) (lf 792710508485935116) (lf 6913040483) (lf 6913040483)) (node (lf 3178761) (lf 7305766419586253045782) (lf 3178761) (lf 3178761))) (node (node (lf 125905692565667) (lf 7896161319033439420456) (lf 125905692565667) (lf 125905692565667)) (node (lf 56630151012419) (lf 14227816532) (lf 56630151012419) (lf 56630151012419)) (node (lf 62129454227497) (lf 1130512369127571492) (lf 62129454227497) (lf 62129454227497)) (node (lf 3473717) (lf 7453340380972290916390) (lf 3473717) (lf 3473717)))) (node (node (node (lf 81000833945388945089052676) (lf 3457387) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 59926672416781) (lf 94566456442924) (lf 59926672416781) (lf 59926672416781)) (node (lf 48933972254741) (lf 1053958868151517268) (lf 48933972254741) (lf 48933972254741)) (node (lf 974965) (lf 5460866824533992112136) (lf 974965) (lf 974965))) (node (node (lf 12282159251) (lf 15435874315) (lf 12282159251) (lf 12282159251)) (node (lf 1499191) (lf 8456454196) (lf 1499191) (lf 1499191)) (node (lf 50033349713947) (lf 9150639029324633423974) (lf 50033349713947) (lf 50033349713947)) (node (lf 1007707) (lf 8781415867995595816972) (lf 1007707) (lf 1007707))) (node (node (lf 6375612447) (lf 8634112140179386712092) (lf 6375612447) (lf 6375612447)) (node (lf 1432213954964701214) (lf 1035927978309894198) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 1876069) (lf 1130496974890811412) (lf 1876069) (lf 1876069)) (node (lf 3195157) (lf 7453223280784909303834) (lf 3195157) (lf 3195157))) (node (node (lf 10847144912192639614982) (lf 1053934680238014504) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1777863) (lf 15033172058) (lf 1777863) (lf 1777863)) (node (lf 109412288176133265261412394) (lf 1130525563401519142) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3244351) (lf 7453367404769078444074) (lf 3244351) (lf 3244351)))))) (node (node (node (node (node (lf 286725) (lf 3457347) (lf 8781559999676346351658) (lf 286725)) (node (lf 127005875314855) (lf 837764092583641132) (lf 127005875314855) (lf 127005875314855)) (node (lf 14564237449) (lf 16643981402) (lf 14564237449) (lf 14564237449)) (node (lf 9224444023324234498250) (lf 1130511270018580522) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 112711552835717) (lf 3309935) (lf 112711552835717) (lf 112711552835717)) (node (lf 97318390292645) (lf 8634103141776224976940) (lf 97318390292645) (lf 97318390292645)) (node (lf 119311307415701) (lf 9150593983432754987092) (lf 119311307415701) (lf 119311307415701)) (node (lf 1007715) (lf 7969669054559328321544) (lf 1007715) (lf 1007715))) (node (node (lf 10805764245) (lf 16643981323) (lf 10805764245) (lf 10805764245)) (node (lf 4228309015) (lf 1053967664244621364) (lf 4228309015) (lf 4228309015)) (node (lf 15101305045) (lf 9150666053121420951658) (lf 15101305045) (lf 15101305045)) (node (lf 1007677) (lf 7969849200743446724620) (lf 1007677) (lf 1007677))) (node (node (lf 6375596055) (lf 8412490009113151242280) (lf 6375596055) (lf 6375596055)) (node (lf 1597507) (lf 1080963974583681078) (lf 1597507) (lf 1597507)) (node (lf 59930162274341) (lf 1130534358286712852) (lf 59930162274341) (lf 59930162274341)) (node (lf 3277079) (lf 7453277323980437848090) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1089541) (lf 3490125) (lf 8781541996272953114686) (lf 1089541)) (node (lf 57727649128485) (lf 9150404810258172526636) (lf 57727649128485) (lf 57727649128485)) (node (lf 15705137346) (lf 15436071014) (lf 15705137346) (lf 15705137346)) (node (lf 16175177963) (lf 138000521297968) (lf 16175177963) (lf 16175177963))) (node (node (lf 2214731789) (lf 3449251) (lf 2214731789) (lf 2214731789)) (node (lf 8707709974640019669132) (lf 963870381587218484) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 103367511432038939215151174) (lf 1117010363385856086) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2056419) (lf 7453376393276635529224) (lf 2056419) (lf 2056419))) (node (node (lf 1269787) (lf 1117021358502264843) (lf 1269787) (lf 1269787)) (node (lf 1107989974220062870) (lf 8633913996089433210934) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 69825364451407) (lf 1130485978969063432) (lf 69825364451407) (lf 69825364451407)) (node (lf 9445858999802391134396) (lf 7453178241490100633620) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 6644097059) (lf 7896026211044618059816) (lf 6644097059) (lf 6644097059)) (node (lf 15235375299) (lf 9150503897146556252218) (lf 15235375299) (lf 15235375299)) (node (lf 65427989127207) (lf 1130500273828397082) (lf 65427989127207) (lf 65427989127207)) (node (lf 3424547) (lf 7453232291282698944544) (lf 3424547) (lf 3424547)))) (node (node (node (lf 11074117765) (lf 3490139) (lf 999917871512141912) (lf 11074117765)) (node (lf 1400875) (lf 131952938975276) (lf 1400875) (lf 1400875)) (node (lf 6375989323) (lf 963882478899740748) (lf 6375989323) (lf 6375989323)) (node (lf 69826438324327) (lf 1103500669115629636) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 12013723795) (lf 3473791) (lf 12013723795) (lf 12013723795)) (node (lf 1369121227708629008) (lf 15301640244) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 53332287348821) (lf 1117018059967332442) (lf 53332287348821) (lf 53332287348821)) (node (lf 8121147495) (lf 7305577262904345001996) (lf 8121147495) (lf 8121147495))) (node (node (lf 18143888236565) (lf 85770363109404) (lf 18143888236565) (lf 18143888236565)) (node (lf 94905178124558541550665754) (lf 8412634131997808754742) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 193520556818464) (lf 1130534357481406472) (lf 193520556818464) (lf 193520556818464)) (node (lf 3219847) (lf 8191048005539336503318) (lf 3219847) (lf 3219847))) (node (node (lf 55528357404707) (lf 11275026472) (lf 55528357404707) (lf 55528357404707)) (node (lf 15369609413) (lf 116561923440716) (lf 15369609413) (lf 15369609413)) (node (lf 1071983720075411622) (lf 1130496975696117792) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3440941) (lf 747687705076613156) (lf 3440941) (lf 3440941)))) (node (node (node (lf 11342520453) (lf 3359079) (lf 11342520453) (lf 11342520453)) (node (lf 26941055131685) (lf 8634031084182186917932) (lf 26941055131685) (lf 26941055131685)) (node (lf 6107619411) (lf 9150666036628746534988) (lf 6107619411) (lf 6107619411)) (node (lf 62129722695729) (lf 1103503968992739416) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10537312389) (lf 12214255627) (lf 10537312389) (lf 10537312389)) (node (lf 12550824099) (lf 1117009263874179124) (lf 12550824099) (lf 12550824099)) (node (lf 136904298930389) (lf 9150666047623862812768) (lf 136904298930389) (lf 136904298930389)) (node (lf 8121147481) (lf 7453205258689818394636) (lf 8121147481) (lf 8121147481))) (node (node (lf 103914386137229) (lf 123155772080156) (lf 103914386137229) (lf 103914386137229)) (node (lf 4094074909) (lf 1035927976699183158) (lf 4094074909) (lf 4094074909)) (node (lf 7181459491) (lf 909804098395127820) (lf 7181459491) (lf 7181459491)) (node (lf 3178765) (lf 7453376400973216923670) (lf 3178765) (lf 3178765))) (node (node (lf 774711505958748292) (lf 1035920280117788712) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 12027736550504384708614) (lf 131955623329876) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1925227) (lf 1130534359360454692) (lf 1925227) (lf 1925227)) (node (lf 3227961) (lf 7969885243834116915238) (lf 3227961) (lf 3227961))))) (node (node (node (node (lf 548875) (lf 3211591) (lf 7969849220534656024624) (lf 548875)) (node (lf 1035927981128999074) (lf 1053936877918650412) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 58829979623499) (lf 128657893703776) (lf 58829979623499) (lf 58829979623499)) (node (lf 9224444022773874507946) (lf 909820591472197674) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 112161729912964) (lf 3441009) (lf 112161729912964) (lf 112161729912964)) (node (lf 103915460059277) (lf 8855473077860397006892) (lf 103915460059277) (lf 103915460059277)) (node (lf 9002984002601856041108) (lf 8855473099850629562452) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 811059) (lf 7969714090555602108424) (lf 811059) (lf 811059))) (node (node (lf 14563942551) (lf 1117004865827602443) (lf 14563942551) (lf 14563942551)) (node (lf 34638307680295) (lf 1080990361923141684) (lf 34638307680295) (lf 34638307680295)) (node (lf 14832803997) (lf 137998105485324) (lf 14832803997) (lf 14832803997)) (node (lf 2056429) (lf 8191246158425383026700) (lf 2056429) (lf 2056429))) (node (node (lf 53328528777233) (lf 9150359772062875484200) (lf 53328528777233) (lf 53328528777233)) (node (lf 6644359235) (lf 117660227125306) (lf 6644359235) (lf 6644359235)) (node (lf 107598678076773038304034852) (lf 1130494776001740822) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3195163) (lf 8191210137324945391642) (lf 3195163) (lf 3195163)))) (node (node (node (lf 4630585349) (lf 3424597) (lf 8781560010671462629438) (lf 4630585349)) (node (lf 7046832169) (lf 837764094731173932) (lf 7046832169) (lf 7046832169)) (node (lf 1495254455082893324) (lf 136355548954736) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 16175177957) (lf 909831586185822270) (lf 16175177957) (lf 16175177957))) (node (node (lf 3288604689) (lf 3219847) (lf 3288604689) (lf 3288604689)) (node (lf 1564849) (lf 1080963973643681844) (lf 1564849) (lf 1564849)) (node (lf 122609976631495) (lf 9150611998930776129622) (lf 122609976631495) (lf 122609976631495)) (node (lf 1859763) (lf 8781559980984648679432) (lf 1859763) (lf 1859763))) (node (node (lf 50031738740763) (lf 756690505345335324) (lf 50031738740763) (lf 50031738740763)) (node (lf 8120623145) (lf 116560447045686) (lf 8120623145) (lf 8120623145)) (node (lf 105785658228184424664121374) (lf 1130496974085505032) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 69826438225983) (lf 7453223277486374420500) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 11208532131) (lf 8855256902879259574312) (lf 11208532131) (lf 11208532131)) (node (lf 55530505150531) (lf 1053944574500356154) (lf 55530505150531) (lf 55530505150531)) (node (lf 65428391780391) (lf 909811794976522266) (lf 65428391780391) (lf 65428391780391)) (node (lf 3162407) (lf 7969786161343779700768) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221798021) (lf 3318163) (lf 13221798021) (lf 13221798021)) (node (lf 10994736873683535806474) (lf 7896125292435443646508) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 7449862223) (lf 8634085144969901506636) (lf 7449862223) (lf 7449862223)) (node (lf 13503521126143666995278) (lf 1103512763743715396) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 7748434236364146507923) (lf 10469212171) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879686313) (lf 16643981364) (lf 11879686313) (lf 11879686313)) (node (lf 1549304248486510676) (lf 1080992560946430042) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 8523800663) (lf 666609717644263436) (lf 8523800663) (lf 8523800663))) (node (node (lf 18143888187405) (lf 8486322014807327686684) (lf 18143888187405) (lf 18143888187405)) (node (lf 105015911211163) (lf 9150503894947532996662) (lf 105015911211163) (lf 105015911211163)) (node (lf 123710025179297) (lf 1130488178260787212) (lf 123710025179297) (lf 123710025179297)) (node (lf 3293443) (lf 7969732112650693017622) (lf 3293443) (lf 3293443))) (node (node (lf 55528894308389) (lf 128654135607336) (lf 55528894308389) (lf 55528894308389)) (node (lf 15369543813) (lf 125358016593996) (lf 15369543813) (lf 15369543813)) (node (lf 62129454243941) (lf 1130514567882424352) (lf 62129454243941) (lf 62129454243941)) (node (lf 3211569) (lf 7453367401470543560740) (lf 3211569) (lf 3211569)))) (node (node (node (lf 221195) (lf 3178857) (lf 221195) (lf 221195)) (node (lf 33538124898341) (lf 8634040091381441675308) (lf 33538124898341) (lf 33538124898341)) (node (lf 14295916739) (lf 8486466160781729382484) (lf 14295916739) (lf 14295916739)) (node (lf 1657386792527921200) (lf 1103512765085892696) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 954848892909928580) (lf 13690830859) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 3557187621) (lf 1053959967663112244) (lf 3557187621) (lf 3557187621)) (node (lf 16711885013) (lf 1035953267077333092) (lf 16711885013) (lf 16711885013)) (node (lf 140754200477940) (lf 7453232280287582666764) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 8117414157133615939732) (lf 131951865233436) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12684992669) (lf 8486511180285328752694) (lf 12684992669) (lf 12684992669)) (node (lf 15369789603) (lf 1130525561656688652) (lf 15369789603) (lf 15369789603)) (node (lf 3162383) (lf 909809595080851478) (lf 3162383) (lf 3162383))) (node (node (lf 1026915284114751620) (lf 8486529186987256873000) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15503777987) (lf 123159664394326) (lf 15503777987) (lf 15503777987)) (node (lf 59930565173323) (lf 1130511269750145062) (lf 59930565173323) (lf 59930565173323)) (node (lf 3391803) (lf 909818391173873702) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342663) (lf 909823888732012592) (lf 77978150488493595035746308)) (node (lf 3288670247) (lf 100067101294636) (lf 3288670247) (lf 3288670247)) (node (lf 99740291179273090748661770) (lf 126459138850916) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7315742797) (lf 138000118644778) (lf 7315742797) (lf 7315742797))) (node (node (lf 139271) (lf 3391859) (lf 139271) (lf 139271)) (node (lf 103915728511117) (lf 9150638997438796218412) (lf 103915728511117) (lf 103915728511117)) (node (lf 52232775721043) (lf 9150639019429028773972) (lf 52232775721043) (lf 52232775721043)) (node (lf 2056437) (lf 7453232278088559411208) (lf 2056437) (lf 2056437))) (node (node (lf 14563844233) (lf 117656200593419) (lf 14563844233) (lf 14563844233)) (node (lf 100617327796375) (lf 1117021358502264884) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332690034767) (lf 138000118751274) (lf 53332690034767) (lf 53332690034767)) (node (lf 2105581) (lf 909804097522712588) (lf 2105581) (lf 2105581))) (node (node (lf 1297089471455674384) (lf 954855485616848936) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 13356277955) (lf 126456320278586) (lf 13356277955) (lf 13356277955)) (node (lf 1099008066820260004) (lf 1130512368188047382) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3375389) (lf 8191264180520473935898) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2483200005) (lf 3359063) (lf 972885278631592004) (lf 2483200005)) (node (lf 92919941079177) (lf 112161729380396) (lf 92919941079177) (lf 92919941079177)) (node (lf 13758980237) (lf 8265096220299510841420) (lf 13758980237) (lf 13758980237)) (node (lf 15906676909) (lf 1103503967247908926) (lf 15906676909) (lf 15906676909))) (node (node (lf 1812127763) (lf 3441021) (lf 1812127763) (lf 1812127763)) (node (lf 1958059) (lf 102260621656116) (lf 1958059) (lf 1958059)) (node (lf 135804116066455) (lf 9150639020528540401750) (lf 135804116066455) (lf 135804116066455)) (node (lf 958565) (lf 5682263784414951669772) (lf 958565) (lf 958565))) (node (node (lf 85232590957989897410068490) (lf 94568469331996) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 171531867422760) (lf 125356540198966) (lf 171531867422760) (lf 171531867422760)) (node (lf 15034212566) (lf 1130512367248523272) (lf 15034212566) (lf 15034212566)) (node (lf 14093884496544365527102) (lf 7453340371076686266388) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 11476983971) (lf 837761895707918376) (lf 11476983971) (lf 11476983971)) (node (lf 11953868503918561476612) (lf 8634112156672061128762) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 108203214755541699262988326) (lf 972862189759823898) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3309863) (lf 7453376406470775062560) (lf 3309863) (lf 3309863)))) (node (node (node (lf 319495) (lf 3490145) (lf 319495) (lf 319495)) (node (lf 15772000427) (lf 8486421102795223040044) (lf 15772000427) (lf 15772000427)) (node (lf 16175079629) (lf 9150611993433217990732) (lf 16175079629) (lf 16175079629)) (node (lf 16175194347) (lf 1130525565549002822) (lf 16175194347) (lf 16175194347))) (node (node (lf 46732801187861) (lf 918828887084204043) (lf 46732801187861) (lf 46732801187861)) (node (lf 131953275011240) (lf 1035940071326974004) (lf 131953275011240) (lf 131953275011240)) (node (lf 14564384981) (lf 131949851967578) (lf 14564384981) (lf 14564384981)) (node (lf 7986667575) (lf 7969669056758351577100) (lf 7986667575) (lf 7986667575))) (node (node (lf 10478020867438799912972) (lf 7527109337371195686940) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 9224227824150619963546) (lf 8855392018564662329398) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 17248821409) (lf 1130494775330652172) (lf 17248821409) (lf 17248821409)) (node (lf 3482023) (lf 7969759134248457289750) (lf 3482023) (lf 3482023))) (node (node (lf 88255274414891845003001860) (lf 8412634124301227360296) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 125908377182341) (lf 136353133035596) (lf 125908377182341) (lf 125908377182341)) (node (lf 62129454243881) (lf 1130496975964553252) (lf 62129454243881) (lf 62129454243881)) (node (lf 3375413) (lf 7453250308979743342630) (lf 3375413) (lf 3375413)))) (node (node (node (lf 24740152582149) (lf 3359083) (lf 24740152582149) (lf 24740152582149)) (node (lf 33538393350181) (lf 1035922479141044268) (lf 33538393350181) (lf 33538393350181)) (node (lf 963886882651390098) (lf 963886876946251860) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 16175177905) (lf 1130534363252768862) (lf 16175177905) (lf 16175177905))) (node (node (lf 10256777044238822162438) (lf 737291) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 3557072917) (lf 126450683035700) (lf 3557072917) (lf 3557072917)) (node (lf 2040025) (lf 1080989263351119972) (lf 2040025) (lf 2040025)) (node (lf 2056315) (lf 7453250294686092181516) (lf 2056315) (lf 2056315))) (node (node (lf 2214846491) (lf 8412634117704157593628) (lf 2214846491) (lf 2214846491)) (node (lf 69823216705591) (lf 9150611981338590085174) (lf 69823216705591) (lf 69823216705591)) (node (lf 15772442819) (lf 1130488178797658132) (lf 15772442819) (lf 15772442819)) (node (lf 3293455) (lf 8781623039076013375510) (lf 3293455) (lf 3293455))) (node (node (lf 10846928731713944436742) (lf 9150620980841263448104) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 1630405) (lf 131955757547606) (lf 1630405) (lf 1630405)) (node (lf 61030076604459) (lf 909818392448942118) (lf 61030076604459) (lf 61030076604459)) (node (lf 3522875) (lf 7453277332776530870314) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1335443) (lf 3342667) (lf 7453376422963449479230) (lf 1335443)) (node (lf 7046766631) (lf 8264961094718503436332) (lf 7046766631) (lf 7046766631)) (node (lf 13691871426) (lf 15301853284) (lf 13691871426) (lf 13691871426)) (node (lf 7584194605) (lf 1130512369932877872) (lf 7584194605) (lf 7584194605))) (node (node (lf 253959) (lf 3252619) (lf 253959) (lf 253959)) (node (lf 6936768500368374268044) (lf 1116987274044571692) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 52232775720983) (lf 1117009264277127252) (lf 52232775720983) (lf 52232775720983)) (node (lf 2056439) (lf 7969786148149640167432) (lf 2056439) (lf 2056439))) (node (node (lf 118757994446996) (lf 123153758814219) (lf 118757994446996) (lf 118757994446996)) (node (lf 855784546461073558) (lf 136347898544180) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 69825498701903) (lf 138003608412254) (lf 69825498701903) (lf 69825498701903)) (node (lf 2007229) (lf 8781623033578455236620) (lf 2007229) (lf 2007229))) (node (node (lf 2617548835) (lf 92367432876072) (lf 2617548835) (lf 2617548835)) (node (lf 13624729795) (lf 12483280954) (lf 13624729795) (lf 13624729795)) (node (lf 1892455) (lf 1130491477735243802) (lf 1892455) (lf 1892455)) (node (lf 3211553) (lf 972862188887408666) (lf 3211553) (lf 3211553)))) (node (node (node (lf 10000343173) (lf 3359067) (lf 8781650087062056714310) (lf 10000343173)) (node (lf 792726454291169416) (lf 123156845821996) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 15906480269) (lf 9150539935839179931724) (lf 15906480269) (lf 15906480269)) (node (lf 69826572574827) (lf 1130534361105285182) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10403094675) (lf 3359103) (lf 10403094675) (lf 10403094675)) (node (lf 1071961176731369638) (lf 14227767348) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 9076770979996205891734) (lf 1117010363788755030) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2007269) (lf 6272559594774731063308) (lf 2007269) (lf 2007269))) (node (node (lf 12483526811) (lf 819740897712701468) (lf 12483526811) (lf 12483526811)) (node (lf 34638576115739) (lf 136351656640566) (lf 34638576115739) (lf 34638576115739)) (node (lf 1843297) (lf 1130514566271811592) (lf 1843297) (lf 1843297)) (node (lf 141303889133792) (lf 8191327227616722354196) (lf 141303889133792) (lf 141303889133792))) (node (node (lf 15235113123) (lf 837761898123837480) (lf 15235113123) (lf 15235113123)) (node (lf 117111747289283) (lf 1053944575842664506) (lf 117111747289283) (lf 117111747289283)) (node (lf 131407143297191) (lf 137999044902938) (lf 131407143297191) (lf 131407143297191)) (node (lf 3244331) (lf 909815092638990368) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1188959098322862084) (lf 3424613) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 15772115115) (lf 918828890439909420) (lf 15772115115) (lf 15772115115)) (node (lf 5839167571) (lf 1035940072937799756) (lf 5839167571) (lf 5839167571)) (node (lf 1974385) (lf 999910175803162698) (lf 1974385) (lf 1974385))) (node (node (lf 10182981059645083369476) (lf 425991) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 3959873587) (lf 112158642372660) (lf 3959873587) (lf 3959873587)) (node (lf 16711885015) (lf 1035951068054077536) (lf 16711885015) (lf 16711885015)) (node (lf 16577781975) (lf 7453178237092054122508) (lf 16577781975) (lf 16577781975))) (node (node (lf 121506572230797) (lf 112160655638556) (lf 121506572230797) (lf 121506572230797)) (node (lf 4094124085) (lf 8634040096878999814198) (lf 4094124085) (lf 4094124085)) (node (lf 7181475939) (lf 1130500272888872972) (lf 7181475939) (lf 7181475939)) (node (lf 3211529) (lf 7453340372176197894166) (lf 3211529) (lf 3211529))) (node (node (lf 95119098552453) (lf 8265096200508301541416) (lf 95119098552453) (lf 95119098552453)) (node (lf 56630687883331) (lf 123159530176596) (lf 56630687883331) (lf 56630687883331)) (node (lf 66527500738601) (lf 909817292534661156) (lf 66527500738601) (lf 66527500738601)) (node (lf 3506485) (lf 855775195645329446) (lf 3506485) (lf 3506485)))) (node (node (node (lf 81000834017446539126980612) (lf 3506539) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 90673421238059478307651620) (lf 8634085127377715462188) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12544308436063486623812) (lf 116556688998484) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1007735) (lf 7453115184498247565320) (lf 1007735) (lf 1007735))) (node (node (lf 14429642899) (lf 15704342535) (lf 14429642899) (lf 14429642899)) (node (lf 4228309043) (lf 1035951066443415604) (lf 4228309043) (lf 4228309043)) (node (lf 12765696389844703002698) (lf 1053968765098475622) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 1007675) (lf 7453277316283856453644) (lf 1007675) (lf 1007675))) (node (node (lf 2080595991) (lf 9150666010240467468316) (lf 2080595991) (lf 2080595991)) (node (lf 1432213954964668446) (lf 8855491097756464660534) (lf 1432213954964668446) (lf 1432213954964668446)) (node (lf 57731139264549) (lf 1130500273425743892) (lf 57731139264549) (lf 57731139264549)) (node (lf 3227925) (lf 7969732114849716273178) (lf 3227925) (lf 3227925))) (node (node (lf 100616656707747) (lf 9150666016837537234984) (lf 100616656707747) (lf 100616656707747)) (node (lf 1630345) (lf 15301640282) (lf 1630345) (lf 1630345)) (node (lf 109412288167125515646877738) (lf 137999850209318) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3277119) (lf 7453376411968333201450) (lf 3277119) (lf 3277119)))))) (node (node (node (node (node (lf 548869) (lf 3178821) (lf 8191327239711350259754) (lf 548869)) (node (lf 12282290339) (lf 11543150636) (lf 12282290339) (lf 12282290339)) (node (lf 1777801) (lf 1032282) (lf 1777801) (lf 1777801)) (node (lf 9224444023324234498218) (lf 1130512369530224682) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 112711552966797) (lf 3342703) (lf 112711552966797) (lf 112711552966797)) (node (lf 103915728511147) (lf 8855464070661142249516) (lf 103915728511147) (lf 103915728511147)) (node (lf 121510330671253) (lf 1008922873220038740) (lf 121510330671253) (lf 121510330671253)) (node (lf 1007699) (lf 7453178234893030866952) (lf 1007699) (lf 1007699))) (node (node (lf 10134659209) (lf 1032203) (lf 10134659209) (lf 10134659209)) (node (lf 3691307031) (lf 1080989262411497524) (lf 3691307031) (lf 3691307031)) (node (lf 15101305037) (lf 1080992561886003306) (lf 15101305037) (lf 15101305037)) (node (lf 892989) (lf 8191210129628363997196) (lf 892989) (lf 892989))) (node (node (lf 6375858207) (lf 8486276985408123666472) (lf 6375858207) (lf 6375858207)) (node (lf 4765294659) (lf 1116992771602710582) (lf 4765294659) (lf 4765294659)) (node (lf 107598678076773038304280644) (lf 1130488178931875862) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3293463) (lf 7969786158045244817434) (lf 3293463) (lf 3293463)))) (node (node (node (lf 872488965) (lf 3408207) (lf 7969903271426765963326) (lf 872488965)) (node (lf 2751766537) (lf 819749698637578284) (lf 2751766537) (lf 2751766537)) (node (lf 1679437) (lf 131957099724906) (lf 1679437) (lf 1679437)) (node (lf 15906726117) (lf 1130534360165761072) (lf 15906726117) (lf 15906726117))) (node (node (lf 3288473613) (lf 3473785) (lf 3288473613) (lf 3288473613)) (node (lf 8707709976289488437388) (lf 100061598367796) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 103367511432038939215151126) (lf 8486511197877514797142) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056403) (lf 7969885227341442498568) (lf 2056403) (lf 2056403))) (node (node (lf 32437673631771) (lf 6346436651858344083484) (lf 32437673631771) (lf 32437673631771)) (node (lf 9076653868811560468630) (lf 9150422830154240180278) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 69825364451359) (lf 1130488177992351752) (lf 69825364451359) (lf 69825364451359)) (node (lf 69826975227999) (lf 7969687075554907602964) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 3422904355) (lf 819747497198403624) (lf 3422904355) (lf 3422904355)) (node (lf 8338874188302428700867) (lf 9150548933142830039098) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731273252903) (lf 1130507970409906202) (lf 57731273252903) (lf 57731273252903)) (node (lf 3178789) (lf 7453250305681208459296) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13221601413) (lf 3539291) (lf 8781650096957661364312) (lf 13221601413)) (node (lf 58826892337187) (lf 136350985551916) (lf 58826892337187) (lf 58826892337187)) (node (lf 7449731147) (lf 1026932871938129996) (lf 7449731147) (lf 7449731147)) (node (lf 61030076833871) (lf 1130522266879852612) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 14161207443) (lf 3506559) (lf 14161207443) (lf 14161207443)) (node (lf 1369155862660481064) (lf 15435874356) (lf 1369155862660481064) (lf 1369155862660481064)) (node (lf 66526426882133) (lf 1053968763756265562) (lf 66526426882133) (lf 66526426882133)) (node (lf 8121147479) (lf 7453151215494289850380) (lf 8121147479) (lf 8121147479))) (node (node (lf 18143888236557) (lf 100066027552796) (lf 18143888236557) (lf 18143888236557)) (node (lf 94905178115550791936065562) (lf 8486421108292781178934) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 193520556769312) (lf 1103463281961631756) (lf 193520556769312) (lf 193520556769312)) (node (lf 3227907) (lf 7453205264187376533526) (lf 3227907) (lf 3227907))) (node (node (lf 55528894275619) (lf 123156577386536) (lf 55528894275619) (lf 55528894275619)) (node (lf 13758931077) (lf 117661435084876) (lf 13758931077) (lf 13758931077)) (node (lf 1108012517094375590) (lf 1130500274231050272) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3457325) (lf 7453250307880231714852) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1122437) (lf 3408231) (lf 1122437) (lf 1122437)) (node (lf 33538393350187) (lf 8855392013067104190508) (lf 33538393350187) (lf 33538393350187)) (node (lf 5839151123) (lf 1080976069211586636) (lf 5839151123) (lf 5839151123)) (node (lf 1657386792662171752) (lf 1130525566756962392) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 14295474325) (lf 100064014286855) (lf 14295474325) (lf 14295474325)) (node (lf 12550824083) (lf 116556688949300) (lf 12550824083) (lf 12550824083)) (node (lf 15101272277) (lf 1117015861346893920) (lf 15101272277) (lf 15101272277)) (node (lf 8121032793) (lf 7969714092754625363980) (lf 8121032793) (lf 8121032793))) (node (node (lf 121506572181645) (lf 125354795368476) (lf 121506572181645) (lf 121506572181645)) (node (lf 4094009373) (lf 1053942375477100598) (lf 4094009373) (lf 4094009373)) (node (lf 15504023779) (lf 909804098797781004) (lf 15504023779) (lf 15504023779)) (node (lf 3195149) (lf 891795196571336726) (lf 3195149) (lf 3195149))) (node (node (lf 1026915284316102818) (lf 1053934678895706152) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 12027736550504854511622) (lf 136353669906516) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 61030211084387) (lf 1130496976098770982) (lf 61030211084387) (lf 61030211084387)) (node (lf 3277113) (lf 8191246172719034187814) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 286739) (lf 3227975) (lf 7453367408067613327408) (lf 286739)) (node (lf 1384489) (lf 1080958476085526572) (lf 1384489) (lf 1384489)) (node (lf 58829979639883) (lf 131956428636256) (lf 58829979639883) (lf 58829979639883)) (node (lf 1941613) (lf 1130514568553513002) (lf 1941613) (lf 1941613))) (node (node (lf 112161730035853) (lf 3457393) (lf 112161730035853) (lf 112161730035853)) (node (lf 103915728511141) (lf 9150620983040286703660) (lf 103915728511141) (lf 103915728511141)) (node (lf 9003002017000365523092) (lf 9150621005030519259220) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 679987) (lf 6125057697579801018376) (lf 679987) (lf 679987))) (node (node (lf 14563860617) (lf 117653784674315) (lf 14563860617) (lf 14563860617)) (node (lf 34638307581975) (lf 1117019159478976564) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832738461) (lf 137999045009434) (lf 14832738461) (lf 14832738461)) (node (lf 2056413) (lf 8781541968785162420236) (lf 2056413) (lf 2056413))) (node (node (lf 1297054836638056464) (lf 774711503340535848) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 5570650179) (lf 12482986042) (lf 5570650179) (lf 5570650179)) (node (lf 125909316706469) (lf 1130496975025029142) (lf 125909316706469) (lf 125909316706469)) (node (lf 3244315) (lf 7453367395972985421850) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1409392645) (lf 3473749) (lf 8191327250706466537534) (lf 1409392645)) (node (lf 57727649128457) (lf 8633913990591875072044) (lf 57727649128457) (lf 57727649128457)) (node (lf 12249124496039062568972) (lf 16107159664) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16175177933) (lf 909831586588475454) (lf 16175177933) (lf 16175177933))) (node (node (lf 1204243) (lf 3375485) (lf 1204243) (lf 1204243)) (node (lf 1958065) (lf 1116992771199516724) (lf 1958065) (lf 1958065)) (node (lf 118211661586583) (lf 9150621006130030886998) (lf 118211661586583) (lf 118211661586583)) (node (lf 1728691) (lf 8191327221019652587528) (lf 1728691) (lf 1728691))) (node (node (lf 85231410240267290920763402) (lf 8633832917002489233436) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 8120606761) (lf 117659958689846) (lf 8120606761) (lf 8120606761)) (node (lf 105785658228184424395685918) (lf 1130500272620437512) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 14093884496544902529118) (lf 7453232284685629177876) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 11476967587) (lf 9150404808059149271080) (lf 11476967587) (lf 11476967587)) (node (lf 55531042021443) (lf 102263037837370) (lf 55531042021443) (lf 55531042021443)) (node (lf 61029808136231) (lf 1103492969715548186) (lf 61029808136231) (lf 61029808136231)) (node (lf 3211559) (lf 7453340377673756033056) (lf 3211559) (lf 3211559)))) (node (node (node (lf 7231862348606289805445) (lf 3342687) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10994736881380184383498) (lf 918828888023990316) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 12322920488879339946054) (lf 9150593979034708475980) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 13503584177088541540430) (lf 1130534361507938372) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 1220629) (lf 837764092583575559) (lf 1220629) (lf 1220629)) (node (lf 16174686381) (lf 1032244) (lf 16174686381) (lf 16174686381)) (node (lf 123709622509781) (lf 1117021358502264922) (lf 123709622509781) (lf 123709622509781)) (node (lf 8523800631) (lf 8781316788803793485836) (lf 8523800631) (lf 8523800631))) (node (node (lf 33537319477261) (lf 8633895967397272535068) (lf 33537319477261) (lf 33537319477261)) (node (lf 102816351084699) (lf 918834387998048310) (lf 102816351084699) (lf 102816351084699)) (node (lf 17248821471) (lf 1130491476795719692) (lf 17248821471) (lf 17248821471)) (node (lf 3318163) (lf 7305658333195195957270) (lf 3318163) (lf 3318163))) (node (node (lf 55528894341157) (lf 131952670539816) (lf 55528894341157) (lf 55528894341157)) (node (lf 125908377247941) (lf 126457528238156) (lf 125908377247941) (lf 125908377247941)) (node (lf 66527500755045) (lf 1130525562998865952) (lf 66527500755045) (lf 66527500755045)) (node (lf 3244337) (lf 7969903257133114802212) (lf 3244337) (lf 3244337)))) (node (node (node (lf 352267) (lf 3228009) (lf 352267) (lf 352267)) (node (lf 24741897609229) (lf 8855401020266358947884) (lf 24741897609229) (lf 24741897609229)) (node (lf 14295916691) (lf 8634040113371674230868) (lf 14295916691) (lf 14295916691)) (node (lf 132507192107185) (lf 1130534362850115672) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1237015) (lf 14227767307) (lf 1237015) (lf 1237015)) (node (lf 3557187605) (lf 1117010363385823284) (lf 3557187605) (lf 3557187605)) (node (lf 16711950553) (lf 8855491123045232099428) (lf 16711950553) (lf 16711950553)) (node (lf 1153058410315284696) (lf 7969741114352389636108) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 8117414157133615939724) (lf 136349911810076) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 103916332482716) (lf 8634085132875273601078) (lf 103916332482716) (lf 103916332482716)) (node (lf 15772475619) (lf 76974069186572) (lf 15772475619) (lf 15772475619)) (node (lf 3211535) (lf 8781559988681230073878) (lf 3211535) (lf 3211535))) (node (node (lf 1026915284316102788) (lf 8855464068462118993960) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 15503909063) (lf 125358687682646) (lf 15503909063) (lf 15503909063)) (node (lf 59930565173291) (lf 1130512369261789222) (lf 59930565173291) (lf 59930565173291)) (node (lf 3440955) (lf 8781559997477323096102) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1204357) (lf 3195211) (lf 8781560002974881234992) (lf 1204357)) (node (lf 26940786663433) (lf 7527091331768779194412) (lf 26940786663433) (lf 26940786663433)) (node (lf 99740291233317385855918090) (lf 128658162139236) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7315742765) (lf 1130534359763107882) (lf 7315742765) (lf 7315742765))) (node (node (lf 253969) (lf 3424627) (lf 253969) (lf 253969)) (node (lf 130304007577741) (lf 1053936879261270060) (lf 130304007577741) (lf 130304007577741)) (node (lf 48934106587207) (lf 1053958869493825620) (lf 48934106587207) (lf 48934106587207)) (node (lf 2007267) (lf 747672311913824264) (lf 2007267) (lf 2007267))) (node (node (lf 14563942537) (lf 123151745499147) (lf 14563942537) (lf 14563942537)) (node (lf 105015642742935) (lf 128651317035060) (lf 105015642742935) (lf 105015642742935)) (node (lf 69825498701915) (lf 138001460928574) (lf 69825498701915) (lf 69825498701915)) (node (lf 2105565) (lf 8781559983183671934988) (lf 2105565) (lf 2105565))) (node (node (lf 15100813469) (lf 963862685005807656) (lf 15100813469) (lf 15100813469)) (node (lf 13624713411) (lf 128655343566906) (lf 13624713411) (lf 13624713411)) (node (lf 1099004218327990436) (lf 1130514567211335702) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3490077) (lf 909811794104107034) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630683653) (lf 3424599) (lf 972886378143219782) (lf 4630683653)) (node (lf 97318121808009) (lf 116559775957036) (lf 97318121808009) (lf 97318121808009)) (node (lf 112713566560397) (lf 8486457149184428113996) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906480301) (lf 1130525565012131902) (lf 15906480301) (lf 15906480301))) (node (node (lf 3422773267) (lf 3473789) (lf 3422773267) (lf 3422773267)) (node (lf 1564839) (lf 1116994970222805044) (lf 1564839) (lf 1564839)) (node (lf 9076798002144061571270) (lf 1053959969005453398) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 958549) (lf 5903624713299868942348) (lf 958549) (lf 958549))) (node (node (lf 102814874558611) (lf 8855211860285916020764) (lf 102814874558611) (lf 102814874558611)) (node (lf 1531963) (lf 126456051843126) (lf 1531963) (lf 1531963)) (node (lf 1835231) (lf 909801899371872264) (lf 1835231) (lf 1835231)) (node (lf 17249018097) (lf 7969849205141493235732) (lf 17249018097) (lf 17249018097))) (node (node (lf 12013854883) (lf 8486340035802906968104) (lf 12013854883) (lf 12013854883)) (node (lf 11953940561512599404548) (lf 8855473085556978401338) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 131407143526599) (lf 972862190162477082) (lf 131407143526599) (lf 131407143526599)) (node (lf 3326247) (lf 7969885240535582031904) (lf 3326247) (lf 3326247)))) (node (node (node (lf 581639) (lf 3514795) (lf 581639) (lf 581639)) (node (lf 102815948431523) (lf 8633995055385167888428) (lf 102815948431523) (lf 102815948431523)) (node (lf 1974497) (lf 1026932873683042380) (lf 1974497) (lf 1974497)) (node (lf 16175194343) (lf 138001997692998) (lf 16175194343) (lf 16175194343))) (node (node (lf 46732801122309) (lf 1053936877918584843) (lf 46732801122309) (lf 46732801122309)) (node (lf 1466419) (lf 1053954470104891444) (lf 1466419) (lf 1466419)) (node (lf 15101272279) (lf 136347898544218) (lf 15101272279) (lf 15101272279)) (node (lf 16712130791) (lf 8781325796003048243212) (lf 16712130791) (lf 16712130791))) (node (node (lf 88521223397525) (lf 837755298638151708) (lf 88521223397525) (lf 88521223397525)) (node (lf 9224218816401005428890) (lf 954863185017077814) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9445746397716005191840) (lf 1130496974353940492) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3514795) (lf 7453277321781414592534) (lf 3514795) (lf 3514795))) (node (node (lf 95119098552483) (lf 8633995053186144632872) (lf 95119098552483) (lf 95119098552483)) (node (lf 8412670172895966150788) (lf 13691240524) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 66527500754985) (lf 1130500274499485732) (lf 66527500754985) (lf 66527500754985)) (node (lf 3391797) (lf 7453277330577507614758) (lf 3391797) (lf 3391797)))) (node (node (node (lf 42334217805837) (lf 3391851) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941055082509) (lf 1053936877918961708) (lf 26941055082509) (lf 26941055082509)) (node (lf 1744981) (lf 1008922871206723668) (lf 1744981) (lf 1744981)) (node (lf 17248952497) (lf 134706147213416) (lf 17248952497) (lf 17248952497))) (node (node (lf 10256777044239291965446) (lf 15033171979) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 33538661720085) (lf 128649974726708) (lf 33538661720085) (lf 33538661720085)) (node (lf 52232909905947) (lf 1117018060370149476) (lf 52232909905947) (lf 52232909905947)) (node (lf 1040507) (lf 7969759128750899150860) (lf 1040507) (lf 1040507))) (node (node (lf 2214846487) (lf 9150503880653881835548) (lf 2214846487) (lf 2214846487)) (node (lf 69823216705567) (lf 8634112154473037873206) (lf 69823216705567) (lf 69823216705567)) (node (lf 15772442787) (lf 1130491477332590612) (lf 15772442787) (lf 15772442787)) (node (lf 3326223) (lf 7453205266386399789082) (lf 3326223) (lf 3326223))) (node (node (lf 10847144904496058220550) (lf 8855491090059883266088) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14564253893) (lf 136353804124246) (lf 14564253893) (lf 14564253893)) (node (lf 109412288176133265261609034) (lf 1130514568285077542) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3162431) (lf 7453340383171314171946) (lf 3162431) (lf 3162431))))) (node (node (node (node (lf 1597587) (lf 3375437) (lf 7969885257028256448574) (lf 1597587)) (node (lf 57727112241161) (lf 8486322023603420708908) (lf 57727112241161) (lf 57727112241161)) (node (lf 128656552321218) (lf 128658296356966) (lf 128656552321218) (lf 128656552321218)) (node (lf 7315693645) (lf 1130514568956166192) (lf 7315693645) (lf 7315693645))) (node (node (lf 647199) (lf 3375481) (lf 647199) (lf 647199)) (node (lf 8707709976289488486564) (lf 12214255668) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 48934106488855) (lf 1026938369496268886) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023651) (lf 7453340364479616499720) (lf 2023651) (lf 2023651))) (node (node (lf 118757323341960) (lf 126452293746699) (lf 118757323341960) (lf 118757323341960)) (node (lf 1107989974220161190) (lf 102266795671606) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 69825498701855) (lf 138004682154094) (lf 69825498701855) (lf 69825498701855)) (node (lf 1941725) (lf 8781650055176219508748) (lf 1941725) (lf 1941725))) (node (node (lf 2885984291) (lf 6863008542915004121128) (lf 2885984291) (lf 2885984291)) (node (lf 14161600707) (lf 918836584605384762) (lf 14161600707) (lf 14161600707)) (node (lf 57731273482279) (lf 1130493676758532122) (lf 57731273482279) (lf 57731273482279)) (node (lf 3244321) (lf 1071941381092343834) (lf 3244321) (lf 3244321)))) (node (node (node (lf 11074084997) (lf 3391835) (lf 8191327257303536304202) (lf 11074084997)) (node (lf 92919873962120) (lf 125355869110316) (lf 92919873962120) (lf 92919873962120)) (node (lf 121509793800333) (lf 954875279644983372) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129856929871) (lf 1103490773510832196) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 12013707411) (lf 3383707) (lf 12013707411) (lf 12013707411)) (node (lf 1450033) (lf 14362001460) (lf 1450033) (lf 1450033)) (node (lf 9076798002144061472918) (lf 1035951066443415642) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2007253) (lf 6493920523659648335884) (lf 2007253) (lf 2007253))) (node (node (lf 102265051635858) (lf 10469408796) (lf 102265051635858) (lf 102265051635858)) (node (lf 34638576050203) (lf 12214845494) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690018337) (lf 1130522262853320712) (lf 53332690018337) (lf 53332690018337)) (node (lf 3162371) (lf 7010456384819777716246) (lf 3162371) (lf 3162371))) (node (node (lf 8338730055520019054755) (lf 112161460944936) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125907840311491) (lf 9150666026733141884986) (lf 125907840311491) (lf 125907840311491)) (node (lf 135805189808295) (lf 1130534358689366042) (lf 135805189808295) (lf 135805189808295)) (node (lf 3260715) (lf 8781559994178788212768) (lf 3260715) (lf 3260715)))) (node (node (node (lf 9740061023700435124228) (lf 3457381) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 129205167022243) (lf 7896161321232462676012) (lf 129205167022243) (lf 129205167022243)) (node (lf 6107603027) (lf 8855491109851092566092) (lf 6107603027) (lf 6107603027)) (node (lf 62129856946281) (lf 1130525565817438282) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10537312403) (lf 425995) (lf 10537312403) (lf 10537312403)) (node (lf 12550856883) (lf 963886874261880884) (lf 12550856883) (lf 12550856883)) (node (lf 1777879) (lf 8855491120846208843872) (lf 1777879) (lf 1777879)) (node (lf 16577781943) (lf 7969687071156861091852) (lf 16577781943) (lf 16577781943))) (node (node (lf 88521223348365) (lf 116558702215196) (lf 88521223348365) (lf 88521223348365)) (node (lf 4094124077) (lf 8855401025763917086774) (lf 4094124077) (lf 4094124077)) (node (lf 7181492323) (lf 1130507969470382092) (lf 7181492323) (lf 7181492323)) (node (lf 3227913) (lf 7969849206241004863510) (lf 3227913) (lf 3227913))) (node (node (lf 125905692598437) (lf 9150539916047970631720) (lf 125905692598437) (lf 125905692598437)) (node (lf 56630687948871) (lf 125358553464916) (lf 56630687948871) (lf 56630687948871)) (node (lf 66528037642281) (lf 909817292937314340) (lf 66528037642281) (lf 66528037642281)) (node (lf 3522869) (lf 8781505954281794551846) (lf 3522869) (lf 3522869)))) (node (node (node (lf 81000834017453136398098442) (lf 3539307) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 90673421238059478307651596) (lf 8855446056262632734764) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12544308436063486623764) (lf 8486511196778003169364) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 974947) (lf 630578721601978376) (lf 974947) (lf 974947))) (node (node (lf 14429905047) (lf 15704342539) (lf 14429905047) (lf 14429905047)) (node (lf 3691405351) (lf 1053965465221333044) (lf 3691405351) (lf 3691405351)) (node (lf 12765696389844703002650) (lf 9150666050922397696102) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 2056427) (lf 7969786150348663422988) (lf 2056427) (lf 2056427))) (node (node (lf 4228112411) (lf 774711498374479912) (lf 4228112411) (lf 4228112411)) (node (lf 11732696719070832541726) (lf 9150639002936354357302) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 59930162520101) (lf 1130507970007253012) (lf 59930162520101) (lf 59930162520101)) (node (lf 3162391) (lf 7453232287984164061210) (lf 3162391) (lf 3162391))) (node (node (lf 127004935774371) (lf 1080956278002286632) (lf 127004935774371) (lf 127004935774371)) (node (lf 14564253833) (lf 15435874394) (lf 14564253833) (lf 14564253833)) (node (lf 131407411962059) (lf 1130534359494672422) (lf 131407411962059) (lf 131407411962059)) (node (lf 3309887) (lf 7969903260431649685546) (lf 3309887) (lf 3309887)))))))
set_option maxRecDepth 524288 in
private def p42190 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3742885d133013a0a4471390db1a8a02ac1458e171bfe068489b8701070637fc02a86a90d3a0bec19181f5227243ce88587aca1b744cc04e828b1c2e37fc0d0913721e6050c88d8dbf227a01540858d9b21b60c1c0be9114a27b43cc0a1911b1b7e1aa434e8dd121a2051419181071b0944de899809d0522389c15b82151bfd43ce899809d0522389c89b8d45045644cc8798dd1227636fc86882fb226e3514028809d0516385c89e87410efe1eb487d8dff062e366c86d913f82fa03c289ed0d1226602741488e27226e351405590f31ba21aa434e875b227243fa89dc159223544e6028810500b600a46c251378e020e0c8798dd1056e1aa434e810b064543ce899809d0522389c1458e1721e602b415b8dff0342434417d9128a1f31c041c19133013a0a4471382170516385c0d08055015a098c87c513591561eb2899c09d21cf0ab40f74819915a1e320f7c7110e1a0acc151409d8566385c87382ad1c4e02741348d7104ca3794022808902b236fc0a1809d0566385c87382ad1c4e09a46b882651bca0114044808d103210d473184f903dd44c6455880a9033389c1348d71103210d4731512f81421e34896c8ad0edd206671382691ae2057c6c280b300de109c83b84391cea393c8718181071204c4209879111062062895c06f224302b489250e79ba244840a1911b21ce36fa890c2b31c2e434488e83171bfe068417d8dd121e6448488f912980aa08540fa9127831e1eb4455879aa24b063c891c0a121d21e6a890cdd1015a447e1568e26a23b4344354869d21fd446e380813ca2331d043ad805aa22f1d243af8062a22b03c4889c1f522231e1444187b2a21f03c402d910d8efe442e455875aa21322b43bd409d813a0adc1568dff042a389a04eca3b013a2922737d0d307051d6645f8892858f10d4210409d8eb202747378a3f0e021bfc1c182fb062e0ab41598dff140a389c70b8055034207d46df806f0f5a1ebc3d887410e8a1d243e587bb0ee2093430982c71cea438c27c80a11cc6029c21084351ae10b1e6ff86a50d3a144429d84b11cb2172c52082c70d9644062d388888eb302746cd87591cea0acc29d8e170926440486dc0af016a436a3accd9b013a1c04291875909f236fc0a082b3015e440470b510785ea00d40e8510180a61c041c182fb056e03e46ff8787034207d4515c74f0f691d6629185111cde28fc68f87010dfe1bd4353869d1cc6427c15984c11c2e28ac536855d0c2617dc43a8759115e44046df91058282440e00f8424a203184c19d8708a1ff0adc19150fd918221de459887694171ed4050874f0ee9281638090f083df41dc73a409d813a43f46df8e6f147e083c50281e783ce00640f74a058e0237940e68a0b025a281287ed0f31ba2026c04b8e6f147e1c0409e814102ae050c0ac8017003a02bc6c28d71005e01e43b487490efa027410781e91bca073406c50f38e0205d40bb90f2a1f706840fa409d813a025c38082b7055a0acc6ff8e271c2e06841c190f985f607d487bc7ad21eb1d043e582c4a1e7366c6df90f181860502877c2c521db0284875c7cb21d322ac3b650e7828605140a38d851ae243960218088a1c71bfc224844521c3396484f8e62911f19a43aac755111d437e361873121b341543744e6f9cde1c3435286950802164a737ce6f21b1437600d802103c9436e86a8dbea1b31c3438586ff0d4a1a7434a85930dd60f141dd8a9514f2296c211840d1cc5435e38786a70d2a0f2424450d58e020502737ce6f0dce39e2869c6a90d3a0c8a868c7010705433e35f83c30a161222866c6bf09a61bba0dbc1b703721ac2865c6bb09d21baa3abc757115143260348240a18f03fc19150c58252054285dc6c3216d1f5e45987d68a8b1c242a290bb116142f685e8542a1871aec39b86eaa183422401150bf8d9e1cca85ec82b217722cc42850b98d7e11ac26a850d01ce122a85bc6f70e65225e44b8690905b229441650b58d761b5c37650b3908a215c3f950b1905220f645f883ca15f20f445f889ea15b1aec37550ab905220d645f88348fb322943ec48898dee1cbc33388bd117e2222854c6e9214f1504429c8a3114a214a852c6bd0b261c7c24441b1836206bc84c50a386a60acc84c44ad896212b406650a1873a107284fc39d08491bce39c86f2a13b0b2484dc7ad11561f2a1abc70106d20d5a84cc70106ad421e84386f0a12f12c4299509591561fda849c8112123220c3c2508f8c32423635a858d21171c2442e88a5116942260d881b30d61421e36c8534a10b1a7c35584baa1071b5c37850818a2e151283fd07720f541f652383691735155635d86f2897f1bfc3808bbc897312fc35084b88aa715542a987248a93153c2a48724a0f734f427c8d40a0f30fd425c5075872e41d283bc5510a6d41d6219841ca0e718dc35386990a1e0db439250718a1e1c92837c6fb081a1854836c4fd20d71c2441e9069917e22ba833c6fb0c2a10342fd50659142216e459885aa0c71bec311906184fa417e38487c7112222da283c5070e49417635786a120b7081419150598df6103428150578182032c0b65055913e414e45f88bc99530ae42e04c7198e2320c2638ca898e313242658c70a0a311b42378022a09f1bec289846509f9413630d842aa097412c1968b2f09922cca825c9c30992271a374c6b30dd1) (q (ReplayFast.packedGroup 6 0x37ec8b485ad9bde16a62d08dfc897f027432885f5140a452404a90d306e216b42d485af23221d1413582670e9213ec68c86f5233641a41a084be9a3334648b48d1ca0d31a4438490691125466e8cb8732a3331acc85d91978e1241a445e47498e1a1c2c37f8748a32b414c42c510b9ac645a46b64745834201542fa820f0e0209343dd87450f5e442a8c9c5890eb31a443ac8858a323025404e86510bea462e386870b0dfe13e43a4ccd10c8219e46664651940a452404a809d21a6083c15b87010dfe379c6d180550b5e381c84f91692316383c7098447030213e4050876f0ee21d143a4878d102e1ec4328919121f207d28c8c2630dfe16bc703909f1c1e111c0078013033a04c42098dd5028601dc6ab8741808a0222328c055088e02843b78745102e1db43a087cb222a0b24009863b08310256502809d21a6083c15b86ff012a427c8b486510566379c7098da31c1e11348c6c071231601548b48e130e02060405087710e920e0c3d882fb03f1462e05583fd1a592486131807100aa1dbc3b887450e921e3440b87b103ee003c00981310826050c2138077011e355a328c09522d2281404e90d3041e0adc32889190bea45346d089211bf5453603780550342394c12687af227b22b43dd4921813a0adc10790d3012a24642fa84f90dfe300248cc06f22d21bfc84f8a051b6637dc72f81810342113488a80ab07fa34f2328c06f22d21bfc84f8a05041e098c13282691242198c16186511b6637dc72f818100aa394c2268a0a910345343d84651841e1bfc22385f5227a194402a918d1231194610784470bea44f403786510e921ec47298dfc8ca31bfc3b88881014219442938c00a27b01bc6b68de31bf6011402a808d1ca6109c21c87af1c921d141c4913c924345a4502820f2316111c2fa864d11021d243d889211bf6463e02a8e529243083c386870b0cf21bfc4908ccd1ca6463627c8da0a31709a4132826300de45a437f909f1ad237dc6f08e5f00aa394c022844d0f5e1ec43a287490f1a1dc4440864d04921bfc84f8a051b6602248b481431cbe11340c080a1025e02b40598dcd228636028c4c63d199542766fb8d3d1ca602ac84e5187814201ec8c2c76d11561d928b9c04701192a4601d8088951b1c0437f8bb90c7a2ed23a7c7110e1e00ec01e8170812b0adc6fc809d21a6083c8b982b3012a355c6f38e07014e112c3a780691a591d3e013914b00be07dc3ad80130e82202c1f14095940a45cc0f782b322920adc34e86a50b960274869820f0dfe0254034874f0842114c8c2826915162a4431e8a8ca30b37e46aa8d631a42394c225914a812b083c05680ab014e353c6909077012945ce15b869d0d4a172c50290d3041e027403482b322924614163874f8dfe1d4c3a780ad015634a46938d3d20fe17d46634753888e112c728474f9bf21c0437f874f1bde36ac7288e530bea1ec45da8cc70e9204b48bf474f8ea6394c3da914b0e9e34f440991728ea71c0437f8da11bee17d41c58bb5198e0f8c096881501421d4c3bb514b8f5a1ed43a0874f0eb6204c8a55185856e0acc6fc809d21a6083c6f38e071a5a112c05582c71c1e0e2c1f1880b10261d043a7875b0f6a460e02f800503ed46063a4917f8ee202828b3c0a10eda1dc43a087490eb6203c8a5d14b00bd451e44e880e9ccf38543738e109c8f1ed442688129bf3015402b8dee812b02546fc8dfb1ca6101c3d68e671ce21d04373866310da178a6fcc0950e161a9c34e86951c8e394c6f784071bfa1bb46fc84b70dce126c6574e53834207da723c099012a1eb43da87410e9e21b44098e47080e394c72b86e70cc6178a723c3e307ce0e1c24d8403080e391a869c20f056e02746f490d3228e024c88e82b31c02459c120517387160f8a8b3c03b034228146d291730f5e1ed43a2874f22ce204c711917da2da01541638e1f0a7645a4249917b9c3a45d62d7838b07d145ce02a917aa2cf45b43dd8817058e387c2fa84f9049a105c131842701190b1e37f82c69cdf1c047375147a1a60adc6f4809d22ea0acc7009167228e45ca8b3c1a100aa083c8b3917b83ee45e62d18e24a2cf28146d2916d00aa1ec43a4877122ce02828bbc5af07c545d6037916ea2e736448b68055041e02843b887490f620c1c02a90fb22df0acc7005147a2de451c8b8d13b1b8d434e38090d3070545be0ba81771b4a28146c85169896214ea869c2b7013a37a41598e010342083c02a82fb03ea1ec43a487711aba01ac8b686a90d3a434c05080a51b8e45a4191516d8dfe111c225916b9c3e427c70e51699aba01ac83b8e23089a0284051810b1a5d434e8698a051b4a459e0c081751c46459683b8dc6a2c7009c0519136a2c3427c72a515f9b56427c6d9515d80b6000c078515b80f20b143b39159915a1f328aac66322a9455e44e8782a2ab1bfc6178c270c8a30828a9c0ad21dd4546386870b0cf1453e3c1914d913a1dc23e9c74f0fa5452e00383e2a29301b40378da2a28f36940be8d90a28b368c0be8d8ea287057c872514180a60bd419880f122721f8289ec817082944e6455877ea26f016c899c0a121d343a43ad511f91061e4286dc2ad2265027688f90db013a1c4438682bf22670acc14f511580aa1c0405087710e920e0c3d882fb03e9442e87d90f985f60e0a86dc2b721b635146ff910b21f2) (ReplayFast.packedGroup 6 0x372a920c773247f220c3fe523d9c320c3c6c8523b816a05f4037833f061e04bc90f91570f1d48e63ba824b246f21343e05229835e48a2918c17f00da48c291ac1af054548ce1548de6902b200440a523186f204bc3ff884d0f2546168c280a0a45f06bc0f2522d8ede0282915ce01067e3862914c6ff0e020a141305227a35a063a912c049035a0792911c051014601e402e9221a3561da290fc0b501e1487619f824aa437119428984fea43301bc1254aff95fe028290bd0d5017a05ca90ac7110e1a484e15382a90549484646087ed91661fb2907c051015205dc0c780f1241b455c3cf520b91061efa8fbd11d140a2bb4354869d23d343fc190511da3d2369488e822d1b7947a68f48d7515da1aa434e91f7020e0ab419051f7a3ee349a904c80f07c5481e354869d063d47de8fb8dbca40b0934901c07924031f048fdc84d0ed547de118911ca3d3033c576911d0e221c3c37f91e9065e47dc8fd816d185225ac27691ff81aa2f8a8fec2910e8147ee354869d022e04346938321045647e61568da4a3ef1a5434e870b0dfe1bbc61451f5909a1d328f8c709114222cc4585123814243a6874805c827f005c01d8173027d2c56891819295ff220c3b94af787160f82576d1ed15d91d5e3ab883095db1bfc59c91f1223a1a5434e86f50e161bfc196832915ee2c5437784e109e62bb457f84650a461ccc27f91f3918220fe459883ea3e31bfc88e8329162d47be8ab87bc9147229445151eb8eea02828a8cda7140a364a41cc83910ae231a415c8b31055447637f89cd04ef09dc8f5915123de28148f88d9323e637240bb80531c321c443878701028204f400f80bd02e647dc70c8e0300de02b437f84251c6247d415c8deb229a06842ce824d0cb61eec32e911ca3eb3864701806f23ea38f28fbca051b2605dc02986ff1b72021c15a84211c7a38c403891f5888e454a8f9d1f1140a364c0298e190dfe1c040a0813d2276007c05e81431abe35fc03580a7005e01e43b388ad0ede47cc15a84251c7a38c422380a120ee061471b51f38e221c3437f82a3148547c650291ed0d521a7419051efa2a2369c8f791eca1eb43d43dc51efa2a21aa434e8201063d47b637f870123be2e5a8f5c277059a478a8f3c205063d478e37f8a42a3bf1bfc8ef91e284ef09dc8f0c6ff0e022e5a8eec2510f7a1eec44e88ad0f621f348edce5323b316748e4c2cb0cba196a13bd15104ed1cce366851b0e6509de13b91c923b6369a8e4c27723b247248a88a05060e364a8e8ce31088e38f26dcc6ff0e0236e28e4ca0522a2364c02982630d2a1a7438586ff0e0237ac8ee8dd9046a06b41198d3104c21bb470c91c91c0602ac134805b1abe1d740ad88ad1afe1dec05891d1065630a28eed0d522a21bfc05e8d7f05ea2b228ecc2771b4e0bec86842778dfe477c13b4db984c2007486a42779b720dc4354869d0dfe09dc50291d884ef098c37f87011b4609dc0cd8260903702f40a0427784c61bfc3808da304c2006401081af036a0aa415a84251b3e36846d28dbf1b6609dc02a81f500e2111c6a687b5011a2134213881b082a0e2421c8da89b730dc48ee91e11b714796016805e9b734794354869d0dfe479c13191e50d2a1aa4352869d0e161c3437f8da504d22ce46a6831f008a07f40f686ed1b7a164c61486e7080236e28f4c6ff1591479e119831f1671479634a86a90d4a1a74385870d0dfe367c8f1831f040a1bb46de859523ca2c1458585cf1629479637f81cf182d478e37f8b38a3c31bfc8ef51dd8dfe47748efc375185547761b891db940a1aa434e86ff23b30c8459c51d784de09a46ec82371c314746380815b1afe03640a1813c82b71c040ad51c98e02009c0148d5f1afe056e05e815b027d454615d82ad0129263e16e83750689262e21c808c917b22fc45e90ba93130afc37f91c9057602748e8898f131218f48a8898aa3ab368c2fa8db2a3a7117c83451d1856e08541168dfca39f08546fb51cd842a368283dd07b1a4d29ee10a8dfa8a4f04b42938dba94e71bfc54b8a7b14e62974251840d1ca1472e1168e70a3930afc15d8094a34b112422291a4a38f088c6e951c5817a43528e1d1c3238a35240a28d4ca38b05340a38d74a38735dc6ce814b1a9d47066e681771b2d46fe6e2817502ee368c5028d8ea37b0934896c0a1225a1eea8d7c8ab0f71354e8d78d531aad46ee225919d07fa1d4a8dcc6ff1c1e427c7035115834244528dbc6ff08424674213802700f546d60d085af03f546ce44e87b0a36302ac0538d20a35f09dc1348dd4a35b1e7c8d5c89d0ebd194602a82170ca146a62fa8df6a34f1bfc223844b234b37dc84f8deea347014c050914f01f1468624984a30a7637ea876c70d0e161a9434e86790b8643b473047eb917e1faa8cfc30716ed467637f909f084210d46b14cf98b4233e28c8c0ad015634a28c5c7bb223b45641644d5384ca354a876c6630b462de268cc6ff17022df43208b76812b025488e46518052016a04ac2b3012912fe6fb85af1ca1025604a82b7097e194468c8df6a1a722b43b34e57a1da0b2268cc2b7013a1bfc84f85ac92330b1c6aa4651813a0adc04a84bf0ca2434c1078919013a1d262d785a31cad1d1637f8da11b6616bc84f8daa897f281404a82b7013a12fc6d085a31b7912fe04e86510bea025415b84bf2316))) (q (ReplayFast.packedGroup 6 0xe34051927b055a11521c6c59f1a3604242d284f70dfe10941cb8385213e438c0c0806d00a202843b68771115622743ad880f0cc20ab41c68e430b5e37a46f6802d0456017a330c59f09ee014494b91771bd5169637f8425070a1a7484f86a50b960914871818100da01443808371067e0af42d280a101464674936872d177216bc48c45a58d3a1a942e581810dfe1c043b988830ffa1694396837f17722ef431d8bc105a226f40f985ac8b4b1dcc44187fd0ee2227440790e300a237fc72c92bd0a460f821c6ce2b1bde477470e410982120e3415882b71c050e362cf810909ee438c0c0806d071a0acc15492971bd638642d780ab042e459a27bc09d1c790e360848e03055a1692084cd1b0b3e438c0c0806d00a21c4438686ff08421094213802100360e141cb810905620aac7028e01005a02ac92880a100e61db415188ab0eca1d6c403807d00be0edc6a9820f0af607a2084cd1b0dfe10940108701071a0aa4130810908ab0b1c89b410984c6167c34e86ff1a36427c35285cb084a0e5c21084f721c60604036812500a21c4438787010d4e02843b688ab0eb6193c39682c70cc22ef45dc863b178211545d885131752130425b810d021205bc8e1895a8cc301b402880a10eda22ac3b286ff0842109c37a8129067a0ce403f91b71aaa34346ae85af042e1982327c0511bfe389c727821723c90e362cf8e17071a028c92844a1804e01f21c6c72d0b3e438c036818100a202843ba884d110a1dc444e880f0d3a1bfc68d909f0d4a172c27b86f50e024a5468a8de70b5e33f45dc864f067a0ce4308805123020f9c1c684a09a3713e42cf90e3030201b468d8e0f257e38c415b82ad256a4ae295fc4f91a36383c2cf8e6321c606040368051067e1cb495f82ab1c3e02ac05087732583220c3fe837aa57f167c27c8e630e5a346c707833f1bee0c0c1b886a90d3a1c0418f8b289a37167c27c8e6321c60604036805105660ac41548e311bee387c39680ab01421dcc44187fd1a364af6181837e9a37167c871806d0302014427c82a91c3e02ac1588df7042e398c1598e310e5a346c27b86f5067a0ce433092bb8b463982330c0a10eea21344428771113a1ec450581f90c9e0694188866120d14ad605592b4a30f398c352869d0e02461a95ccdf71c3e477610b9114a30f172c25f8bb89c930c0c6fb459f80da014437f91870b3e477415a84251c260e5c724802d058e35b405182af0572388c6fd82690342085c125920980be46ac3de51dd8b3e461c03680510dfe397c15782b905760ad47118dfb1c6e384c05581a1042e05fc9048e552572103c8ee52b980a202843b688ab07ea1d6c8f28e48a413110c50585a71ce1460602883e28b3f01b40c082af05720aec2cf92971c3237ac9408e388b3f0ad415c82af09ee13e40c0918700da1bfc2cf909f08420b1c21283850b4a44dc22980510dfe196c2ce8e431bde387410b92b89c87014422491811c8544de05580a31ab9390e02892088b4b13e40c0806d00a2494470091b91bce028c0138449042e44da2cfc2b505720abc02886f51a36383c70f8df70156068410b8e61250239441fa8e43005a017c3ad88ab0f5a1ee472981f5049616942cf830d04d6099c8345281815611242d39280a573068437f865b0b3a07dc50587b10a4a22743fd837aa56f085c50552b5855a387a958c26924e9461e8c382bb256238da959c65d0595461e094812d00da01448c382af05760ad493d8e0324e23864051802704d2461403c52b1867e0ad47095187867e461c15a9294a30f0cfc27c8129025a01b402886ff08920ad470792510842028c0138427230d4abe1fd84baa55b39d42518d9aa5570b1c6b6527b9c6e357c27c927aa4a3384c6ab84f924a14aa66c98d97254f4a0c20c52a580a24a8e003805ca4d31dcc441884b1c06381c6e28e131c2e1cb4296853f24d1493e396924ea5431cb460347778eee0282945c33f0dea1bfc38085f509f213ec9418bbd049e094420a8d1d0e520d9c945529f9b3213e46cb529d9b36111c6cb529ba372111c70b52998a7a0652870c6ff21c14a5e37f8e2b1c6e427c27c8e30a52b46e427c8e12a527000c02e5291894603ca947c42708414a3602880f289431284834528b8352069c944c62320d147568fb91d51b7d10662fa8418a497492c6d4528789264a1605a80f2a5070cfc0088013026a10441285281845e459e0289166a4ff427c72f47538ea639642218e62a4fb1db4050527b858e38c293cc05100c549de031884d0ec549d619f8a28a4e745246d181a11415457e37f84450892457a875c0a121d60b2a938c6ff088a1124718926fa13e38aa936c2c71ae145868b08e5ea4d71cb427c8c06a4d30fec70852679c06383c39684f9199549962fa8bac9417282c0fb52438dfe111c2259242a4834904050509ba1360b2a44ac8b3112a1a428fdc07923f61ed2931c7011662301c1ba8b8ea4c30144109925f8056016a92ec33f06f1496e8d587cea4b302a410b910ea4af385c9148de4a4ab014402e525380de01ac0388d5724a30b1c707524f8bea397a6bcc027005235540ad8d78a49b0144925c02d00b9469637f91a4a4930c147185247860a380a887c05122ba21343da81f5001e0014887515d80a21d8c3c3915ca48b43ec88880f0a1c711348714881910207e2921cdcd213e) (q (ReplayFast.packedGroup 6 0x4b48b291e1012a41dc6e185af042e26da907d20f0886042429b84150dfe0aec71e8e30a41f46b4084853b092601b4028920f01421db43b888ab113a1d6c40783e1070a001c1c58ded00be387c10b8df6a41f105408481750576478683b8dc8a35b0aac20a810900da014415784f70896346c407889d0ee202840ba9077055a372268dc44b07b214ec24980511a360e141c58ded097e0f9a6f6c6ff0849346e2258dec976f197437f8701177a190454649ff93e627dc32289fe951b1c045468bb6882b0424354869d0dfe1c041b88415015202ac05191651a360cfc8d682ab233a41dc6e68dcb1b8645a415783271b12374418785f5164946b608484150152028c8f080ab22ca346c19f82ab058e46b28f0d0771a9d46b61ec86a50d3a1bfc38082af0b9641dc6e68dd11b8617d43304d1ba0ee0aa46e24415882a1bfc7278108882b05fc0848051082a14ec29b84930a7a343468d8e5122d2365c05a80f30efe22ac3cd9077032a373268dcd1b082a0cfc20791e0a2ef1dfc83b88ab1ba21e6c0ca4d0d8a6e14f40bf805107b2110c3a990771b9a0abc15c8e1f1bee085c03191ad0329105668d817f021201b402880a10ede1dc4456889d0f1a1eec40b87831a1a483c20a8e5122d245dc6cb520f9a1a01b40bf805101421dc444e87830212496415c920ea4b314ec2498051250a344a907c1090a6e14ec2498d1b00da05fc02880a10ee222743c186ff230606842938d13055e46048dbc4570cb54606028859d1416085c10f8e249a2739648b48d9a8a4f05fc03685269a1b346c036817f00a202843b788ad0f1a1eec40b91b7082a01b40bf805101421dc444e880f0eda22ac3ad92a5230216847304415867e05fc03686f50dfe1c0427d92830bea1054128824f177a109c311800f033e06a40d382630e5204bc0a1836700ee41a46868d13008a02428dbd20f236e0ae4731520fa41e346c036817f00a202843b8889d0f6246dc6fb8e1f042e495e18190faa41f46dc1578e62a36f346c036817f00a202843b8889d101e1dbc45687bb0f1a04249418dec9a37042468d8e718dfe393e29b8e3d88a2108268dc17f021224647278d1b08961d4c223929b22d20ac494e9077234e0c3c6e692590552387a68dc17f021201b402880a10ee2227440787831a360ac47078e3d1c0e45a48bb8d8e9a37393c0848e430552346c084817f00da01440508771113a1e0c738918380a237bc8b48d8d22ef4a1c29d5115892603ca738c05101421dc444e87830eda22ac3e583710dfe1c0429d84931ce245a48758217222a459e1308263058944563b8889d0f621db4455875b00a2066c0d781f5061e497c6c550eb80a248f407b8d909ce31db445587cb0eb61bfc3808e1d042e0b141318261035e49846ed4d1b80da05fc02880a10ee222743d8876d11561d6c1ec8d1b1bee12fc70f82172305346e036805101421dc444e880f0716346a721c06d02fe01440508771113a203c7078de71ce2381c8b48e431b1d39c6028838b0b5e2f065e083e89c9f042448c83710d521a7437f87011c2e398c1588dff1c9e1d4c2079169064e366c83b80b5061e37445928129241d393e70b82b11bfe05fc036805101421dc444e880f1c7a39648b48d9b1c8714ec05a830f0926468a71ec38b1bdb014468dc3e11783124c29d4ba98eda22ac3ad8e17056237fc930925692330ae40bf82af123227ec8b482b51bce38046c78af7842e29ee187910e93f727ec2cfc4430b3d24660bf806d00a202843b8889d101e24644fd853b092605fc0369169056a379c2938d8e93f70ad470349198a76124c0288af70b3f0ad47074527816a0c3c8d141098d4a1a7437f87010b3e042473a8527213e39545d48bc1176238dc48c812d055a388c15b809514f637ec2e585af136d246673a8919089601b402881a1055a16bc4fd8a0a97632f04036817f17612f0605192aa976339d437f909f1caa112c02880a10eda22ac3b28bb11c460b1c2d28d6c97631bfc84f8e751caa112c02880a10eda22ac3ad8771113a203c1558e751caa112c0288dfb0b5e4a8c1f14ba98b3e042473a86ff0a4e427c72a844b00da384c1588dfb0b5e2ec41598e3702fe2ea25d8c1091c2602ac1548e2297530ac46fd86ff213e3954154916713f7085c71145278b3e042473a8e5f0a4e02ac71182ad1c6e0aa470985f5067e0aac73a8dfb13f6168c73849fb8d4a1a7437f87010b862ed24adcdfb1cea1a9434e86ff0e0239542e586618b5e2ed2293c59f021239d472f84470cc238dc1598e130bea149c48cc2b71bf5149e2cf81090566384c03681250dfe1c041568e23012a085c4fd91150a4e26e2330c59f021239d4223806d00a205fc050876f115a1e343dd88170cc20ac470985f5067e4a2c442c251001e04ba330c59f021239d4223806d02fe0144050876f115a1eec6fd86611c2617d419f81a104a119860848dfb0b3e39d4223806d02fe01441548e23042e43ac3318e7088ab17cc834438d86ea19040fc41098b3e346c084838d08aa198405182b724f51986084859f1a360e3422a90e3030201b402886ff01421db445587650cc20adc70c85a524f51986155838c88ab0604036833f0556115415590e300a2028433087730e5a4b02330d0e300a202843b688ab0eca389c37f926d0b4b09a494784a0871b042468d859f0b4a) (ReplayFast.packedGroup 6 0x1f2c53a80b702121c2c38686ff042e346c32784131c86334431d867919a9390e32082ca882729d410b806d00a202843b688ab0eb6104c8704d1b87ce374c0848e172372102c72192a11751193e050876d11561f2c37f87011416066c8b343e79bb601b40288dd301421dc444e87b10ede22b43dd878d0eda22ac3ad8a7507b20f9c327833f1bd613dc10b85af1ca5193e34e86a50b9602dc084806d0dfe1c045d68baf026a04cc5d5800f0166050c322824b1b0a193c1318269009633260448d7087cf1a746e986a507b2172c6ed8a75021201b402886ff0e020f9c6f58e0309ee085c2d78cc71416332c0cd863d0b5309841318e5687cf04246e9869d0d4a0f642e58ddb00da01440508771113a203c1f38dff1a3616a46fd43e79ba6376c036805101421db445587cb14ea085c959869d0d4a0f642e581090dfe0f9c2d7917719910f9e036805101421dc444e8783101e29d41f38e75250239e26e9cddb1ba547667158deb042e47261fa91e51c5146b602880a10eda22ac3e586ff042e46048e450eb856a380a6edc17f02ea47842d54dd39bb629d4084806d00a202843b788ad0f1a1eec8758deb067e04d4099800f0286092c131826904ca35543a08dd2a1d71dc444e87b10eda22ac3e580510dfe085c8ed4e11867e2e3a6edca75056a380c0bf8dda94eb02dc08486ff1c2243ac71382b7012a37a453a916b22df0acc70085f50436279a53ac2b71bd2389c38886a50d3a1c3437f870107b216bc2e58cc7175645bc12285f50492387c53a82c7054543ae15d8e11816e042403680511c3205fc8d68e2701421dbc3b888ad113a1e343dd88170f06384470e916b21d60ac49538e00a1d73864713817f02121c2c3868de921d6388c71ec72d0cf21bfc66886a50d3a335431d85c31995384605b8e1902fe01b402891ad01421dc444e880f021238447138d1b1c7938461588e10a35b02dc70c817f056a38467088e00a2d71bfc8b5441380be01b402880a10ede22b440b878d021200940038003004e104c09891ad1ae2109c0a18263012146b6036918980a2085c87750eb8a7612c424990eaa2ef46246634e3d87b21a7435285cb1c3237a47138e230e5a16bc6654e1180da014405b80a10ede22b43c6876d11561d6c1228109245649ea6edc06d00a202843b688ab0f961bfc6f3821723b243426b1ce2309463642664c6ff19aa33343228cc89a3f386468b8e26816f0aac05b4d178e020cfc3968bae976314ec907853697531bfc3808e551c2639d484f833f24ca397a440c10900da39d47098bb11cbe1c9e1c5841880bb00a402e45ab82fe060471b439191561d6c03140b7855a02da1c7c881014102de08486ff016e0e3c15791d10a5a49ba1c7c0b7021201b4028838f1c6e47840ba82af0a7614b424980a11c561dc48b4889d1b261e0c936438f816e345c6f5810900da014437a86ff0e02060415784f701421dbc45687bb102e14b4715909f1c620aa470181a10bea10645d68cd1049a105c1c7839106820cec39392888a5b13dc6f586a50d3a1bfc38083d90b5e172c6638bab199618f41548cc91c060b3c1248a74816f0424354869d0dfe05fc05b852d0a6e0abc29e85ab0a62427c8b48327253a2ea48d3830f16d619245b34ba9a2ee4962298c5370dfe14c22d5c5370dfe0f64298ce3d0ea514b637f82af21c639d4225844724fe46b205bc17f00da014405b82af01421dc444e880f0f060f9c68d9183016e05fc0368051055e02843b8889d101e1e0c1f38d1b0eda22ac3cd875b0a6e14f429d84930a4e41dc2969169032a3622296cdcb032249840a181471bb647f46b143e78a76124c02883e724b102de0848701055e02dc6fd8dff0e5a2ebc19f9232816f05fc0368051055e02843b988831096042437f8701016e0f6484f8ba90a5a0cfc5d6924f175d14b62d5817f02121cb4298852d0552042434e870b07f6384485684c919ad2ea60bf806d00a202843b788ad102e1eec3c681091752438419f81a12506104c099824b084e01dc0a18263011e35c205bc1090d4a1a7438085cb235a02dc2d78bab19960cfc395c72d0b570aa470940b78ede22b43dd878d02fe042403686f50dfe1c0473a8d1f17520cfc0d08bad175e04cc09a824b17561cac05c80b706ce185c2d590688b531cb42d48ccaa4f74a4c09a525f860607ea8d6c7011caa39643968baf067e0aa470350d180a202843b688ab0eb6017c0028a0a9cdf011c04545318e5a14c24dbcdff0a97169c73c43e787b20f841f38385071637b425f8e62882b0aa47014109821210542a580a90156478415691648a97152c15b854b136e105437f8e2b213e0ae48e891ac8a97042429b853b24be152c86891691cdd49b605a928ca1a31a7435384bd01fe434292fd25f0c7226dc20a86ff1c5646b484f91d0a4bf105427b82bb0212105429d8537136e14f4249806d0dfe37ac71591e1213e45a415a81751c62364c70191ad081e02d40d0928d0efe1e1445588830f361efc0c8812904a1483e26b84bca35b26dc084853b0926105403680511c5645a46c980b502fa453e050914f01e526de084853b092610540368051136e0ae427b82b7089647840ba80a10eda1dc4455889d0eb6203c02e800707c126de8d683d9082a042403680510d4a1a74380920f09ee172c2258d1b101e22743b880a102ea)))) (q (q (ReplayFast.packedGroup 6 0x35cc10b830f21f5202e3808141017a38046bd86511bcd0e4605b8db305720e42403c179021241dc6ce43918716110c16380b71b4a02ac6d08217100e14ec249805107c20e444054807816e368410b82b51b46068422180710156014437f81090142282c3b6859d1156196c3e592b2876b01746bd42c7816e47dc37f8701055e0b1c6d384f70282007c1da85f5082b109471843b5882a0b1e15580b70dfe1c0416383b5213e1c9e2128dab003e05021dac2c7055e02dc8fb80510d521a743808d1f140a050419380af05520ed429d849308c61c9c2fa8df71b2e068418780f50f0a220c3d992bb03f51c9e5028e0f1b1e060c188446380a2366c70b8dff03060c3c5d4878511061ecc87d821f1cf10ed61548701028202bc50280b723ee0144084830d062246e43938df71b2e0684396830f165203c41248785144e220c16787b3170a18ec0fd43118e0205040578a05016e47dc0288071088e17d46f38d8f061e03c43c288830ee6028405480a31b8a44ec6ab430d816e04243808141015e28140288e171cea2ea403790e30f0a220c3b989b501410b1e15780b700a21bfc163853b0926247c2058421084a109c00f8385072e43546d48dbf1b421d14016844b07d2202c4068813115622b442688070e861ed41db83b5055202dc8fb86130aba343c02886f52292368c0d08e53236a005410f821306220c342319192923f0b1c29d84930a6e0f64157869d0d4e247c502920e923f0f643a980b700a236fc6d08db31a3616bc1c5922907d2367c409819d042621343da81f6858f1a7415786a507b2172c05b80510dfe04245e0840b084a007c1c290d51b7e36ec3a2844b0e5a0f8c48f880f113a1dc405080a3058e35325e0c69d055e1a941ec85cb016e47dc35486a70ea6347c502832709820aa440b806f1ba617d425f8e5f1b2e1cb45e04dd38e0205040578a05016e04246cd92ad1bfe0c3c8d189b58152028c4da4d1f8552346e05b91d49a1b01bc8d14bc1894632c240bc69d0d4a0f642e58e131232205a5d4c0511b3627946ff4a759b0201bc014912293d7060c6cd8d9713cf17d46c749e5861e03c24dacdd1227635c248cce170b5e379a40bce171bce363c396830f16f51cae2d38dbc8b4b0f841f3d1310eb504260c181871b3228146dd40b78dfe042405b80ab07ce169489b82c7256a0aec04e82b7012a45bc6f445a5855a0f9e05b80ab015204241f385a50e56459468f8e228e570aac2d28109016e028c1f386ff136a357c27b82c71c6217d4600464f9bd613dc352869d0dfe172c71585af198d169608480b701560f9c05485a522ca38647138e011c460ac43968de90c9e45e4665464f816e02ac2d283e71c020ac432745a5882a0aac4da44138d4a1a741ec85af0b961cac66543e7855e02dc05581091c32498c15c9206816f042405b83e70826205c04e82b7012a105c22591a705664a6c10b85a4902f0aec20945319c3e1114711441382121c042098e1107ce205c87186ff23a238dc84f8530902f0ae440b83e7013e014448c89b524e237ac71b8e2b042e14ec25884931b2602d4946877f11561d6c8e449b58212248690392629233205c20983e70dfe110c22489191c6e393c718491987ce112422180b702120cfc48c8e711a19246612287110e1a1c0472f82c7054635b41348a2c902f0ae405b8e1907ce0424354869d102e38748b584451c4622068b4832724c5205e1f380b70886112470f8e711c45104e1f381090d521a7437f841321c6167c225844725360ac43938531213e45a419392631c611c9e37f91608b3f1aa434e84f71c2e0ac418f9262882f45b4713441387ce0ad470184132372102c22289191c25104e224859f1ce2384a1f3c0b7021229d41f38413013a0adc04a84170456169602880590d4a1a7437f8701136a27ac4f38645049217d431e89e5213a427c2e54417816e0f9c20982b7012a027453a810900da049402886a50d3a1bfc1598de7042e27ac4f386450c7a27942e583d9237246348a280a11242395a209c2bb07cf29d4084806d00a21bfc6ed83e7056202843b788ad0f1a1eec40b84131a36169439384f71c56427c71885f50832105c0088013084e04c4126814304c609a40478d5e8e4f376c03686ff0e020cfc5d681350266003c05980b50286092c131826904ca46746e992a91a2e17d45d491691ca1169668d84131bb601b40288a7501421dbc45688170eda22ac3b281090dfe220427b87271c620b1c2d28d5e9103346c2098ddb00da014453a83e7056202843b8889d101e1dbc45688170f761e3408486ff0e020cfc5d68baf026a04cc008800f0166050c125826304d209946e98d170c8a2f044404dd39b0a35c46f280490111346e2098ddb00da014453a83e7056202843b688ab0f96042470b86ff04563004603863d0595104e15c83e79bb629d4084806d00a21bfc6e980a10eda1dbc45588ad0eb61e343dd881707ce104c68d8e2b09ee427c718841907120fd47144d1b8212376c03686ff0e020cfc5d68135001e092c134919d1a3646a46ff4d1b9bb601b4084833f026a000c028821700b5104e1f38ddb00da0144050876d11561d6c53a841323b1193e352869d0b85104e1f38ddb00da01446e980a10ee222743c180b702121c2c38684131bfe460c71e8dfa88270f9c6ed806d00a2374c050876d1156) (q (ReplayFast.packedGroup 6 0x25c02e8051076a02743a2914b1ca5025602e82b30e020c340a08017003a281402f805d016e47dc1da809d012a0e44188913b03de26240f28d528623026c05b91f7237e17d48e0409b80ba0c4415b809a8623105402e409b86221bfc38091050622017c37f909f00ba02dc0288da11b56369410b809b013a112c2d782b324e50c4602e82b700ba0c4420ac415055a26d220ac0ab00ba02dc8fc431180ba0acc188805f00ba02dc8fb805100b21c041da809d012a0e442258447234e191c31f86492372085c4de824921390ed615d805c86230174159831100de01c47074311816e47dc02f805d061a0acc15d8391013a0144050876d11561d6c40585f523ba37da186c05d05660aec68d405f855a017605b86ff0e0201746d38141003e105405b805d23ee017c163cdeb02130ac470185f5057213da02fc0b700ba454402f818502ee478471b405f858e017470c80b722a2369c3808141017a35fc4da86510eb622ac3bf876d00e202bc02880a101e61114249853b1c6d017616380b70dfe017484f805f05620ae41868179021214dc5d48a050aa23672186c6ff213e02dc38087270dfe1c041869105016e01446d28d87229236fc055844b01421dc444e880f1bda0e141f08493094614ec6dd430d816e01445028da5229236fc055844b01421db4455875b1bda0e5c925405f8dfe017484f82c7016e01441868097013e042429d8ded1752124c1c28397140a36a46d28dab1b4200b410b85a500bd0c3616386ff00ba427c20580b7061a45ac6d58def0156281410b8d98861b0b1c02e86ff0e02441404d840b016e01446df8da51b421d1422580ab042e43448a5800b03ed026e37f909f016e014415a8ded003e0e5c86a8da91b4a36ac6d08da3005a02ac10b805f0eb622ac3d6872b1ca5017605b91f701360c441588d1b140a27ac04d83110562346c3808141017a0b1c4da8a05061a014402c805d1ca23604707802900de118c05090e3076a397a231c05121d1017604d83110562346c3808141017a0b1c4da8a0500a20164038805d01421d4c22284471cea0ed629d90770956046a02ec0b723ee0ac4028876d11561d6c02e85f5076901763b688ab0eb6014402e8d8486230c3404d82c7016e1304502911b0622060c0bc81091b12065c29b4311858e026c18684c1136a28141888af722d50c4604d82c7061a130405b91f7062209142318447081e167a231cdb904c601c43808141015e446c0a189b5140a0144050876d0ee222ac44e87650eb61e0c23185a91af201e46aa805b0516471a2d4c071100d118e0288d9113ca37a2188c701028202bc502831108c5130605b8dbf1a3636946d98dab1b4201c422384c1030604248b48d868983085c05580b723ee014437f870101421db43b888ab113a1d6c3d884c11b0e0c3c1c781f50c76066c2d444c1842e02ac05b84c1017619446ba44c1816e0144930805b1b3e009401681af00460e546d4430d81360b1c05b91f7061a0ac468d8a05136a27ac68d8701028202f41ec875300a213044068a751c1d20363808141015e281405b91f700a201c429880a10ee222743c191150a75130668d8701028202bc50283d90ea602dc8fb8051098201c40508771113a1e0c298880d0bea4ab4079480d80a24a44709453193ce366a260c0511c1e365c72f806f0946453a1c8ce1f1c0217d4713430d87b2026c1638391140a2ea4163809b07221a7450283d90d4e2ec404d82c7072228144da8701028202bc1ec875300a213040508771113a1e0c48f809b058e0e4450284c10e02050405786a90d3a0c9c4da83d90ea60c342988db9100f098c8c444c18d4e1a741ec84c10d4a172c0388e631b2e397c25f84a3122514c670f923d1b22358c03891a2861b0e4450289b507b21d4c028880d102e0c3470f806f034212fc95b439187b21d4c05b8dbf1b66368440385af00e202dc6d2821701560144181838e81370ae41c882c70e022f04502911b0282050c05e82b50a62026c0c181791b2235cc6c78d89005244ec6a58269244514c61638391178228144da870102820ad405780510a6214ec2498d0f1bce36346fb806f01e61e1444187731a9a0282687c5310a6e1bfc8db85310a76124c1638391178228144da870102820ad405780510b3a343c10b8d1f1ca601bc0d087b5230221343c38d4d1b2e374e18780f89a9b1aa434e8327016e47dc20792629a1f0b1c91e8d911c4a087c8874531858e0e445e089b5056a01442988de91bce35e46fd806f234a02846fe876d045e4462298c2c707222f0450289b50e02050415a80af003e14c410b8d1f1b3235346878a7b1b2d366653d8d949a9b1a7435392af07e5343e0d0806f00a216748c08e53088a1ed46cc884d061e4572298c2c71c3e387491e8d910a6201c48d18d0f09260fca68fca7b1b1d343e7008531034246025e0c0b71b4a36cc6d58da10156085c5e0853b0962361c0c18a7a978302dc15a8da3034201c46d280ab021236ec8af91ac87230ae41ec8391140a2ea416389b5056a203470f8af79bee2bdc6cb4ba9816e1a74353818302f204246c4853b0a6e153425e49b5815202ac8b89136901b0e2c22180710e0205040578a0500a202843b6876f0ee222ac456889d0eb61d0c3c187b11016203448fcd8d234203ca406c701028202f40578a0500a2068400a80291afa) (ReplayFast.packedGroup 6 0x64c29f84071cb5026e03a805f057a0ed404d84150b3e37446888dc30d521a7437a870103de45a41938d8924c647b418784fb025b17cc2f48b1f025a2cfa0f7cdd11a22370c352869d0dea1bfc38085cb1b9616bc5ff8b95184a07bc60f459f82fe01b402e80ad0b3e37fc69591a70a6e14b43d088830ee602840298df922d236322cfc0ad02fe01b402a859f088e02843b688ab0f3616a42d6c52d0a6d16a60bf806d015a015422380a10ee22274407805d0a76124c2938d2522d245d469a459f80aa02b40bf806d00ba351429b853b092614b43cf87a1113a220c3c187730142110c68980b51ba514b629e803b0326050c20bc45101151056288817f00da1c44387816f0a6e14ec29e8493082a370c6e892431a9e015405380a10a4e1dc46c4889d22d2203c8ba8dca882b05fc03680ad082e35540a388cb0829105e0bf806d00aa10540a38d71088e149c0508d4b0ee2442c44e838b0b5e203c1f444158dfe16b204dc05f082e105429684ab124205fc03680ad00aa111c0508771113a203c04e83fd09f6347422380550d4a1a7437a86ff0e02172c72a838b0b5e0fa45ca8c25183e1b3419e8339013512ae04e8e74882f01746a2907b2542350220ac09d1b9d0ed602e8d2f1bd2371c20b8e27013a388c1da85370a76135c25583fd0d3a1a9c70e84bd0b5e45f4723841489571bfc380819b033a09841458dd6882b015492f43b580aa05fc0368d5d014a02843b8889d101e14ec24985271b2245a48bd42bd80ea017c15e424b80ba1bfc3808d451a5a17d419f8b9680bf0ad4354869d0e02017c707833f063e392458f40b78d4a1a7437f83fd08ae12aa02fc0750b3e41dc05b85a9076a1984490833f20ee05fc27c805f115a1fe483b817f24ba042c125405f80da1e343dd841500bd198683b805d20f624821dac33f00ea05fc03687110e1a1bfc38082a3076a09a40538a2d119e28bc27c840f1bf602840d092388b5341dc2d440b7a0ee02da2cfc6ff0e02167c6f3833f172e2e3c20684f9171237ec327c4510a6d167e03a80550b3e14dc327833f12421bfc38086608c9f14dc29e86ff0e0238046e280ad1242193c330cb97081a11445c4464f82fe01b4354869d0252064c3d088830ee6028420789fb23be45a419346478806110231fc17f00da1bfc7008d571b8a051c05385ad832625ac4b187a1081e2bfa2d5c7730141167e02a807502fe01b437f87010a96167c19f85a9124213e46e780ad172e103c050877311061ff426045a9813a388a2cfc07324a224822a5c7110e1e1c3438082a302de152c19f859f0b4a13e49588d6c8b4b1c045c7459f8e02371c6ae8e23028e13e44ab454b9aae3714709814709f2258a296c09d1bf51306181925c8957171c32d44638ff2497220ac2631522450c0a18d83016604ba1dac09d1ad90c3602a923a80eb0aa403a412d867a0ce43949068812b461403e40758d4a1a7437f870100ea0abc8ea817f02fa16ac7188deb1c0613dc6c991690bea172c715864f0b5e04b45da4075a2921aa434e8095064e0abc8ea830d076a01d47188deb09ee364c2fa8307016a068402a83d90dfe2d9c94b853b092603e43c288830f6607ec2d18e3880eb1aa434e83270dfe1c0419f80751bee365c7318055034202d41878b29164a1cb43228e5f03f614ec3da8493109a1e1c07c40758d521a74193807508270c0c20a424b89f24a7c1878dfa80eb0cfc37f870111c22c84592840f09f214c42fa8411016a37fc73a81a10a76124c29380f90f0a1e0c441889d0e961efc3c78015049604bc012807504c6050c66443b5861a0abc354869d012a0c9c35286ff0b960ed47188deb1c5613dc6c985af0bea467a1dac69d055e1a942e5830d23aa1aa404a83270e020cfc1da8df71b2e398c25f830f16450ed618682af23aa1aa434e8095064e0cfc1da869d0d4a172c2098415860a3632209c6ff0e020c3c6ca8d9b0a6219821dac69d0d4a172c37f8701164a2c8c2fa8dff0a963962186c2af23aa1aa434e8095064e01746968e031c1e379c6c7830f07fa385c68a86a50d3a1bd437f87011c0e172c48c8b2316ca2dec5bb81ef867a0ce427d8729013717cc2f49068812b025415791d501360ff40f7409b83de042c34e86a50b9607bc388870f0dfe1c041868e311bd638ac27b852d0b5e17d45da8129013625ea186c69d0d4a172c19f830d1bee394473191870b5e1cb45468e5f0723115c29b430d867e1a7435285cb0dfe1c041868537072217d45da87490b590e4634e86a50b961bfc3808dff1cb239e42d38bab176a10342288ba2861b0cfc37f8701061a17d45de872d12b50c3634e86a50b96396473a84f906190c462fa8bb717750c36380833f1a2e26dc5d541ef80ba1a9434e86ff0e0234ac6988d3d1a8a0cfc2fa8bad20f645a42e586611a69025602e8d2d0216025205bce13013b13e449040959c1e0abc70b84471bce015402e8d2d1b464524388870f0d4a1a746e28095014202946ab803b07fa170c3a492671c2614dc228808b0137041c0b640959c2e111c6f380550ee22274407809522d214ec7038493071624641f440959c2e111c6f38e031c2613e4209926880bf092c00781a1026a37dc27c8dfa80bb017415b86ff0e020254882805d016e017c1598da280bf017c05b8da51b42085c37f8095213e36ac205809b013e))) (q (ReplayFast.packedGroup 6 0x1c488d8157028644ec502805d1a5e34948d88d211a46014c0c1802f07fe01e43b388ad0ede028422290771a810ffe02e826304d236e4696438d85621bfc47e82b90a61092e502805d1a5e46446928d290306471469180b100ba2814692805300e2446c0a1818f0f3e1e8444e88830f061dcc07980a10926111429d8d4083df02c4078405f8556017a0adc15b080e047202fc041140a049402e86a90d3a0c9c02f913b2236055c154824b03de45446988deb1abe35fc701823723ae376490a8307082907be154913b024a2bb4502870f0d3a1c3435383ff046e48541579077080e0ff425d838d080611040f78e631b2e35a46f08e5f04de1cb4539441585ea280a125c04100be049450286a90d3a0c9c5768415049638c220ac7010282005c00e913b024a2bb4502870f0d2a1a9434e870d07fe104c157907708060ff42c984410b860e340f581ef242a37847318d69097e09bc50f41e983d2498a1ffc05d1a7a34b42fa82af1a89017e020805f1c620aa40928a050d521a741938aed0497380c2fa82af09ed02de05b926280bf010450286a90d3a0c9c02f806904950ed6058914084970aa40208a050d521a74193805f027e0abc35286a7049606fc20183fd080e04741d380bd0045092e02f812515da2814352869d0496114c1fe85c3076904fe01e813e876b07bc7318e49097e2cda125c7011036092a09fc7110e1e1c0409f438d902e381a0f7d2630a6210340f78b2a84971c4438782d5052205cc88d41ef861e379c2fa8dfe816f103405b8305165507a62068b2a816f36341818b2a8137014c02a8d8c80bf0494576805d1a7a0abc6a285f5055234b2020c05f0562010415c91d48083010402f82ab0562026a020c04100be0ac4388870d03de02dc19f81e9049608d414f83b520ee0e321dac7011c3e0ffc6f0438d867e0ed41c687011bc60ffe1328a28876b388c1c6c4f90b4907a605b833f03de0104125810b0d521a74380832124c641dc94f81e924922c7a0f4c70109f207a471191cb133d0c461ff85c0849702dc19f80410e022e3c02e907e816f017c15881ef02fe01048a4805d0e221a54352869d0e161c346968e011c1e092c10782351c2a1bb42ca829f1baa0c448a18d7b05ea2b345628e670b0602da188cd571aa6029c8f18a3b11a2103c877424b8082017402f82b11a5a1a54354869d0e16042c6c78321022e491c3778b3d13420cbc54f41e9860a4a7a020c05f056207bc020809b9c62380c15c84f70bea13dc70c805d1a621a9434e870b0e1a1bfc1fe86791c721704715866319f1010638581ef00be0ac438686ff0e020104707833f173a2e5c15c8e630c7a19e45cc404180be092c1fe805f03de092c1da8415067e01043a981e900d2092c19f804105621c4438786950d4a1a7438686a70806101c2c9809b06220a7c0468a9108a205b429a810709790c460d681ea857b03ec06641e9867e05fc15891490d4a1a742a581e9041e08d42e0838d057a12aa0f4c71105621c34151833f0d2a1a9434e86ff0e02100c1c885c10b2607a418884ab8e221c3415187011c4e354c93a41e9835a07a220ac2b11c2e0ff41588e011b8a49ac70980ad088e05fc8a48e0700ae02843b688ab0f3616b4223914902fe38046e280ad00ae02843b8889d101e0e2c9358e130e221c3c37f816f1aae18fc0a3853d12d625c429a864509260fa215ec2bd0bea2eda1dac2b900bd0af615e83b51b8e029c6a743b5815a02946ae438d8e0223a215ec0a10eda22ac3b282bd1b8e375c6ae8147006209bc03c42bd9aa6395a020c70f0e1a1bfc380803d00761d3c02091c30882255c4ac840d12a9092e15882b9049507be155805e83270fbc25e40b7880a381204dc33f032501d6896825080bf01d483b805f1b42369c354869d1b76026c6df872d063e07ba04dcdbb00ba349c6d08da70d521a7418f892106062cfc28b80b7166501d602f8da100aa36cc03880751b4e369488e86ff0e0236740bc80ad071a0af48ea8dbf088e02843b688ab0f96026c87782cb04c618ec130819b14150af66d38da1223a1aa434e82bd0886103c4408daa857b02b40bc8071076a197404d82bc876b02b40bc805501421db445587cb01360b2a1c6c07500be36946ce80ad1b4e05e46d080551b6601c4354869d0dfe1c046dd915f01421db43b888ab113a1f2c3d8831f239a0c0c1658b1f167e0e3c32e838d0b3a196c6df42bd80aa1bfc32d82b50b3a49ca04dc2191b79017e02f8e31013641dc71b869d09f2017469886950e16101c71986ef1c721b9c602409b80be01d4718809b09ee3864352869d0e161c3433c85c322aa38e204dce191b9202b40ba8deb00aa01746988215057a026c71b42bd80da1bfc380844509f243bc5c78c01049243aa04dc0b70a6d017e04d907700bd07be1818b3e825b2de43228d18813b13ec834405f80be1aa434e809d1cc6397c396831f1c922cfa04ec05f0d521a74255809d1bf6347418f830324c613ec37a8701025a47b20c9c6ff0e022e3c5cb84f90bea39d204dc07500be05fc036805d013634f46fb8e1f1cc6373402a80ad0326397c0f780730a6e14b43d088830ee646ec05041ef9c3e3734056806d0e221c3c37f8d6902de051c4b8896b0a6e192429e8b148327017469e8dcd1cc605fc036870121c61cb40508c07173a1db409488ab0f36) (q (ReplayFast.packedGroup 6 0x1bc19f872b84a21ef444e872a86f73a547bf8fa5045602ac0bf833f00a201bc3a48251001e001402d875b0ebe22ac44e876d0f161fdc3cf80a1026a0dec0ca85250a7a14dc7f5474984561d16055874180a2445c3de46ef80de05ac05b86ef03420414395889d0f7a094419f8e871e4a1c9c87987288e571ec4394c055060604fc87d472781561942385c43d0aa51bd602a92088ddf01bc0b580b71d2a3dfc02880ab02fe0cfc0828f2f045600a4059805b0eb622ac3c587b9025e13060a183fe82d705ac7c28fd71fea104603681a1067e09443dd88ad0ff205fc260416b816e1bbc208416982d61c8c0b446ef8606085403489a08cc3137433046eb814e05fc03687b50f62213444e87750f261fec050813106fa149434ad0772001198636c86ea8c93029c13481470c7d191e3238147028a3b1a323cee502963ca231fc06f067e09443e0884d0ed60e3400180788b5b1ec444e84f68b531ef444e87b10b4b015492b459f815a0b122a5c30302ad0e36037817f067e0e3409744119faa3dfc037817f067e042c7d280ad08223bb41348147049e1f04426876b0f26152a208c0ad067e05fc20882631522050c298c18f0a5b01bc3d0879d110622b43df878d1109104619f80ad02fe01bc12787bb115a1e74083818f028a3cba207d1590f75092e901824e816f02dc1258fdb20163fdc7ae8f89016a05f402a8307042a4912125c24b1f0a3f5c7fa8f5700da05fc19f81a1061e103a125c24b0a621044296441382fe0b1c906818e882301bc0d0841108263d022a5c079000604ba208c1a100de0154187854b061e06840378055067e1044128454b9dba09a4126841188221ef2298cfd51efe3d44776806f02fe0cfc05a8269049e1f044268793025e051c0a58fa502223cba20ac3fd1fc5092e12584150a5b3e047a9830f058e1dfc45587e1042a0ccc2038fff0dce400a27dc2cb0ba6400a20ac4151e82060c18784ab09f602b47bb44fb861e060c0d0805509563ddc27b8411913a1ec420844f780de1e7c3de818f049a12fe0a18263152112ae0d0806f00aa085487d87b50f62213444e87870f7a03c412680b104c6118e8a18f24882b06840378413867e09443de889d0f6201540848411842a43ea163c17f00aa0c3c90f424b9efe3d44029817f1faa0cfc163814307fe092c3de42c79ea202d4029817f067e01bc097878f049722743c18109243d02de05b824b1f11018e0558062816f02dc7eb8fd51d2a3dfc7a88109058d0ffe0378251049e067c13187411f850b1e0bf82c686ff148c290924106fd02de08483ff1d0e3e147a080ab042e02da1ffc06d02fe0ffc19f81a1081f09443dd88ad08c50ffe7fa817f1ea63a6413bc21704ed0e361288311a4161e42163c22b015649748ae884d0ffd09de055910e82af01540bf925d02ae43ea09fc215027d092e7ed900b1d3e3d74055821703d305f40adc307221d055e3d8889d0ff504fe10d8e9a825b2cc4084c303060a3d4205bc183221d026e400881c80bf22ac3c5404180ba1c44354869d0e1a1c040208125140a017c1908aed013634f470f8d9724922c7c05b82b11c1e092450a829f046a26841168e60816f1aa434e8041140a0c8402f87010136365c9248e1f163e014c0928aed1bee473c0848dcd227635a405380b71c1e0ad48768e628213026c02f8e1f239e37dc354869d008228141908d97249238c459f8701163e23940c18053024a2bb405680b71c1e36e413191530c920ad473140b7a1f6092487b409b80820494354869d140a0c8457680b70212010404d913b016e357c88d81571afe00bc092915100a6017c70c814300e21aa434e8a0506421a94385870d1bd60c1c10a813f1c060ad427b86790b8638e4331812d170904fe05390fb04d247ea05bc041140a017c04d913b2236055c09286a90d3a0c845769263081e103405b813f07fe09dc18281e8827f1c4438682b1054601c43808d911ae6352c6c7802f014e09a41c68a4914520ddc04a40b780820494354869d140a0c84576805f01360ffc89d870f0e1a104c32381e88137010409286a90d3a28141908aed00be056c107809b1b923864163812522a205dc029807115da1c041838b31163e103c8a98263049236e4701409b82b6083c020805f049601c409286a90d3a28141908aed24c6103c04d82b1046a02dc86a8183024a1aa434e8a0506422bb405780bd082204fc6e083111aed04fe0c18053060a04fa208c1831bae35f4188c305228102de0388a05071a105204dc0410d521a74502832100be056c12580b7013504fe38080ad21de028458f8771049222746bd878303dd02de502812515da02dc09f87110e1e1a54352870d0e02446c0a0801d017a05cc04381ed078a164a0adc04100be056c12586a90d3a2814190812522a2386420883111bd5104618382151341056e020805f0496056c09286a90d3a28141908aed016e0c4686a8a050d4a1a7400e80bd041a047415c831082b70104502815b04ef1c3c3868646849701741258d3081372814354869d064e01c4107812504ee498c2078411140a026c20a8701028202bc05e84ab1b8637046bb830f033a00d40fa801523ea1ed2255c701028202f488d81430306281404d9121013637a46be8dd7247a067488981ee882b28146c48d911b1605e405690ef04c609946dc8d8e87ff) (ReplayFast.packedGroup 6 0x46cc3f287d303f213ee27d83328b5b068443d8f891eee05e405682150b5a1dfa43dc21510f52206059838c90f706843bf87af227a0944126833f04c63ebc548817502862192192c04102d6042c18ec31d0d460c9243ac09910e7100c1fe8ffb20063ff41c385a703f221c672383e290df1b9c19944c1808205ac17d8f7f1fb63f547eb833f09823bb4134824f0f7e48fc3c144c19efe3f6c0bf8fd5067e01040b582fb06f21fe489e8251001e1304918486b8f7e48fc1bc4869a356016a031c05100c50dfe0c3837e90cb02b4894485f80d6456a04ac06b0129217602a8a0a871f01541c748578dee466a42ac0572295213e037921c883301c420c484d80ae46d2425c6f72331211635d908690771c0485141ef82ee07ba250c06b094120de37e898e90631bdc86f48278dee42fa02dc05100b5018602880608bf71be42fd45fd8df217f22fcc6f90bf117de37c85f68a031bec28044fd8df613f22c5c6b50b1504be036812e83eb01540fa407d80d601f2126c06f049904c60368130826b01b409a43e580ae0f921f1c05707c501e6035807887c3015c1f043e980ae0fa2099c06d026507ee02a81fa83ef01540fb41f980aa07e207cc05301f103ce02980f281eb014c07a40f780a603da078c05301e101ee035807a80ff01ac03f42f98d720be2241c6b70905120635b848088ff1adc23f425180de0942397c6f70e5d0d0e37e83428a071bec28144ff8df613fa1a3c6fd068d0d1637e834488fb1adc23e47318dee1cc239ac6f70e69093e037824e8b1b1ad42c645878d6a161a2c4c6b50b11198635d8660904b229444b41ab914a06aa411c8a510d120864528836903b229442e47a591661e9240bc8b310411d1e44e8746901f227443747e5913a1f923d5c89d0f551df644e877c900722ac93e473f91561cfa3fac8030fe91f7e40187de8f93200c3e4479990061e62406c85710a9202e42b88449013215c418480790ae20923cbc8570f2d0e4e4488392900b224443d4801912221aa3ffc89110451ff6448885e8ea322fc3a847fb917e21d23fbc8bf10c91fa640088868fcf200443947e19002213a3e3c84d10e11f0642687e88f77220c42547b9910620ea3dac8830fcd1e8644187a08e8722b43a147b1915a20223d4c8ad0f511c2645d87088f5b22e438447a591621c223c8c8af0e111e3645b87088f1722d4384469191361a423c2c8990d211d464498690889f209c2274393900a0e4a0d5c7a5035500563a880148e9b1d3400a474b8e9600523a3c74700291d0e3a180148e7f1cfc00a4649815201443244783867e05fc1bc477f80aa43ea3bdc0b500a644fa394c1750e511dd637d921a8e671bdc39947738dae432a3b8c6d921991bce35d86f28edf1aec84145958d7a1652303c6ff0c0d0d4e380835289171afc245460b8dfe182a2c9c6bd0b25166e35e859a8b2f1af42cb45998d7a1662248c6bf0921123635f848c89131afc244448f8d7e123a304c6ff0c11183637f860c8c0b1bfc30246ed8d761bb2378c6bb0de10d66380835886ab1c041aa43518e020d423b3c6d721851d9602e8d3e8ebf017469e474f80ba350a395c22d1fd902863c288830ee616a405046518cc60aec7f745a985763fbc225841482d702dc0b58fdb20163e247fb806d034216a47d780ad0ca23c0c13486f5842a092a328d00b0b523ebc0568f8902ea3fdc0d0806d00aa194474f82170dd63cd4021824b04c6018c044875f028622743cf818e8dd705d43a74651a01616a47d780ad1f1205d47fb81a100da00ec0838f35042a05140c787a111061efc126826304ca2a440468fcb0a1e05b4390806903ce07944e6856d0c1516a67fb81a11f1201b480581051e6a16a478180a704d200bc0a592048b533e240828f3501663fdc0d0806d201601547178e2d02163a7c0558217005219443ad875d115622b439f87ad0f721dec00a8e5321f609342b086d305fe098c132826704d63f2c022837b8112050c19ec0db08c241a2125d0f5049905ae05b816b06f61d9419e824b1efe3a1c76e8f811eee085c035826903420934207859e849705fc12580550b523a6477a8fa70156085c01381470c93489c02d45a980da0cfc0d082510c92085c2d446499d16192473e424b80da3f5474a8fa51dda0cfc0558147004e09a4125433d820a1bd47988f811c123f5474c8e0d1dea02cc014806d02fe01540558217029619443ad875d0606456c45588ad0dd607e4918827904f61e2c3fb877b03ea0cf4098837d01b6069436591d28deb0414037872b1e4a3dfc7438edd00520684055821704d21bd4126472b80de04140bf833f0e561d9a3b6ce81029639f23b3c06f1dda3cbc13480b30296093c188812e86f705ac1bd87659f0a3f5c3a4c7491fe91cae0d0872a8e5301b40598145025d0dee0b580b706f63e047ea8e9902fe02ac10b87291f4e1d3c798804301760c0c4d08b3904721d94044808d028618a4894860b03361d4a3b2c29b03ae182c3a9c57500451d3e0558145244e1942394cfd5042e02ac02a817f00da382c0828f31060619443ad875f0ec222ac44e88830eda1eb43e787e7014207d40fc82c505960ccc0ce859d0c86098c32e86e31f8e4014022865b011202340b18161032e18a439e87248ddf22443e3437b82d61bbc1bd80550e923a1c05582170e5249dc3da47498342))))) (q (q (q (ReplayFast.packedGroup 6 0x1f43ea872a8ce3124423d8be517c619c4304472b816e01f48a6810b0e551d3621e808c8e571f047b685a307bf0aec7b742a180fa068439583df1dca3a2c134824d246e1dac44d8ee50c8e0a8479443df8342015403788b51cfa09a48a6824d0b3a1ef491b91570ed622ec0828e8302fa02d407991eb09260f7c75283f3070a0e543a680331d4522ee73e876d05423a0245ac111116922e63d987b5066122d608588b704d222d245bc7c11da522d60d0824d246e1dac3e08f231da600bc0a580789167463c2d188b185763c5a150c02f00f10a76150872105391cae03e872b11623a2c44dc107113522c608888af820a1f04741472b80fa068405b872b1d1600ec45788b104c60994548808d1f42143c0b6872100d207940f381b3078a164a458d18b049922be7de8663114922b64e681e50366182a455c643114b0aec7df489d8c321e9244dc7c11e8d1cae03e81a1016e1cac74080b30f8213ec7418e91008a19441318089011a050c0868ea908723a8c01b847b01b61de43a4d135235e07d412882fb0e912266022829902c2022244bc60917c5224e31487248e5701f401d872b0fab098c548808d02861f54059810b022e1f047b581a100aa01bc21c8f63006e11ec06d87790e7e0e1c1fe8f64910f422c2c547e5803a07b23eac10b1e461f0618387698efe44443bd472b80fa19460d085a980de092a03ec72b00f90cd641e84fc859301e4002824c822720f428a84fc80fb01f47d280ad02263a5416480ad02ea02847e18045066a098c24cc4990a43050c0444499815a063c3cf8415a35649e219ac06f058a092c3e7800510d10c2e0cf802b0981044e03e8fa5015a02dc08982c99dda051c134806f10be001412541a98c560a8a0d3c031033e01e4900824c82273e940ba8df51be20b240678115020e3fa47a881a704c62a440a18112834f02d405680a102ea01bc162824b0f9e1f343e881a70352455c3f2913d0f4203c4079824f032a0c2c24c833b09921d4419a87d505f10b267d280ad02ea3cbc0a2818f0f461f4c16586511fd9044e02985a92255028603782650f8101f60508eed04d2029c03e841502223cbc0a580b3005e01e43b4877d22ae042c7a8877b0652036203eceed014e09a403e8f2f029600bc42f407d9dda029c1348df51be2044474a8027020a044c02d8f511fd21d6c3ae876302fa02d42909139235e434c3e98301061603cc127824d00fa0b2424c833b0352186c83447c1833e092a050c72b014110561158e948143105417d80b7110e3cbc27d8fc3014202ac74a840702163fa47f68f510ef61e1c3e0886e814302cc17d806f01423a54014805b0eb61d7489c91090ef63d4418c831301fe03ec0868fe9008a37dc6f988930286036c23b847b1fc20e64011847521110e661cd83990d61224e0228df71be60224045819905321c2a050c2fb02163d44029817d01421dea443d1430222098c74a810501563d440be915d0ef648dc848824d0ec2001402d452180b644343bd4415882a3a5411584151d2a02ac05b88850a423cbc0af888724f114867e18045015602cc014805b0eba1d8c88487d3110e050c06d85211ea204347f4847b1fc2224616282631315221e3ad91af0e920ffa290c0290156016c3ae91090166036417980db0ec61f4c3ad805f227201446fa8df100de05f407988030262117429082cb058a13f430e906a910b02ac0158265033e130612688690f79105639580b702223cbc05984c10286042c7a8817d080e3fa444280f3093e1052442c781103221ee0978749866e0e0a2d6c7370aa913ee132803503a113066fb8df302223cbc01d8a910116098c31b84391fc200dc0e88fc30532154c0cc41d1833e0bd412681d102d71eac3de40b7808205ac17d84c1016e16b21bec14b110102de05b84c1008205ac17d837d0e923fdc77a8fa71f02051c053817f09f6051c10a80a702fe449c0fc464b8f5a20342a044fb842a063c3cf87a30fca1f4c27d437d89820854020816b09821d247c080b71dea0c74053810b1d32009c43d8ff71dea0c7474c82fb03ea07e400788850c96029c0bf806d00aa0df48998726910b052c325c1051e61113e40387ac86fb009c053885f04f209ec0bf8e091c1a016c3ad876300be42543e9813106fa0b2c365864b0a4a44041be85250f4a113a3a4c4c1016e01040b582fb03421d2476e8269110a09323a4c1a10e9222163de91b3042a07d23fcd1b30efd1d26128824d067e09a478140b7898202dc3fc900b0e923e123fcc0b7098201040b582fb0ff23e047fb8e9902fe085c05588851f4e1bac7988043110e0014324805b02861d8c4488088910f07d4432913502861f2c443808891231f4c443c2630b3d221605582171fee05fc036805505f60c7407d81051e621c9c3ad8763226a425440187d303ea07e41be82cb058a066c0ce859d0c9619741318fc7200a011432d8023011a18a42ba860a9107098c0f2487b94561d8c02d47f9898202dc020816b05f61fe474f82170efe28ac3b180628ff3068417d887b042e3a1c19f878304a244f43fc487b83420bec3bf87af145644f43b18251067e018c743486b8dc20c7a05bc4c1008205ac17d80b70b5b402c7c28ff5067e05fc0d0832590d6094205bc325098201040b582fb016e16b47d38215015a3e040ba81071e6205140c7879f0f46) (q (ReplayFast.packedGroup 6 0x3fec3e7802d10d103767d38f8106e203747c08fa7015a08540ad875f1ea605d40a3818f0f3e1df43ce90d310321e8c3e982c504f609e40a38107021e3cc47ff80b3005e1d1403d80db0fe211ec0bd40dd842a056c3af8f5302ea02b406e81071e6205140c7879f2366092a06ec21502b61d7c7a98175015a01b47048e0d06e20bfc0838f31016605140c7879f0f3a1e8c8d988190fa61ca416282cb06be0d0c30e87f105761bbc8028281006a03720adc175015a1e1c89c87d30f360b140c782630286051c5488ef4814301f40318215014202ac74c815b10e905ee3ff842a8143018c03e8f8101423a6405b817b03021a520eac31906261ac206ec2ff06121ea48848055033a0bd40ea81f70e8603742ad83af0b5e11841c98784867b15a4305426b80da01540128043008a011c02d8f311f8e3fec3ae80b3033a0bd488487a90e8603741d781d482f708540f48f5300da01540828f310e4e1d6c40182bb200a113422590011ffa154484b40a1816e01f403182151f02056c0bd817d014105ee036805502f6092e0fc82bb200a168c801417b945647ac15d900502cb0ff42258ffc82b70c1c050c10b1ea5018e03e81a100c609a4053806f0de9018e03e8063042a3b740d0806f016e056c0c480ad0142092c7bd8263008a12640bb817b1e823e542608e8704d636bc6d98089011a059419e426b842a0684056806f049609ac13383711e4a1c9c3ad9135235e1dfc12882ff07bd1306083806f0496098c54880a11ef60114046850f02da1c8438c82a11f2e043c7c985550a911266056821501423dec02281a100de092c13184c11d0e13ec24c8f2489f700a42908648898308540d080ad00de092c1318055152213dc0a191b32256063c8c787a30fa60b2c32182bb1f31056e03e8063042a3b740d08f7702b6450c1318105049a3d043de83070ff1056e0318edd1eee01f410a80b702b63a1c0d083711e4a1c9c3ad9135235e1dfc126825105fe099c13583df868a1fd46d88dad0e11056e0ad81111e4a12ac10a84fb1ef6226401d8daf1b6606840588307030a1dfc7ca87af0f6644f4848824d01ea098c249808d0e1614e20adc21507be044474381050156056c7a043df9e4a08541ef8e870e4e1d6c89a918f05763e642d18f9687bf0f7c255c10b1e810f7e18384aa80c701f405b806307be0854056806f02ea01543758e7d24f21d6c3b191350982200a375c215116e05d40c486eb020e191a375c215015a0154895818f0f3e1e8c8d984c18fa6463c165864311610f7e031807d016e0f7c260821702ea02b40d0806f0dd6092c13184998086085c24c46eb842e22140ba80ad034201bc375824b1e5a098c0228089011a050c324802d08723ce2260c0ad042a02847488045034201bc125826302ea1484260476b91721dfa260c215015a0154895818f0f3e1e8c8d987d3231e0b2c32182bb1d5912be820844d207d0f7e031807d016e1304257876b042a05d405681a100aa041c89584f7031e46cc3d1918f0fa60b2c32183de8ed701f410a87c100f90cf621e833c8983018c03e81431522098c10a84c08ebf0c1c3bd44af80fa085425741a784de069a3a2c0b30e520364395c2db068501f67bf807d1fa910ee848874a85370a6c14c872482cf059c21d808a8ca3128c07c45a98b46133615d9016895f018c03e80b70342062401d84af04c6022404681430a1e05b41b584cc8a931b9c61444cd834205d487c8864898302b432844af815a16a219ec5490a6d0a8630585690aee07b2031c07d042a018a093c39507e5018e03e81a1054202ac0318127067a3b92093c063054202ac03e81a1024e041445b833d84d2009c260412780c60a84055805900fa068402a806f0e8a099c13582691aca359c76388b7016600a4393810d0eb61d748d59135235e1cfc88481f5231e09442b0830905fe049c2ce83851e223b1c1ed8f0b07ea0fcc78484b5095e090478a86f108f6123437389de824f45fc093833c825712c41f9406380c60a8403e80b7099a1f047a380bb01561cac4428fa1008a1f047a3874504c6023405581a100aa01bc08184391f6200b402d875b0ec646ac89a91af0fa6463c128875f22fe06040958fbb0e7e12c41c38fb48ebf22ac165472b85f60dec3bf4311825e0c4412844cd80c60a8403e81a1016e3ca439387490eb5018e150806300f90dee515876324f1018e1bd804500b20684031875b235e0934131808d087a0904456437b910a068402a806f0f823d2c08681051f9e1cac796826304ce09ac059872700521d6c3ae87610e7e44d488487b903ea463c17d86d305fe15841bd8017008e040c7e6849308f6037419584cc86f7377c6ee837a8e8b06843a2824c8e5702ac0d0830b049a3cb43de91ab0e4d19c61c385a710e2463a326c7f90f790a8603e80b705420264053864d1cfa3c5445984030f6e3c241fe88151e16169c1c383e28c9b0a8404c807d016e19c4745872b229a463c16187b70fd21934452472b9f7a169c1fe8fb48ce301f4395875f1a721dac022889910f6098c1619143011202347408163087a10e43928ea30f823a0c08686711d5121ee05b807d0e561dac44c80451a721d7c04b81a1049a1ef43df91b3223e07d417d87c11d06041474080b30faa050c43d47d581161c2c0cc476b8ed622bc740476b89f63a42395c1110076) (ReplayFast.packedGroup 6 0x3b740968f7702f236c46d681a100de015418781151e4a00bc0a681ef01621e043c390910e96434c884913d145616ac164807b01b607ec1388273075611842b083db07261e3208ac30f025a3ddc0bc81151f2602e43bf87b321221e843da80f7032a132419941a7825a3ddc0bc81a1060613dc099d1b3022504b6255830f030604b40888f24825b02c407887871456044e3bf80b9843a3e5a03ac003034201bc02a806300ea04b418c8293034e34dc69d8e9f1d160cfc1c6863f0a5a094405c827104e606443df913d223e48b43c881130265069e0d3831900e60c347e58237007e1264083810f02d2409c20b81a11e6a02cc188833b068200bc0d38fcb1c5e38b40378055125e0364493827305421de402f91350e7e04c43bf918f0ac211a418490688543036c23d82a103ce164480d430d83420df418684c0852701cc0d081470c8e3a2c7d7833f04a21ef48ab82c7020e3d1a096c1a104f204b474f837d061a0dfa096c4bf03420df4186812c84f301cc0d0814b02f63a7c3b6833f04a21ef48ab82c7020a3a0a0bdc17b02223cd20bdc1a1067e09443de9157058e04b608581111e4501d600181a100de0154031812d00ea0c640bd8e9f1d160cfc186852d04a23a0c0c887bf227a14f488f922d0266145475590971d4a0abc2258eac82f709e4781817b1dc909e6001806309f6041c2668279055e40b213cc319099a3cd405984fb1f5e00ec0d0806f00aa14841268263011a0a4c107823704f114863df913d0f4248b40c8844d089614f48149097203913ee266849989323d72266c1a1071a0c3405984c18982041c0bd8f28898305ec7a34075825a000c0d080751d3e0e3418680b306ff3a0c0828e8080eb04b400180751e060c341bf4075825a000c03a815f07ff0ffc25fc49902163d7213ccfcb205601f42d182790ef112663e08417843a40aa1ffc1a1071a0c34059810b1e450dfe0858ed2864b1d7c7ae412d8286000c03182af00ea0c9474f8e7d067e47f40968e91052a0a5c16683550c1208444dc432586320abc0d0806f00aa0c947818f17067e094489e922d08960ff4785432586320abc0a1806f1522098c14a829707fa09341aa8609227a48b45cb833f205a112c80e431982fe05d47d7412d82862a440448e8b00860514740407580c60abc0d0806f00aa06642a8812d1d3e3ab4755833f02fe113403a412d80c60abc0cc855100de0154085831d06163c0c78b8f131da60cfc084812d089a0dfc293430b8076105a127c33f02fe0c0c192400380c60ab400141d38cee19d4392419b8ab6162a05bc0a3004e4952001c0b71d2a000c77680a3004e3f547bf8fdb03360c643ad925483373dfc05b8e9500063bb4051802700c649540a38fa502863f6c0bf80a300a201b43ad8803055e3fbc2268feb014315440cc400380c60ab47bf8fd500063e947ed824f016e3a54054817a8007093c001820f00c63f547bf830b02be3cbc0e980b3071a066c0cf80a11f85093e0018063016e3a540a1824e861702dc74a800300c6093e8fe82271f85000e03180b71d2a3dfc7ea824f1f4a02a4185800303a50f7e285872480070c643ad805b000600141c64319867e017c8d783ff001e0942185c0a9028605148fe8f2f1f86010c04482630615093e03180b71faa3dfc1ef81d31d2a0c640af8f2f016600a41ff824f0f1d028602280a087ff0cfc0bf812e87bf018c05b8fd51efe050c0e983199d2a47f47e1802b067e0ffc3de824fa356018205bcfd51efe018c05b83191dda093c7d28147014a074c0bdc33f02f5093e776820f1faa044479781d3029602cc19f817f06fa04bc0cd819f0f263f0c91b803f1106093a18cc063016e083c01d8fed04523f0c189c291011a0a4e22982d481b30a4c30581b30ad207aa05bc0631efe3f5406c8fa5016e074e1568fda82d7067c126816b03a50bfe268846b219d02de19f80b71dda051c052817a816f0cfc17f80b71e5e041c7a88109016a48c205bc03b016602dc1c68fc3033608dc05042ff867e050c0a283ff1e5e09ee3df8107247e04243c1417b82ea14c209fc38707c1036603182ad1faa3dfc0318fdb067e0364776813f1f8608dc088810b1e5e0c74084814b133e24a41b58354827f0cfc0cf803104de09443de87ab03a63fb42c184031fc103667bf8fdb02fe3f5419f8063021604447a881091e5e02d407880b70f023f0c40c91fd028604ba05bc19f016600d41c684bf03a1028614881e480c7018c7c28ff51fae02dc0508e9b027e03647d580a902ea01b402a92790eb605ec401426b8176040a0bdc17b04d6404206cc0d91fe909e689a918e81b303640518efd04d6404415d90170b5e463c13c8a2b02be1d8c799802900c109e68a6918f04c628ac0448763004a0182135c3f5202a403c2d4802d0497463c06ed0f300c1036693c875b226a463c2d490148143018c7eb80dd00c602847eb8ff5016e092c04c80d884973f5c7c28fab02ea01b40d0901507fa40442d3885d02f7112c266415ba1a61e72050c0631fae028406ec21d20290366201900f07fa405433890108143018c7fa8fd71f0a1f040858f5680fb00d417a80d880c701f403182151f0202dc0508fa702ea037474c815b1dea009c0a3864882b70854056817504d602b40ad8143031e19243d1802d0fa622447fd415b8112022c1318439058a))) (q (ReplayFast.packedGroup 6 0xd42321c80b118e210c402863d0bee18fe33f872e8bf7415485b44f389e61bca2ddc55b0b1116a622e84c508fd15862d987f710b114b622e852c8a93150c298c80d118d14b6262873308fe20b4461452789e614242ab45218a0a1c9227dc505091113de36d87370dd904e605e8138899b18f439844c189121aac2c944bf8b0e12ae40e887889331cdc392447b8f1a1d543364469a15a1a7c2ca446390121eb2230c6d92159105e3ff842e8827145c2a144119056216c2c3868b08f90ffe370832087b70f241d0c46b09190e4e1e48490871b1cec392437f80d2048a1bec78d100a17f21b9c46b09150d063fd87c2867b138c244433b879e166219cc6e101fe0c82199c25b06ad0c962b4860486330dc41a943138f2e1eb2188c6e101fe137c25d430d90a21502184c6e101fe135425d42c987924292163c5170a010a864208297905a11fa148c61b085909ee2b6856b004509e63fd8790849f132c23f80cf02e606242a3424d80e201bc30885fa84970da4392421381ce122a0f4c0d502a507463e48280834f096c303418f8f220b6c3f5834682f747c4374416584b60d420b1c2db068d0586038806f02bf15742fe415b88be140a098c0551026451c515917f001607da096c01703c90456096817d022904b60968f3f030a3e32096c18302fe061c7a24115830205fc7b0411387c60f9c02d4109805a02ac117805a81bb15bc30240db8a1205ca06cc03b011502e631b8440815301e40ad8190812705e4324407d83060c3c078407b8dce178a031c6270679017e2bb875280bb16dc2dd86b080531434392402587420e7c358400380c6000c012805d1c16383c02f8e990152028c7d38ef501b6383c7058f31005201ec7e391fd055a01147fb807d01720abc10790052006168c18180dd03f101ee1568213033a3cc40148ff7060603740fa405f80ba009400180630132017c1568ff680bf0364181887280bb0094001806300be017405480a300f636bc7bb8edd01263c9406dc0432286057c14a87d48127086c1568f8900520c0c06e877e80f7009402f80a30006018c049807b055a3c0a03dc21b00f5024e02f800300c6086c1568093004a017c05480030342036c0968fae81b706848a18263049a1ef48ab91b30efe041408483248127018c156805f0006086c02f800300c6036c03d8029012640aa06dc1a1025a3cd205cc16302c21c942a9867705aa021c22c4093855e40b42d1824a80bf0094001806300be3a1c04982ad1f11024e04980b91dba02940888f768173024c1818099022600f40d087af0f6e44f440a824d04c602341fe84391f223e3c1c38f970b4e0f8a049c0971e4a024c76e80a51eee0c0c05c877f0f6642440858f41016203c2049cf2502623dec18182f504221daa02fc063055a017a03ec2970e9901d6412884109f9017e02f80030342009403a809900fa105c201902b07fa406c338901c80fb068419f827b04a101d61278e9e80bf000c0d080250126018c02f807501b604542088f35016604c47e5821100f904c601d82a080fb00ec0d08055006a074403e82630ef2023439f843920360ff41c3901c822b0454059838d1e0602947d741159e52029476340db80060684031805f07fe01d203dc1a1025901d674f88811d01017e0a1805f00ea191c8fe807b028a045203dc2111e5901d602f814304f201d403d810b1cf901ee8fe810b04223a4203ac1a100f601d40d091fd1522098c12687bd22ae0c9416380da80eb3c0c03a8ed280f7068474f8e8300eb0cfc16391ef04a1017e0a1813100ea09e402f91fd021622da03ac1a1025a01ea02fc131028609e402f810b00e904c60d08e9f025b0cfc181864d04a101d60968075116e00d4548826303a101ee79a81451f5d01d674f8e83061e1da202fc17b1d01009603182ad00ea00947c0800300c6400c7fb821b060605940f48f5302fe382415f81a71e62063c77a802700b61d6c3ae805f226a434c0fa800f052201e4097813100f60ce48314291828e04147d3418f84360c0c0b28fc7052247f48a181431f4e19240c780050f3e46cc0fa41a784360c0c014805b0eb644d40fc85a3055e40120b2c19d24c243cc0fa407580c60ab4012800300ea036610e900280eb00940318e990006069c0128ef51fee000c03183031f020abc80281651f8e08dc03a8fa7028e104c4958f53020e05a203ac03f046e042c18e89ab01b201d430441a79fee3e0474c803b034e3f1c150c2370625069e15790051d320c0c0b2c17f00da01540ce81f5145605948f540758c4a0b52012c00300ea009410d81a70eb606843a441a7843649e2012c075034e018c00180251f12086c76e802700b61d6c149d1350b4900967c48025043605e47bb82930eb6498402d8f7b005247f40af8f248527068489a91af0efe0dcc12840259f120a4c7bb821b03420c0c3bf87af0f6628ac89e87a10ec609340c7805b04c6050c012808885273e240d0821b06061dfc3d78a2b227a1d8c126805b04c600a42314273a44201ea0d3c0750006086c031800300ea069c93c875b226a463c157902d0b4640aa138c6290c15069e0d0833f0e82094203ac063055a01d2099c5690b2504b63e08f4a822b08447d040db84223d2a03ac00300ea3e24743812d1eee05e40d38edd01b63d0408a8303031e04cc3cf4115829a041c79240db834e) (q (ReplayFast.packedGroup 6 0xd944a948a58d6e0d9406a88a49a770cac59c4d219a0a18646784d11899613145774b058dee1be458b49e788ba24624dbc9b7160a184458349b78c32184c589497b898a40ba054c0a50151217e053885e91071b1c44145618b9a15824aac6cb1a21224630c8890924b184c69d47f98d8e1fe2491c361218924363158d20921718f44db4135830204d2484c6bf13cd190e30886428a4f065c29348db815a0b2a20cc447083121163798844867b141419e48d98c5625ea3a6c6130e99235e30889548ebb17343ae41ef80a607ba1a0c06d0dfe01c46d9909f1b5601bc6d182b11b420ad46df86a50d3a0d0243ec35d10f90c96313832489b31ce426c41678086059a46ac5af022521fe357909890fb01b40378162868316bc2e588fa82c3237c0b086b90c1e01c403583410c561f140e8836311a51f1637b86fb12350d061a088fe8f87073c14043418c1e05841a087c30c6a234a3e1c1610c1e01c4035806f0f8617f443e880708591f0e2ae88f886831be435c836300e201ac0e8c78d0ffe10b20b0c1610c6623b20b0c8f90c1e01ac03787c30f8a0d043178629124623640b081cf06c6074443f43418f8a183c035806f1216235431281cf06c62424140834102c11f16318863712151f0e3e188d70c6e23b23e1c6b90c1e01ac03781cf06c60a043e48d630c1e01bc03581cf06c60a043e187fb02c21f1440e87150b1217342ec88fb216a2494314890c91af1ae438a860f11aa18a446b86f902c2157443c8805103a359c46d85d91ac935b616f831e9acf13d42aa4891839a22426b2c78d05e216226b1c6850e11357e366872e9abb13442444d5590ee222c3344d5389be12e26a7c01d002e07aa6a6c1ad0419352e2b486270b291d063a086069a8b1abc1914855870e0f92135c26b0245044e08988549a87067410881f49a8306840fd4d3f809203b2441c45d0ff2131c4414d3d83da0b340f54d3b87621d3269ccd391a76186c30c8c509a7734e4677861f18bd34e630886150c26314a3fcc4c708ba12a23d5c7f91f1505360a687ab1ef134de282848a9a6b1b4436386cd1a0501e601380789a63027c0fa911101ed34be2b980229a5b1b0c86c872e9a57132c3df438f86060e3a03cc0a300f2016a694c0cb0281349e31485750836181267cc50906da1cec67c431b8b8a170418d86dd020534966928bdd098e3042692c4c509922f9a691cb2f166613145964d2184b60a7a2b0c55b0eba19042b047a98442441c3d482c49a3f187c2c34d1d85b241a268dc5af03ed346628781729a2f117c23e470b8e16151a0a6c14d028a3b7a68ac5930d56123a689c52b0fc21e22688c6410b61343e1b5813a8f9b068442e47a98f521f3267cc6310e4906960bb8194834706940d187509993157430985889783159c2ca4bbb8d561a7c25e45c98ab6161a2e2c5c90d3e17125dbc6c30e5d1dae0be876a976b073c310858c8227004c00281129763033c0c48118975b18b42c948e98c4223a25d5c45d08f92ea60fd911101f12e8e5d18ff11fce16847f94ba3974640ec2d1903c9747169c2d7904896cf18d42cd4b298ace171a592c6010c061702591c17906f1215642a81f696431aac35781be962b0b7c57fc36906a52bde0ce81f695db10dc548c39708392a360bc912494eb0dac838413589f204d2539c053030a47aa1d2c3a50d6128be2ff83a5083d282e3c688050bed2816402884293f7228442d858693d71b1437449e788d61b8435849e587e610224dec4e9219d26e62ae8586936f184428b89b70d161a042fb90fd0e5d26de28b86110c86255a4dac6c30dd111e634584790b15256e1b3895a933f1c8438f816f02da263e021808c9317159c2c94989900e21824bdc56904aa181a4adc62300ee10c63c687ff0861256630c863d0aba12fc2fb49578a2e13f2227c44f2099255631d855f0bed24be1b68637010e0a8a494c3bb079a008a048c0470121249e40e888c924301a4121491f906a129a48cc6d30abe41a2489c6b705ba0dd43c148e983961632470c55b0d6a41a2468c70b0a8513be27790ac89b3136423048cf8d22232e404847c917f18b439248bb881a413a45cc6390c1922de275848a916b18e439848b380d2137c1f78408916301a409047db8ffa1f6a457c0cf02e122b636e8192915714142678372914b1c243cc8152913715742c44899881a17da448c5db0b11223e20684fc910b117c23f4883a15611fa440c40d0bf921ee013805a90eb1e343aa866690e7223c3c648698f1a1ff42c3427984f217e240cd1970e611e0e37e835f0f051fe679b814b1e091fc628b84fe8943009c92a922109411fa631c86088eaf1d5c23f47d5904a230a14bc2970f151f06231847c8f7f1acc37488a10f73216c3d286850b111eae0a58ee68f271bdc30b86450f4a23043af47838c2e09243c887eb068506ee0dd81bd0d611df641f88510a851dee03791ea8ef302341b6808a8a9b153429c476d888e0e2c2d783e88ed702d434a4769851202323afc6cb0e611d7630c85ba8ea722f444f474d8aba162a3a4c755114d1d168f984fe8e831834314841c8e533d9c7b485a31e9d1c9e22f906e80f3488403c470b901a1eb237ac6290c0d1bae06481408d2b014c8a74677809a008a33ac6df0d61103e162840f243119c622585a107c5193606181028c9317e4323c371048a) (ReplayFast.packedGroup 6 0x1bc218cc3190e6537b637d8dec9fe701dc21641d180ee07427f7cc270c3a290a7f6c363232d3f9e682861d15293546683861d152d322e63d8fe71915317e03b8d509527156c3ae88590ffa414c3fb88a71b96255424d8de894af295c62f862315253fae1cb842294af186c30e8a569fcf145c6e54cef90422102542ccef0c3a18645424cef99de18845494fe38d8a05ea7f0c36314853f6e318824a9faf18b42cd4fd588ca13f27e6c36314813f2e1b18a3c9f8f0d8c7cbc1cf1f2d327e28b8c9e9f871cdc27485549f7f1f647dec68d05f13eee0928371216e47cc1634fb586d635966b283509f631a3c16c8957170d3ebe1b18a469f57148c28b8caa897f157474c85cf097d3e9e83286e89f1f1a3c7c7417b8d6605ea7d2c1251f430dc41aa4f998d5a0d427cbc78b1f1f1f6440e82f91f1e162a7cac56d03b216527c9c62d13153e4636e86b09e5b184c7964f8f8752033c2474f8d85be0e041a84f8999ce3a6466d4f85a1763dfe09283189ef7191474c90fd0ebd3dde35d870105be1b6c3584f6f84a624ba7b6d0a7136937fe6ff84b69ed30b4c1534da78992369a7b3ce9921fa3cfa7b2c6210f493d8e4dc88cb919621827aec1cf039a260a7abce8b127d3ab61b28eac9b4f144c827884110422094180c301094d31765a78da718b93d4e3108a429ea3187c1d887c09e97033c17c4a758e0229d27a3c363147538267048c309e8b2b045618db90a2e3d144058b0f118e3cfa7a2cdb90a2e202c4638d6d176d3d063d6906910120bbc23f4f3f8c8a1b2c3974ded88be1f026e9c3b10821179e22f86c30df21adc6dc85171ba637b440582ef118e179c3484e81840a3a0279cc45f0aba1b0c37c86b71b72145c42088431016209440288c705ae057c32390ba9e5f0d8c7974f3785de41a26f6c6b71b7237b48354f358f162074177847920d13c461b18f109e6720f46dc4f31824a0d52797c1cf1c553cb630b8a3e9e531a4c34b85c09e4b0b5c84c4f2388a6108278ac81d0b753c4637c826e9e1709140af4f098d1e0be2721ce4310c13bf628d872e9ddb0cac50a4ee585b21b4c3a8480f901e45fa76ec6ad10753b4e36f83228f831adc3e04ead86c624d2755c6e101fe12ea752c12506e20d62751c0ff20b5393e36e83ef096d35b67278ace9acb0ac46b64989885e26242c54b5786562d5a137c3b10c2a1adc3d6878b1aca201c40e842f04de24921d2c3a307493a7e3c688051d313a6e35b81cf1c560be434786e708fd39f63098e7c9d33157c32285f69d2b185c30a8a089d231cdc85a4e8b86ce281a743c363146d3a0e40e89249d031b7c6b64c5198a2188430f8a5698a32a143118c509cfb185c30a8a529cf3417c1404e7580ee1eb4403842e9ce301140454e6797ce38167028abc9cc71f6c17c4e499c920be2730c96f1cbf366c49f4e5b8b9e27aa72cc6151caf184c5e64e55865e271a6c2cd851591394e2eb8ac69ca30b4c0ef829e9c9f19145634e498d1e1202723c6150c263152721c809090538f63638bf89c730cac59f4e37953e0cb44c940d9848603641534e33865e26fa718c9290b251f763ee87df10121c24343848086fb18541be446388c6120a717c6dd0b81107e1ce841e9c5b04ec1ab4e2b8df215743098e29a1161622713c0850545282e37c855d0c26282a712c72d120d388e28584331c461222125c7010495388e23684249c3f4144244848b072e038c0114e1d8ab2164a4d6c32b065e26b270cc52309f9385e366852310ad3856298854090a7150c42986e89b07360c5644c9f8a36327a709c6b30d6a2c22708c83f0619383e1ae8b8e9c1b0d745cd4e0b865e2712704c32f13a5381e00d81ea9c0b0cac5964e0386562cc2700c32f13b9278619789e09bff1aac2e04dfd88e2008a0afc61302bd37ee07f8d529bf318f4333424f8a1e2284454882b101a093a6fbc80b118e1cba6bfcd631afd37d636e84b69be708442d94df1890237be40488609b430e5c2c941bd837a36826f6c45f099636e46ea88409bd737645664de98ba627aa6f3c6ab0d3e12da6f2c3c51315378e1d485929bc319042e988309bbf0c846eec0c30275376e1d4898a9bb30d944b74dd789ae12da6eac82d05e611fa6e9cdb908be132c1504dc78ace371a6e8c55b0b9a18644344dcf83be166a6e6c12506e2209416b8afe86fb157c1be4dcb8d9619043974dbf9b7e324a6e4c0690811371e36b85c09b8b309c3208c1e9b870d944b14dc186ca25b26dfc641191536f61b289709b7718f43228c8c961b18f43228b0c9b73117c4ab4db388be255c26590af136936c601182e71b5f11cc3584dad88be056c858847c9b57148c6534da98fb2210224cc6bb093109ae135812082c70d740b14da785b224626d2c63b1921368e31e85d91a59179e2f3872e9b4306bc2ca4d9f901222a44da4d9d9052414c6c84d9b8656251a6ccc3d31b2f078c2cc4d9592fa035464c4d938d661adc5724d918c821d7a6c7c36512c90df637c837c9b1b130c3784d8b8dee1e9445089b49b1312ac2c44d878c2233ca6c2cc29065e27326c1c36512d5360645086e89aff2acc6bec361127d35ee08e8405023135e655e836512bd35de35a8d649aeb306c6b9c32b166935c61fd85c496a70cac5a94951865625426b2c6f90c2635920c7c35d031d35962ae837c831f1bf40c74d6386ba)))) (q (q (ReplayFast.packedGroup 6 0x117c35c90b10f22414c3d6880b06d606f42629159024a070c510840d20de36e47d88511197a091c5c341c3a1da42c43d6880b22b2049416f9099048a070c1d58a5a8387117c206906f1b720df428881c319790eae16f90ed21621e443fd8c691886192462d853710fd06f686290ed21621e443fd87ad10160dac627913f19ce103483781251f12144443f8faa835704bc35c90ed21621eb422f8ded07521e443fd905310160dac0d581bd22b2049474a82d705be2884206906f1b72413c2888cbd170e137c123c919038721fc68141bd989e339c2068ffd1f123e4c67241aba1da1eb44068ce11dba3422097d0c517cd034e808812f1e8e2fec0d58e0305be293c35c836b0e0243ac3c887fb1802034c22d8675180e0b7c06bca3b0c922ffa069ca4f0996300435c90eb0f5a20243e0847f01a6035c60383a90d72293c3c882fb066e1b0c17787510ab2158c2b285930c5a05843c8905311e6300c3a5863d247e1c2c5918730835743145ed412fa02206f453b812f16a5068e2b38596825f132c22f86fb0d720dac0a183370bce285c3d687910f160cac6f68a971012202c40683b3075611fc0698e99024a01b474a82d71e4a289c4738b81081a41bc82785110a322d8c09784df0f1e21fc3a391230386159412381a303553c962658edd8a2e150274cc45f0fe241645c04a978996117c37d86b90f5a0cac404880b169e11fc3f886c30a2e034c91888568bcf132c1b582df0bce380454b85171076049470887f09c030b7c22f86fb0d721eb4404880b08fe033c74a81250fe245743ba90590a2232dc38580ff09be06246a983fd0235179e16f836b17a2380454b85170bce17a441d8bb7024a230441f87f09c030b7c37d86b90f5a202c74a81251c013a561b5883a9c031fc45eb4c8187de37ea637c3ef1c5d30e61228f2496a73f2c5a9487f9dba0fbc36e85c7096e0ac443f4b5396a6405a5abc6df14c12d4e16f86fb0d7231343d6880b181a117c1b58bcb22264162531c62d178119263c986450abe1922530c3ef0b8d06f661c8a61218a2b5c6378b53081a2d5c35c836b0d86145c4ab890b1ece0d8c5338a630c5a3e4c5e083cd0776440487c81bd03623eec1a84c6f987229848628ad706d631bc2068be90d720dac743895698df0b7c37d86b914ca325c1b186c30a2e1eb442b880b06e20d4c1a8812505621dd44358c6e987343145e24a61a18a2b5c37d86b914c230d41b187ad0f22202c82987fb190e4314640840d06d63ff474c8c8318fe18b47c98bc1079a0eec88081d91c012d263ff882e94431ae46308c69169a255c367851705b202742f9872e942f0cac50b86230c2a288250bcb490c2e285a56bcad70c4618545324ad79872185c5254a0d9d2a2b5c5064b178fe2056c56e840d162d457622f84fea27f313c89f8cc320b233828adc08d02e145663f8815b18d21034684515588be4162660c6fb0df233028a9c6810f8119d635e85670ce929de86683631f963f8451a8a3b081a179a527ca770c2a185c52747f188be1fc2626cc4d0c2a185c5284c4d989a188c53e515183c2166a896d12d0b29453e7d78acca29b15b40ec8598a2971b3c39843d38a1e18cc00d808307a643a28a4d22f03ca0b941a84c8b9926322c64b51458ada15ac8805143820a41e28a0c6c5192144fe661845f190944ee8999137967a0ca44e85133865e0cac4d0512d83b24402895c32f138106f60de9100a25343e41a851278c9a0482808d011224b114c39e51238d861b243628b7aa2431434073917302e1447e3ba85131c2144762068abaa233157c31d85f8a22f1b243638aa495d32ba457d851315e12ba628d851715d144562068956a227049441d510f8c9a0462885c63d1a592b5e3118ad6a21343e41a9510186d643e40118137107543ee53c877514e143e617282e7004543de36486c7165d43d66148c0520de2f52877c6fb0f2220f43ba8503178e10345f950ed8df61be466750eb8df61be460050e9884a1102871c1e10b2d43863c8883d20b122f61b888bca1bf18f45db50d98d7a1c04172856d0d613546206890a952f2a5c30a861714b92a5e54b862318c52a6e6a886170c222a6a6aec46b1ab943361b18a4894af295c30a86170c222962862c3c9213942fe2af86450c921d7a7f3cfe70c2e184454c50b1a162185430b8a5aa1632a543118c60a15f1a041b885f909fe3cc61228f30a157146c2648e15176d428e85c8beaa13b143407384eb0921425e36186410ba6222284ac6df040a159c2e15087a106312630a8617146929de53b86231891420e521862317a141fe28d8beaa0f710347b350719e7e2f3a833c7150dd9418e3168498a0b71b7c8f35055824a0d4a6afc5231abd3ff631e840d20ce3ff42fb824506e21a2c1aa812520b140f636d84ed0de140ee76e859294ff184430b8a7ea05b116c244502b8a462eda814c46b09a6122280ec6410ba6199a80dcc11202f0cac599501587923e4a6f2c6331bc9404635e863314e93e861958a2292af1be43c8883d0f1a201428b82c712ae049434586810bfa215c1228fa0a01f18cc805c3cf0b25401666a904f1975400e291872ea00304942814e1988ca38627dac6db05be3ed27fec63d0bee19fc39848af8d721e2c3c687d90dde0be41408073115d1386270876e9ff7033c0c4816c9fef13d43b74ff58db2) (q (ReplayFast.packedGroup 6 0xdac2878c4d01a6288461a80d321d61c041b5850f189a288460e8ac50d7230dc5accc9f182e2fbc60c86cd0c912886380836b0a1e31340698b5906d628846358c3906d6143c3808c4d21d631741b8835306aa0b5c12286b518a231dc50a8a39148a28ec52186cf190531de1b188af839e22ba62ecc6b18721c041b5850f189a43ac35a8c5118ba31dc7f08b390d9e215a63bcc510d6a157431e87351182230c43b8c45048a426416b8c77142a28e451d86cf08ca209263bc6b506c61e9261cc36b14422ba4380836b0a1e31348758c3906e20d4c16b8c770d6a2b045648a9f15962afc641c55d0e8e11943ea4c3995d21c041b5850f189a43ac61c8ac898ef1b343678aa49873157435a8ac1153e2b2c55f86cf104e18f423288c110ee225461c8c4498d731ac5674c7581ce13b42454c6b86d628848668c638d6a43ac59f8c0717f230ac16c86d508ca15748344c5d98a22fd452286cd06c6215a628c51720fd31363178498988b15742fc4c3786c628fa61aca850c22185c5434b7d8d421bc25acc61315092d4e37c908b13712d0636d86f096471bec37c8ccc962f0f0c84e4a9799de129a53fc15b140b28142fb4a778986150a530c47522b9293e741878a944f10341d88d171b5a20bc09288051e16426250bc6b51e5d279e73e8c5091e71ad471548e79bde163243fc45d17d51d9e1d88f628e9314dc25d451f87522eb220bc41710850f4e3088617148906ae23883eb074d034e06981ab1591034e06981ab1581034e06981ab15850df670884fc81a70f4c06981ab159d034e06981ab218a2af428f86a30d5a070c56590c3175a130c1d4837c8a3f147c26281c315961cdc3308abe8a3f145c1be851f0752230479f81c3158e3e4c56546ed88e21ac228fc83f0fe2049474a451d907a13fa23ac841105a345a161c51b1b9506f60238170835706f406990c503561c1c1b190cd1d0e3f8451d851707a628d42068db912163d9c4208a45148220b43b38f9309860ea468b41ab837a034c8628a170dda21fc2ce86d708ea37940d58c070b3a1b5c0d586b921d6295c3d6880b06d60b0c5eb840d089e413c1d4898b0e2a19845fc42c38d7243ac52b87ad1016326c5138c67024a10343a488e7200906ae87586b914ae1e443fd87a51182222c371857b13ce300c31e824d14762cc447987470a3e1474333866b05860b040d549e78d72295c3d6880b0f4a23041b58a7f12ae145c092840d14ee30ec3a38b4090ff1bb450b90eb037a1ae406990c507a6295c3c887fb13ce21fc5308c0714ae117c61286b90f221fec54b82d9149d2a5e3c887fb1232293e5c28a4f169d21fe35c89e721d6295c86287910ff61e94460836b152e035c35682e505ce2ffc36586450abe1cc42fc8371048a0d54092887f0cc21c547184a9792ae145c206907093cf43ac52b90c50f221fec3d6880b0f4a23041b582df144204944f380d7180d279e36d8a9709ba279a54bc9570a2e1fc42068f3f186d1bb60698737216a1c041b580d320c6143c50b81bd218a13dc62486ec93cf1dd4622915518e921fe35c87ad10161e944608a7f17b621fc16c8bff13ce2faa43fcb6516b2146c79f46ed8e6e43ac35c87ad0f2221fc40587fb024a1bb460386b921d61eb44058be908be455462e46ed8d7229fc35c86ed01ad29fe4ab87f1081a2f1250bd0eb037a034c8628a97142e379452b8c2b0d721eb440586d717c629fc0928c0114ef1ae43c5882d06d6117c28b87490e2a1c7c85684c308fe3fec46847498e9240ea23ac0d30dae159c862836b1eee288409b8474942f2a5c87586b914ee0f4c52b87a5118230ac6008517142d29de54b90c521d61ae41b586db07a6295c51087a50f5a0494460880b191629dc6318cd11b1a38021e9c63307a60f148a28592952f43141b5870120c6143c39b90eb0d72420c3d6887f101604943308a7f19a21dd465b4a7f97c629de3f88c0094c330fc63e8c911936293e20688d6944f319c8aa8cd4942f285c3678dc50e5d285e5be8dcb16ed1e3e1e68596837b304c0de8c4d1f961e3c35c80d30dee30343d287ad0f22230440587fb06d6313450b8bcb1ffa2fea510c2df1075285e43f8c0e91cf1c54330487f8e6e20ec376c6a30dd91e3e66081250d72034c862836b1f9606f462687a50f5a1e44460880b0ff6303443f878e88eb419c4c588e7077611d2473c5671316165449483ef035a171a43fcfcb17f61ae43d6880b08be41645e5480f85520d423c7cc77186a321c82c8ffd08ca320c3a58c6a89bb1374378474b8e6e19820dec0d306d61c04319850f093206f46068c0f18261d2c31e8fcb0d723304069870106d6143c319849914fe1e9446083d316661b3c8a287310b2616541b883bf225a45223a5c63307a61c041b5850f093230347e58a7f17f61b6c8a285930e930ea46c68dec8e8f18f4367872e8c9318f42f3c7a511821cba2b1c32b16f90ece067915a87571be43d241bda18a2f72069c0d3037a2b02123d01d0e9237a20dec0d3159a404406990c515862b2455e84cb037a1ab4567837d07522eb4123437d9a2e2aec414840d1e6506f61b590c52022034c55e81bd048f2b2c0e1cacf1aa22aea0dec83b024a2c5c420882d1a2e2b3c55d83a9081a3e4c7a2412f8dba2982069d01101a604bc60241ab901e1782097cfaf21da04bc0d58c290986) (ReplayFast.packedGroup 6 0x226c1808a2789962af2180cac9060242e406b889b1c02145c6d1836b157a2b2c5138a8d88a62aea180c0d711360c041b58ae9159e1b0c55f84651d320dc41a883530562049454680ef06393a661b58e95a22630d26d3c6fb12ae027455f430181ae226c1808319953e445c2ae86fb0d6a2afc2328da7081a2c5c55d43018aba035c44d86b506d6380455e8ae9222e2a7c22f86fb157e447c1808125063136b63738f2e86032304461889510420c02457c4c91a222b7a06bc89b06d622bc6d68ac1180e28ec1b186210d6a1bdc370878d100a0cbc60080d71d4627126d6ca3b15820d8c3108e95180e22bc35a86f70f1a20143d288c106d6428c3998c0101ae0dc46d64e959136301c36186f7158228ec31083630d6a1e2c3ec87ad10122f6c6008beb1d36157422e8f3694bf13242658a5e96b301a411f491f923e227a457ccd5113709d485c889b0df609d428681c31a4a1ad41b58acd1f5e1e2c3c8883d1d2a145c5ac8245115e049487d84ff039e116c3458f8e915f1ad437d87a511820dac1a983711c2e42dc5388683115d3a560e18c309d230ea42484e8383862b3273ec613152d39763a6840d10b220f42804e4389a20dca71cc3a9213938ae36f82050ae20fb42e34e0184ea2fa461586b318d62b3c5248c071e5e09bc2ec8e0117ad384671c8ace9c070dc46454e0188a630ba6f4c2bb056e171213ac0d30386306c0e18275182136b636f8c8a99a30b64367882484eb070c52381c319a234948768de905ae0b7c6188c29180a1ad48a78791107a1fc4092845f06d615746d690690a1e255c13a86cf0bea22bc5574de983863344692914f18621ad48768791107a3a5409287f1180936b68a78c0504de2f526c6c6e1218d362623885711f2135961d88e43124934963108613152934762298bd49a3318f43a390fd0bf133be0e18c1a99cb17641334cd59c062b0244dc1c3180909b61d889251bde345a133c6210d6a099c3d287911c56222c3fd866904ca3112133c2671116216c43b889b04da3112668c1c317cd293e35a86f9149d3336092877518092a5e374906511352a166068bed1a4a2a12348c6d505b21a42546ca9709fd0cd619a88588387070c0698c09151a070c606426f8df209ba64fc5ab0f7614aa645c2df1ac92a3626e8a8c986b1b3423285230e8a42da546c6130d6a070c5468fb506e230d2546c1c30d6a184c37c855d151931762068e1898733f2c5614c3598262fec5f68ac30d9a148c7e58856951b304c5fd8bed15862ccc36684651f963472324c6f918262fec5f68ac3181e1b342918fcb0c912a165fd8a271795020e0418d18944320743ae48fd85b21b5441244d389a60dca2a4c549216d1dce31e85db0e5e465444d4281988a43f439a41c381a628840e1828117fa305c60e8bcd1aa21d2c60c428181a628840e189e706d614d41408c17183a2f345fe840d193e44542108e5c8503070c069827d986e2b120e1c0d31442070c3b9827d0d6a279c1b5828111fa30d488a8c3891fb288406981c30ee609f447e83630e96291247ec74b1595113e51a836315750a063a58c2e84fb279c13e409d8f2220f43d288c10d9a1ccc3ba8c5d013909f635a90eb06d62a1428b8c8b04fa2914521840d1ece3a44520427d8a2e1ad41b58143198244543d287090f222b2447f8bf311fa214446087c9107a073c36687330e5e413c2278447048a09f414080a7151a4202660c6b506c62b2455f855d081a1b34232904f1082210c4058825100a231c16b85fd0c8e1cca645c5170d6a2f4451a8bc715761574366846506c6215c877906918bb0dc409282d706a51dce0e187730e96300a3b9c1c301a628844f386b521d62b046038bc91806300451d8363039e31443d2878d11821ff479f892517fe1dcc5ed426f881a09ba61cc74b184d30d63a58bd28ee71cdc3b941c381a628840e14b598a2e0d4484c8371024a215c31fc68109fd113e3ba8fa50e65070e4f390eb06d62d642278c350c7e145c36c86b506d6070c56483630f4a21446c68540986b1ad44f38bc918022b0451d8363039e1e343fe874d124a19841d48bdb0e2e40a2227c6b521d62f5c5248c0718562b3c20690cd089e3c441d48be90a1a40a25acc6b521d62a146288b590c7e1ad40e18ac917e60d8c36684650f4a43bc42b88c1024a0dc46e5872f06a60d5460f86390d461ab415885c296b3317451d4a8597ae2fe46038c2b159e119428990cd20dd070e5428363038518fe51a8d51148509d628b86b70f4a09d4460863e950b1ad43d28791118220f43fd85170aba18f439a90af0e5d09d628b87a50f22230441e87fb0e6a1fc42fc83711e61099e2ae866904ce09d46c48c449443034c380836b0a1e31345428a2109bb1b6426e4a85950a184430b8613150d2886380836b0a1e31340698c35183230d406990eb0e020dac2878c4d1442049460e8c9f147e2ff45628c8b0d722d6261aca21024a1c041b5850f189a43ac61a8c3899070ea42c54c358d6a320c5658bf5148a300c1b18c34990731446608a391476320c5214cc18d6a314462e8c8b0f2220f43ba84ff0fe2116c63a8bd899170d8c55f8ac919071b343ba863d1bed317662e8fed158130e635a8a21024a43ac61c4c7789ea1bc2635d0cd159d31765f58c010d9a18f43974c39959e43346038bf9186b41ac3ba4a218e02))) (q (ReplayFast.packedGroup 6 0xe3404e4f658d6a3d923dcc6b50f7144fe2c98f95125144de2738d369d33174c74c513380d203fc26f811e9c3b1e2c416847f0f820bbc1d48e1d20d1438e17182e10ace38ac49490e31f1d44b68968d050c363182896c6110c2a31923a9c7531369448e28b88269f233e3c7c8511f81f60c8a88bc0ff1d561abc1ff511584820ae433c510f8d421a8c06650a3a1f2008c06f813708e6428a1e0c56b0782164a880d01b158543f68878168a1f70c74119859521df1ab434f83209a5f1b0c69750e188be1202866c5110aad430e1ca8f8ea16b1b7c2e34feda1f23fb20a0c46f02813fb628690511fda008a661c56d03b61652652cfab194a330a858c56d207542be011813722110e9e23883a6a14703f4066508385be3632376c6e10dd90af606f82bc9d2b34d474a5081859e0a9a83fc51b0c9541c6073819709ce05a4694848aa0d738cc55d447588ea36e2833c1e5035a3632705ce0b15810e36380836b07192ef637e86f917792ebe37d86fd175d418e1e0846d091d416632986069b5f1b746d750558e3205ca81dc62d0b2940b638c8678a0531c9490b816ea02f0aa4157860684c306bc130412d803a04b2808c39700451cae1ae872a87470e8c20e4d938d72364a697cd351a5d401607f8d8d056e0ffa7cbcf9715393ff632a83249ff72cc428b8b329fdb3cec071836b021b04dc066810d02d93f8636f8f8f0d613f2e31182829f8f0b6c3c14fbb957e3ed619789c29f6344ac55e4fa58646031c3584f979a1209245e14f918dc236ba2fdc6c3136a0dc42fd4f8f85c23e3a08dc0fb02353e3e17180229f131cbc3658c229f0b2e6c1ba8b3c994b146c6524f779672191459b4d6d9ada2b227b3ce5515853d4e0ac80c3023138267048ace9e8f24a47a2c6e108e60b8c35849a9934e145c4d44f3b8a1a414401180e309150e36284838c9e7305040b84f3381fe0c72798c6af063d063e35c818e9e5f2e2c1ba8b2c9e5b301428b8c109e4b02fc06086b09e23143c05c4f0b865e273a72ace5518210df628b837c9d33186c0bd4e958d8a32c2741ce371d2936862b4862b04b6182c7418da108393a5689b8acc9d0715a4315825b0c0e0abc4974e37a26638da71ec45f0a39380e4da8e3d0dd138061b18a449b5b1b0c3638cba9b4f148c86f45fd848a17f26d1c6a1091135ce7f08ac89a5f1b2c65745fd881617f2677ca8f039e2c3a4c6c1cf039a26322fbc55d0bed2c4e2b18b12998334ec5644c378dbe170a5b0c6f70df2325a43fc45f10fd289e5138c30951b2a640e78b188a3b14743c84a5f8d9a035c3974a278d9a1b3c5b044ef8dae13ba4abc45101391d16366852308ca1d1439747598db613be39c84ee84cf1d643ae41c388be119463940d38b9a18ec133409d813a034c0e18c088633143424541c3838602740698c168387070c04e80d30632255c0e1809d01a60dac13a8f2d0dc21acc51f8ac5183a2ff41b186c30a2e380c42b495781a63cb40e186b30df20274069836b158a30dc60e8bef17fa314452f431985be09d66b98ac48387034c677809d84ea027416f81c320362b0c13ac09d04ea0c644ab82df1a75255e13a81c3185122be07388b686332b2413ac3192172027413a82df115e3bb4457809d04ea0b7c35a8cd51e5e0cac3738957167d22be04e827505be3354513836b1c22145c6d18acb157a3ce42068a8c863322bc28682750aba184c37c809d05be0b5c35783191dda318e35a8fc6863322bc13a809d05be0c6466a48af915e09d404e82df19aa3bb430986b506c63cbc373895718c522be13a855d0c261be404e82df0d6a070c1b588af15d238446d18acb140e33546d38cc115191926046816e84eb070c52381c31d063ebc13a850d0aba184c37c809d05ae1abc35a8f96813b02743248c0c99171be487046498c9242e46458649013a30e45fd86b517da1194291906f162e2f2a645c09d18252a1636e86b114cb15c46974a5f88ca1eb470b880b06e2415427f4649813a192460647938ae607fc2e3464994be027461c81c304ea1ad41b58c130c92395480d86e1147a322c86383710f26081460546498c26070c04e86b506d62f7432484531509297e04e8ac29137148c74c4301875240b206bc839094d02761b5889b01ae0c0404e84c90996297c6d685171c0229b485c8a649c031b0c37d86b50c42073c1b188570f161eb41b8881d10160d4c09284ff0d161b9c2c44dad9856297e44d809d09960c0406b8e011b5a297c85c8a3694bf145c30984c90d6a0dac52f8535213a039c58b83a922420ee45268423024a103488a8e5d05ee3cea748c68f09fd36b635a8dac9487033c748409d8602035c44d809d1d2a3c2c28b8a431fc21884195884b16720dc419c4f0b86d61ad47f08f530a2e1bec42587ad17e60dc440590550ee93a56615809d8602035c44d8e011d2a027276ec18911a13a56197851706d642e44ab8983146e117c7768e990dc2396c86382051481255e30985170df61ad41b1864a813b0dac28b809d1dda28e42328e991cb6290436f8c8b06e23a5204ec6130aba0cbc28b86fb0d6a0d8c1958f2f12ae212c2e7809d06e22fc44e1905b165d3806700830101ae1bec524855d0c261ad40e783630f16207471c858a99cb18f46724ea388be3a66450889f107e414c7c284fe8603226c1808e9921723a6e2648abe9d33) (q (ReplayFast.packedGroup 6 0x55e0ab8122845302642258ecf056a0abc75e8ebf0342085c1bd81f482af3adc07d82fb013e0ff4762844b1d9e0ae415a82af1d763af475f81a1042a21940ab814302763ad20cec3990ced03de2d38ecc80573af475c8ebf053a09941128984802308840ce8ebb0022204484880f703060adc7604011833a3aec1148e7b015600ac3ad913901ea03dc008809f07c108a6114844b1a630ae47674229827e100c761419d860e06746a18d310f661edc8488815045203d293fc1171d9149f60858eb2a4f708ac16547cd80de1f32009cecd0cc6346c2d7844b080e3b2437385e310da44c489a80129a370864766401387c6004c68d527788663faa84dc097213549d61fe8ec4a13749cc33185a30432426c0fb52718b46086493a806f24e149d642e9273834249c61598ebc84ef09dc759526f812e060c759810b24db49e473d4a7b94f63aca935c5af070e112c1f441398916084c09c5269a4aa499450348b189be22c2933cc0909962f7a932d25506be2aca931cb3506ea2e4a930ca1514520dd4524525f9f0a30c28d7c55b235d49765f48c13099630c292dcbe712de03545665259896a1ac292bcf8f07fd49561b1835d145149461c38670a49f13145f3524b893e03da924c781227a213a250c0a309413f1602180ec9d2f012c0764e8f8ca64672114c01107c1089e1138fc504623a3a113c22704523a5a150c45f054213f2923c9931eba2722645c615191549161e2922a931f0f144c7524381aa12020aac36300ee03540aa4e1d88ba38724f8c45d098e11fa0a6c14d13e149061e48d5ca47b14142718392a4770ea46ae4a05881a185450284fc94171ad450552398d461ab42e05237840a0902919c4f5168148c623284fea45f178c3f387b6a45b3ae42c18ec28323051c0c84c8388b61a2c64191c8a45718cc2c9522981c203f426a811ea44f1be430a87a49f4f3e9c4dc5223803e096c20e80629b2f18d41ea8d96a443096c1b4921f81160a9290ec6b30ba621ca90dc3670f4948560679214a433137c1bf521581fe485290bc3b11371485626f811ca41f07041214fb59f6a2fda906c32b165d482e15585c2816302c407a4f1585e60bd478a878aa413227c82988a710021a4c34c89551b960f6428884b687cf0f9c03052078812481621c8e6ea4070fd472552018c3221a62ad886896a7184c5a951fd857209028fdc2d1040209028fcc61f086147de31591f58ade181a8f9c63b0ccd47c620580dc988b0afc62251ef8d7e0db401451ed882236028f3d0e3063d47960ef91e38c6a16528f0c50b079e12227c8cf910045477e02880ab0b554776010801906d644a2111c02b044647028edc46b23b31b8407f84bca3af145c5db50a98d8e144c85440d78d9a035c85b51d588ba1b34399851b098a035a8e9c4e70921474638f87230545466e286919a807700ec04651cf808a0232184c46b06110cd622f855d0762347c2068334a39b22ac28284cf009612221a1c37505ba0d0a8e5c465111d17e631e85f89eaf15bc7ab498f8c66166a21ac435131d4726286848e9113173432086cb1111471e32980dc9e631a8479851bf984a2e541ba8b3691ab112c46a4ceb840a08ea31fc51720a620f431f872e99d3142c24849f58d6e1e924f9c5d916a527c67648f27028e3caa438c3870342112c43849ed93da33ac4f889fd0b9a27d24f6cce913e627bc2e989ec93e7173c2ec89f299d3175c2ee85df19d133ae8df8cf30baa33aa8dfc5d10bb633fa015c02b237d47161179278a3871e843e840b5816a03ca8e0d25b058946fe111805a87170e2c22183e2a37701bc0368ed88b1f163c8d251b9833e099420742e98042007c1748398a36f00fc0f581e50c6a164a8dac32915850a268fe8289037d46c61ce83f2801b0034009885ca2fb189c8be51af8b9e16d22bfc5ef0afd46b6595832b157546a607f8120a34f144c2a151a5809a07b28d0c45d098e367c23f47bf8d6a1efc33f867d1c511f563ea90b6a33f1abc35184baa31b1584181918ca33b15bc2e14a938ba62a4a8cdd05109114666122872a906318e44185193900223128c8c473097946366c891950eb9462e158823aa3130d843d24c458aba1ff44028c450b112d26026901093ef10d422c49d7898a41345a48baa939b44240618022937f26fc4e689f70c36275a4e6c6110c2a27624dfc9bf139a271483d89caa30f33c430f8c6084bb0974129809c802b205400a4651830a19428c2c4352307022c00d841ca30318ac2b481df0b2945f62b48606a2f702ac02d5179879218d44c551778ec249522bfc57f02d545d62b781a688cf02c423384a6a2e3181c1228162a2df102c30242138a1a084a8b6c1290ee922be28688aea2d70b6c1ae8344a2d30afc11c516788ba12928b2c3c91759422e8458d1e9d47145c75151618d5a1a7c19147578eae1ba2622cc450382091414f515f81160a9a8adc82b175505961b48164a2b3069c12d8f98834f18ac0d350598792262a6decdbd159d1586365856084ef0c1c13b4f578c4a4162788c0871e2117de30985f698eb143463a4c458c263112745c3651d153ab67568f569b3318dc6cc51498c6a373a4dcc61313710cee319833a921b0da448645278e72149a661c63519852ebe37b8bae977b1bdc5de4e138d72384a48cc6f9123121c62d788711a351dae036876aa28b) (ReplayFast.packedGroup 6 0x3403ec2af1d7d003602a8eb3030a000476284a3015e1ecc0068ecf0d2a01bc11b400d8f660154759818500023b1425185af1a3604c400683e880bb0abc76740058f6607ea000c00500aa3acc02e83fd1cf601f400080551d66014c2de82ab05623b3c7668ebf1d7a0adc33187b3045e3b040c1877b0fa60b2a03ec07d07fa39ea03ec07d1d9a08bc10f8ebf01870aac75d407d80fa026493c407d800a3b340078ebf045e1d8c3e9875b226a0264000807d1d7616f4338407d8002167400280551d660c3c0fb400f80aa003c759400180aa3acc057801f07e6124c1fe8e7b0002027c04c80f3221a01f2000c00500aa3acc0008ebf001f0ab476082ab061e3aea000c3fd1cf63b3402a8eb30f6608bc00081831d820aec0078ece8003007c1f9849300aa3acc05780f300021a5202ec3071d75001602e90910ec20ff473d80051d760aac75f87b30ced01f61fa87b4800b0ff473d805d21221d843c38a2b000a01f475f4005842e219400281f480bb0154759801f1a92351c0618ec1018a027c0bb817d00fa3adc75a8ebf001603240658e7b056e3aec10b80f507e601744c28ece81eb015475980af092603d2062c0551d6602bc07840c380aa3acc057818301e101f602a8eb3015e0abc15582ad05523b3c75d8ec11d7a3b342d18d4114561e1c03e407ba2223502000d091000245da008c01100ab02bc00f8d491a8e030c06280c71d6a01b457b807b1d9e0abc15d82b505723afc7608ebd1d761ecc19f805506f60944762812b1d9617fc7638135088a44ba128c07b1d9e0abc75f82b91d76085415d8ec1056a3af42d2807b1d9e0ae475d805501863ad415d8ec1056a3af419f81a1055e3afc3d98af700da007c3d791b3227a45fc12884430bca21c21bdc07b1d9e0ae475d82b51d7a0abc75f87b305763b040618eb5018e03146a48d470b3a01747628ecd043221ba03dc07b1d7e0ab415482ab1d823af475d837b0f5e0e3c2ce83031a810e3e1bd87af00f63afc1558ebb055a3b041548ebd071e3b14181884c871f01ec75f82ab1d76030c75a82ad1d820aa475e833f018a0d6400f83f3095a3b2c766872d0b462ee21bdc0c31d6a01ec75f82ad1d820aa475e833f05563aec0d0801f227a09442f285f510e101ee06380c5003e00746a48d4700f63aec1bd8ec5071e16e41f9810104190e3e1bd8ec500f63aec00f820301fa0fca1bdc37b1cf608ac02880c31d6a1ecc57b806d089647ac3e987b307323b321bdc0c31d6a01ec75d82b71d820ac475e833f018a0d641bd87b323723ae411a89b280f7346c57b80c31d6a01b403d8ecb089a21b43d987cd1d7a0acc1c78ec080f7236c2f0844b0b7e3b24762859d07ea0ff47618e7b1d9a198c08487630f8e01ea46dc0550f662bdc0618eb500da47ac3e98ba91d82350c73d800b1d6e236c84dc6631d99350e57b80c31d6a01b400f8d431d8a16bc1c74d4389620fcc2ce90d097531ecc9388ecc95ef030c75a809f02ea05fc75b8ec10576002c15682b71d9e39ec75f8ebb042e26160078ecc90e31094763486f82fe007c0d0833f0f9a463c22187af1d8e44f421285e504a117fe1f985ff24b121b62d18ecc8b7f0314061844d0896111c7658ec51d8e12b48d845b98b7216fc35845ff8bfe1092432c21722f521563db9135102a1d6c1f1800700c11f9e5158d408f6b493476147b3815a02ac75b800b1cf519c61cc8ece8bc3112c1fd8ec48733198c165428587ea3b0a08cc18901de0462007c2b3056e0ab475e8ebb1d7e01bc0d0800f0156426c42e41179d8641d4763400b80160a12008c3051d65002e0058117046a3ae41fe8ec5056e3b0493e830500210a162038ec8822f3b341fe8ec5050a045c764800b056e3b04373839902163acc24f8305135e13744d24011893e00440fd439985f60ff47628ecd022e3b242018ec3070e002c15b8ec102163acc0c1924b0f1220543388d30850b002c766822d03f70aac75f400ba4fe002c0fd8237856a3af20fdcebb00160abc0fd8ebe83f30c3c3bf87b7102a127c42a400b88063b3475d8ecf0b4607e41078237080e3b2437385e310da44d400541f783ee49cc76042379d9a3aec2d181f9041e198c75f82371d7248b457b87b70fce49fc37385e083f33aec1cc8ecf0f663afc76685a3022e042c7648eb3043a1b9c18381f90f6e1f9c20185a31d86178c2f0865d245a0b5414283fd1d7a21c476247b39d9a168c10c8663022e3b240858eb30dce0c1c91781f887333aec1578ebf022e3b2415a8ebd03f70684766821902163acc18381f50f661ed4437400f8b460e62005d18f03f23af418182b31d8100260c18053061e00248bf91a32366003c0fd40098012002c5d4481182ee05e475983171d8119de8e28ecc86f708b4766422982f2200a0abc06f22fd049e17d810f1cf6049c762844b04523b3c15c8eba824f03fc0878e7b01320bec0ab91b1024e3b1c7618ecd088e49341188ecf0eb60ae415a91351d761dfc75e4157821e39ec04c82fb02ae3b3c2238ec70cee082c75d41578b3a0ad42de8ebd1d76350410d837a821f043c0ab467780b2204433b8ec490230bec114467785f603fc33b8ecb07f6048c2a885388cef026422684491d9e3b148d883fd0b3a16f41fa8e7b1d763b34761821f249a43cc0fc41578216055c76083fd1d8a112c1ccc2bb1d9d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1db615b82b106a11d8606a84828e8303540a846a98b121f6c2314695959619de59d832b185919ce33886730c7a190469d8b0a8ce72c4c586864506562de2338c67119fe191468246718c7a190467d466f9c2230c2328cd031a1618ec684464f80d601448b145ff8abe19142d9428386ce01dc82f82828bc30ad414e45bf8ad20f145d645bd8ab6372c8c989548b73182c15a860481eb190407a45a58a1612222a6c06f237914860968d3e8a0f450c2ab44ad84be06fa231c2db06ba0be2226c5111d5511263148a74801f189c007444381fe437408b8f8f20cd10de2ac867f116a181a20ac4c9152d101e00885c2843709240b14211843608421f4c6730cde1c921f2c6ad05c60b841ccc92917590e3e85d837b91821fb441f8e9106890c6e49a835f12a50c4e35b8462861f1bf48c442cb867e46e2021c16f008605b2062c24901890a4e0608dfc850b096c9118da11c5909de15a82bb06a109461f586e108d61afc1e583f91f1e1d3c9148d8d036e008a11bc3610626248a118c0bd027508be021808a84531b7410290c71e6603fc35786a90d361ab425e83f11fc20ab403281170471064e26f8192844f145c3be84fe844b0abc1548740843f182c57682a4843b3294673421b843a089a108c227043608447494219899605ea10bc27b0b2d07ee315825b06d20a920fcc4df1b9107de2858c4c83eb18bc39d850683431cec29041858c6207747b441838c4a471c7ab90a1164905de89f8f9504f624a48a841578ca645d209ac3b11a3d04c62b3878e82571a0433e8296824f0db40b64117809200fc08f411387de2ca2087cd0f06a10426650851b197d03e635086af064103de20686430a0103d630c85cd0ab6199c493858681e711ac8f040cb86ce188c73a40c986ce188c03b8e78818b184488c40c3878633a204fc6350b31026634f86a1059101f6232889a80f71fac8cc406188163c4202ec4c708ba0ec423e405b8c56096c30540558c5218dc04e402986d61c0435f802880571bec35b8e3c8027329439740118d5a1a7c18f400d8c6a077c5e0400b8e2e4152004c43722e5001e0d6819c800b13242658bd8800300040038ec50012001473d87b300a2004476682b51d7a01bc005917f23560032005c01105763b0415a8ebd000a39ec004800b1d76085c0bc80131d6e1dfc879926e80233b3c004800b1d76001473d82170f66015476687cf073100060038ec50012002c75d80051cf6085c3d9800100223b041598ebd00563b3c1fa8ec3005a016c3ad8ecd226a168c8c7402b8012002c75d87b3000a39ec10b800100220aec760400d82120a12000c0071d8a001473d800900163aec10b87b30002049c08184b11d9611347678ecd238a0aec15a875b1d820a4c75e4007800200ac04f800d000e124c09381028057002c75d80f70012001473d82170f66044a003c00900163aec0028e7b042e1ecc46a8ecf1d9a0ad42d38ebd231e1edc89a88150eb60f940038864801b00240058ebb000a0032009c00b06063aea005c00905723b3c84d82b11d7a0adc76087b3000a39ec00580130f9649ea009c06f0f66001473d8051100608a40c38eb720ee3b2a005c2b91d9e001473d87b308963b141fa8ecd1d8604243b187d324f5002675f8ecd018600242d1805c8013001473d8231018600141548ebd0012463c89a875b24da00160028ecf00fa004c2ce83fd1d8a00147678ecd00163adc00087b308063b0c15c82b505760e1c75d8ebd1d82101c10c806f0342463c0bc8ec910ba1edc0fc88151d660f94249806080270ff47628ecd00263aec2d3806900563afc10c89ca8057001402e40139a62001676680050b4249d2002c3fd1d8a112c76684031d860e1c1f188131456001475d80131d7e0aa475e821d231d001601588fb07fa3b1422584031d860e1c1f1881500ae002c75b807b102200143bb407b80d20ac475e8ecd0556353475f829d1d720894132898680570ff4762844b08063b0c1c383e3228e015c31c800b1d6e00042e2802b007e06b4011857106363acc15582b102ee3afc75e87b302ad00ae31c83fd0b8a100c0d182b11d9a01a4201922d055600aa030c10f0205015610b87b308290046759818314f5003e2b48598801b09dc73d40099cf61ecc75f8099055e0aac1548ecf1d763af42d1821f231e002442a8ec4801339ec3d98ebf05563aec10f82af1d9e168c1548ebd231e44d43ad8061005a0a12000c01f00023b14004844908863b2c763864f0839002600680111d76000476280551d66003c03d8ecf0b5e002476082ad05663afc75e8d1b231e1edc40a876d24d6045a007c00d00223aec0008ec500aa3acc05780970f663afc00782af055203e47678ebd0f0e16bc3f3407b801a004475d80551d6602bc15d82b51d823af40c1830f1a190036249800d0a763b2a008c00d1d960ac475e806f05563afc3d980551d66014c15b8ec10306200c3cd80af00223adc34a818309264a64299401180aa3acc0068ecb00023b140088493093e1534764401185563afc3d980551d660adc760818305623af4037807a801b003475d82b7002101ee05786948023003475d80051d82000476280af00aa3acc008865122ae003475d818500a6055c1588ebc801b003475f80011d8a031476785af00023b1402a8eb3015e0aa41568ebd1d820c3c03d8650818b) (q (ReplayFast.packedGroup 6 0x124c13184b9015e00e41438295051e01fc1fe807880ff04148134079824a045403c82a1033e02e405a8f711daa3a14051807e81731e043c4913d0fc2213c05c902e80a3000c26d802f0a7a124c1b4817f097202bc1568039a032404c0288f588007136c01781250a7a124c1b4803902fe12e40be80af207e3dac1598181016a3ffc3c3878914561f841c182fb056e0aec7f48003095e41046a086450a5d05fe07f838282fb1c648cf817d08c2065415b8d8c82fb124c25c82b300f205f405a878921221f8405c817f1a1e0ff4757417f888e0aec8234079a00e3d54028c181045500e626d87230e3200bc2ab853d09260db41318039230a0a3414c807902fe014408282a10322401c1158f5485433f447a6822b89f2111468980b48323124c0cf884f0f7a455c05a8f7109f2118488b891e820b3ffc7e78f6b033e492405a4051892603fc082810b08c201447548fff1f9e08ac05582ca80a305fc0c8805101560a8479e90071fa2067c3d442a180da13e42228c9e80f340bc8138ff9030213e4222852b10921eec8ab8d0f016a3a840858f5e80731c6426d8723005e155c092853d0926098c01c902f030201e47af84b9016a02bc3c490270fc202e627c84450a5501e6782810502161eac750822b00f100e638c84db0e4600bc2ab849304c600e40538461222e02e41508195020a042c0c8891f045613e403c814b1e790a8605a87870fa63a0c10782c4832b05347b841919d5e053627c891e81731c6426d8461014e05fc15f8723005e155c2498263017203f4085814d015e06441c28e830cde247c10782c50f9e451c8d5887b1d5e3a9c29283e08323136c38c8461084a095414e8e8302eb075c0ee8022829b40fc754866f123e08ac0a3c5250c9d02e638c84db08c200bc24984b9015e3dac337891f0ed6149481f40af88a2428203fc06d09f2111464f876b00a23a1201ccf1908c2445c741866f041e1cb478e82b505723bdc2a58eee805f0ba426d853d09261c641318551005e118401c817500fe02bc77f80ad032a1e7c3d191570fa602d476a80ff1d06083c2cf40af86d2098c1438ef7055a3c1419f80af15660cbc83e40af8a963a4a03fc4db05d215441b6830b00fd014e05682c52386065201cc06d09260db41318ee7230a0a3414c8295240a3ee47d48fa31f5a3ecc0cf822100720e2403f80b91f8a041c0578f4900a610ec05a40b980da047479584b10166441c7db87a700ae1cfa03fc121024603f47e2402f8aa2144417484db0a7a124c1b683690e321184017811d024200f4076801f017e02a474880b50f0e1f4c1b48d93175e0d6c1318e671d06247c10782cd00fe3eb405382c481531b8487f9256805f1c642308d9300e60da45d7812506da1c8c1ad826301fe03f47338e83123e117c03f802f0296053415082971d2e102c21480b91bf900be107826300f23a340838f2b005e0b3442f8fac80ff117c0a38175014a0644054879d005e0a5c86982a1085201fa174c4db06da0da438e87110e3211ac455877b1cf603849028e9501fe12cc17487711a6223540dd8eb3853a3a661668e829d2b136c73d87190ef6154420181209d270aac7774e9187063d7c7a4866f028e254c1ba89469cf711ac27d4e79956620dc54f4e7581fe064a728c069241d387e38c87211c3d38f635b86b91579265635b86b9132938b630c8ad893b31ab41718e3093ab275430c89d89c4f1c8414382af0c11387e16786789bff0cac83e482788c237f2358c511106e484441346038c061ac26fed1ad17a9374e15882b922f9372619789b29b171c643304d67a4c630726a4c2b1056a170a6a3c3750e6535161ba88269a87329466b4d3181c203a4011419182ea06423bdc5050ef5219630f8dd28e830d943a045ff8d9617fa224c44910c916f62e685bc83271b740c94d1b8d9a3bf22fcc6110bf1346636291ae911318644444d0f80de477a53ac6f714e91f0e1b187c2902713ac4094d0d84c649922c7c1b30b1d339626a91da87b713441ed49878dc6261a099c6270265334631291c6997f01ac8dd4ca988d6473234ec6ff0d3a1a9432d85c7213e0aec0204c638c42318a626c6c51d312ee65db8f88919f1adc4674ba986d642ba5bcc2e31f492c9631890808503184c14047678c261d9a3b9c6130ee52c4e37b8ce4949f187c5274b0b8c2234623eec6b70fb92bde3098f629313187c4c44aed8d66362a54bc50920e129ee05e8f5281a71be40694a758d72334247ec6b911f91f0e31087c2897f184c25f49fb8a1a387a0f4c36503d11f9600b87e4930f1b0c74a49858c6a3942493c1e703d606bc8e8491f99aa301246dd0b90275235602490c0832302940c840b582fa02d245fc6a11a8922d607580e314c9226e1d884cb23d921c68a98218872713ac1c9451f88b61aac28f847c90df0afc336486d8c6247ba432c09d0c6e29d21a7c637069e389c87c485d8a360dd442b48558d7a22fa0a4c7750292469a426c17b0dd21a144fd48158e6e359a409c0e907961232333c61b0ccd20462b38ca91651200e10481be8fcf1adc14b47db877212223e6c0e702451f2e27881228f6f247c37447b589ce084a3d9c1290a391ebe1f78dfe8f37077c4c744b787de1b7423584b68ef7139c3bd478f8dae42b23bfc63704951df61b3861d0f151dee455846b0a0e13ea0d0c6bf0341) (ReplayFast.packedGroup 6 0xc26183690e22098c02c8ca91cf61364053807f012e00ba03fc0a706b61c64388872306d20db400184c300b202bc26c809500fe19ba04ac0a70006130c02c8e7b19521c4404b407f80fe0cac00186e5014e0d6c38c872306d20db4261805909b22ebc45580cf1cf611ac39082630a0e38dc48f894711c61444094838f06ee02540b1824501621e643ef815308c601cc0e082cd053902c635c884711921c24280872f0be2102c31c86051a75025609486b90fde1fcc3fa87d90f2e202c464870908c6248c0a985010e5e10a401880a5088e0252057c4d91cf622ac654846b12de30146188129012e141c59e8f850d61029e053857700b2000c2618e7b073634c445540a7814e016400184c30d3e39ec1cd87190e221c74391836d09b211ac22b92410af206ec84481b9015e33949028eb2815f1dec2888e7b05fe0fe4108823f137e274a053c0590006130c73d839b115615cc698407f86b61c64388836906da000c261805909b239ec1d48ac115662b3435980a7015e15bc2b3807f159226dc56289f3159502be1ad87190e220db402c8003098639ec1b484d915822acc0538acd0dce1acc49f8129159e0ea45d788ab19522b1c22b8acb24021904562827b0ad202f432d8f9e814f24fc0948acd159e32a43bd8511071e0dd454f809799ca430c484407f86b61c64388871d06d20db400184c300b213645668ab3158239ec4558ca900fe299405d8bbb0b6e387a03fc93f02522b3c654846b0ef614441c78375153e3f841ca8ce480b313641b4807f17b60db44af8abd00b20d6c5f38b8b02521ae437d845708a22f945e28be90c361c243c687f50eaa45ac80e8f2f19022f8203fc4d906d20db4001805900fe130c39187190aae098c22880a701fe03f408580971c9e11c474182cd02ea248204bc0030986025c057907521421022057c2550e42389c30482b904823a0a04bc003098601fc38e87110e42108404b86ab0d5a1a7c6f3802507ea02b42bc9089037208fc74140ad84f6078c2cd409788ae0db41b4872104c6025c054ccc31c61029e22b8721097242141fa83ef2142164c04bc6fb0d6e1c8c38c855703121c841ad85b91a721eb43c6879710161d54053809712e225bc4b6901d12d1025e0948096814f2e7483e8b99203a2e5204bc74102b64474564407f8986136448f80ff00a23aaa03cc66118090166288836d06d20d6c02c8971173a301c5f4812908a2115c5eb8c2f0c3600aa02cc0a70e321984288835b00b2301422884571792300c30d909710962ffc1b8820b1e65016603c87190cc2364c1b48baf0a220db4390835b00fe1a3c22f8be7157a257c094838f06e20164280840b012e1e940c788c1048a2edc31c85f5112d025e2058719014e19845f380790a221c841ad8097068e1fd44648bb70c7217a45f182550c11025e20582450be2025c5f14059957a1c64053866117ce01e46c980ff0dc20da45d785110006130c390835b108e202c3fa88c70f5a058c5db82450bd618e45f1860908a2016203fc0790e3219846c98369175e14441b6872106b601fc5f38abd12be1b0c16d81290f6613fc4208847101620943fa88c70ab2058c5db82450bde18e43038be280ff01e438c80a70cc2364c1b480ff0dc22ebc288836d06b6098c03f8457185a25b456581290f660b6c06a84ff08a221044238bd30fb21e643fa906f0c3e0be40f4816300620cbc0b5407f86d22ebc28880030986114402c807f0c3618643088bcd17a20954031407f88a20db4390835b0f4a1ecc460896f00fe2edc12a87e880f31c6405386611b260da400184c301fe1b84288872106b6098c5c78b8b08be114422b8b8900b22e64837861b172e01e412a8371012d029e1b48baf0a22000c261836d0e32098c053871906b611846c98e83123e399c017820f1cc2117c09484ff1082211c3ec87990fea20dc73c8163167a0b6c06a81e90d860be43d98825006215fa053c4610cdd025e30586090d5a0ae4435407f92c625ac393895c80f30d6c83e884b1739016685083a30979014e25e805181f20adc45f40399f1e02a2017cb1f1bfe2aca001c36906da04f426d871906b6098c17480031b6a36dc0178287052a0a3c7c18edf1efa00c423080391d06247c733820f05a6117c337869500a20a5c3c882f50fd639e2028c6190c2205aa01cc4db01fe00e4090811d055a00f41ff82e301d900e605082ad222d00be00182e906d20db409e84db0a7a3e1c01780ff1e860bec249836d04c600e4744805300a2025c05380ad1dbe3de414c81111efa0ed4793405180a20b12029c22d1f3901463e787d122ae1e8405881a51e4e04447bc403981fe016405582232352047c7be80a11a7e11cc755402f89b60da4001853d07060da41b6813d1f0e1c64230802f1d06247c337820f1f160db413180391ef2028408581111f3604547a18f270a4a01441828edf076a0a647be405180d6029c16287d314e500e60bc8052805f1c64230836906da04f4741820f1f0e1c8c38e871104c63a24055802f05363b7c8e0887a805f3e1c74480ab04463df2001c4db06da1c8c38c802f0aae000c028803901fe042c230807f00f2406480690131d3a061c8c28e83123e19bc77f820f028d01fe38c84db005e00e423080ff000601e40a6901880f31c6426d803908c203fc74c403980a2000c26d802f0a7a))) (q (ReplayFast.packedGroup 6 0x2572113c6f70dfa2f0a111c62b0aee096430341b986d2096c0d4410f821e0d620d2cb030a462baa0cfc5750aee34c20cac6bf07bd06466818d0b0b9a33da0c7c38321f220ea0b5c6730cdd04fe3388650805b04fc01683e6815b18d40568cc31251058e24d849d1eb50546043863721d1051e0a38c550c462a220a3c6210c3e296a08acd251512185c67840f98c42187c51a40b18e321c8405840dd84b206fa061d1e10d560cea04bc1fd047d01e62b49164805f13ac0614003805e000c38c80790cc2304203cc0970e3200bc03c40b185a602c433c4097805e362c08a8be70e4649040178d8b183604545f380970c3e051a04bcd8b005e0544616811517ce1c64391836d01ba025c131907d0252308c37d80f90d721c841ad8e431aba033c0b185d113a20b4c33c8639186218fc3c8416381ba00bc611855b04c641f407c86a9038207344e882d30806090a0a8c02f022a362c5f380dd18461c8c37d80f90d720d6c0a88c1b0b9a48ec90041518e4600bc08a8d8b24822f9a04bc09712dd045638c81150986118423b80f9005e000c1b6826320fa25bc094815102d6457442387990e82062402c4151805e098c83e80f906da25bc094847724b605448b5800306d23e1492e411581f200bc1b68263022a362c83e812912dd045638c866108be11dc35c835b20fa25bc481925b02a2221408a8163105220cc41e87990fbe13fc0ad874108c6145428c85f1031a067c2a641818c32238207ccd8b01f105fe37d86fd156905f635a8b5281f300bc56640b186da1c840ef80b11b9d03760178d8b159a000c017836d1b1603e4390835b04c61ae483e8c050dfa04a406e925b17ce117c0b5915d1082202c3ec882d08c612040e08bc10f5a161460d416b9e5a30c20a8c7ef0fe620b43cb880b110a1d0429f915c822b117c09486fd00560a5c29f823681bb00bc6c5826320fa03e46028129000630443908c3102a2045461480dd0ca630b430c861b18362f54079c4d501e503768fb80dd048a102c0b190b3058d0546131907d0dfa1ae41ad818f0f5a1e44122880b0c7e0b1c31c85f523ee30a20a3c2ff17a90456309861518362f542b3900a81f30db401784e112dd025e3b8895e80632cd430f8b2a805f00c41b6802f0dfa051c07c86e30d661c8c388835b065604546ae8e4307720bfc04b8e83123e2cd44a38b2b01c204a430f8175061e1eb40c7888b0f2e09140a98073053a0afc16986950bb219b208ac031022a0db401786fd01f21b8c359815102d6257c7338bdf00b2062411b86190c3e2f942298bc482d705440a3832b06da00bc37e80f90d661c641ad845f0996053414b882b10a2151c0c484df00b22cd430c861f1676114c413405989be03fc08e8059017e40120a8c147065e00bc37e80f90d660d6c66a8bfd17b62714265806909be46a40c481510c32187c60184531791054614b88d108b61132018c115005e1bf40a380f90e461c841ad832f248200c45ed89c5099646046e7879b18020ea45e48615062500c6391814724820cbc0018115005e0b6c37e80f90e420d6c1318151025200c20a8c36d0e42257c05a892b08be077c0be4031865e1b8c01887ef0fe620b43cb814d1246399c0a889c080630cbc2bd82db0dfa1b8c359834502c60dc40b5845f0996053414b8833105a1e64420815b0fbe054c2f8803108c505ae73389c106720b8c0bb4031806205aa08ac6e300060604880800317f61c8c9208bdd08be00bc0a3811518161b141b6896502520b6c37186b306b63d9c8f291810ab205fc60641818006302400181810c32187c6078453179506060a3802f01f2000c1b686fd0dc61acc80d8f6717f6259411b815189be01a40c491a8805f000c1b4802f172101fe1e28132805f0da40a386e304c6372401780ff00fe2e5482e819280ff098c1b486e306da051c07c81511716132c01780ff171e053440488a91b921c8472d8b9309be44cc03f8dce82a30da40a387230e220cac04b8b1e828f0da4559814700060db407c87230e220d6c26f8ac3158204a40c08097157a05344148833107a1e648ae81510a220624188847300b106060a38ac10252000c56186fd0dc603e4359872106b62a7c36482dd0302399c22f84cb029a0a5c414883d0fd61d440ad83470ab217b42058245032106063718147158204a437e86b306d21c8c1ad82ff24822aec562861f0e121fd473c866e829b132c442409788d6390c6ae88130772025c6988f8f037236320a3c36d127d041607f88b081f3000c1b68147029a03e40c08105127d060606786e3032a132c0c04105820a062490a80f8820b05340018147020a2b0c5608abd0252117c1138ace832b44cc7b341918c162b2207cc14701f22a7a0c3cf8f004615dc4844181a2663ec20bfc6fd20d220943f78841068e17c4281417d8b362f042ca83a912d2156436288ce828f03e41b6814701aa251c06a80cf065e44cc4954147828e053639180cf1c85051e07c80cf165a44cc89541158e3a1c443908cc31316159c7a341118ab22252082c36906da1c8c0678953156603547218b8a81f3033c001836d05f61b8c74180bd8332486205cc3c5001d02d64b284cb12bd02c690285e0815f0fbc67240ad815a164a053c24523ed025600f801b01d901fe3708e9708e60fd425e40538dc2014a02cc0ff023a46a401e80ec8007) (q (ReplayFast.packedGroup 6 0x101e3c384068a430ac415c8606880f148419f90c510760cfc3e7840702660ea441786e31c123ec47b38fbb0a5b146c5d5882b0619101e290833f05f61b8c229883b0a5a1f3c20380ad01be03ec0f1882f1f623d9c7dd8849071211745d683a91af611f40c490bc880f20bc4c3809d080e1b8c7048fb11ece36147dd80f1141a18547194407880e49547294851820247a2290c33f0c5a1484413c3c909d6209a290c83b0a421f3c417c82f10be1324435482f8996131c65385d713c51f3e19f859587ca4012296c33f0c5a166c2ca83cd1091148642883a9067e148405680fb08a620ec1f290050a5a488c1b486e30d6638247d8906b1b0a1bdc3e78615105e20a440487ad100a414c85f8ac7065e0d94495452d87520cfc17d8885019e21ec44b831d06e21b8c7048fb11ece14b47dd489785722362442c1991af521ee4c386e31c123ec48358f671b0a3eec30a80f11756146c6b188291ada414c5dc4851867e148405680fb0c5a1fa42c947cf9a2e2eac5f54521867e1f3c1e6884920761484428486b98fe175c4ee485f98da175c4ed485188061004427c19902451f3e19f83e5200a114c0998ead0dc638248358d850c2a1f3a424c7e901f609ea41dc33f0ace195a08dc0df0235195e36f86570416170a162c3f9007e2ca2002c005058920e607d8323007e1d963b28f25023d20ce73882a2904f0f042c986ab0ada0c2a3f4c6ad0fd11fbe2cd859507aa09ea3f4c69f23d11f8615b83208fbb48a401147d38c2a103474f454986ca03543f341198992132c63640d788ba146c06b852d0a92033c08c47d187723cea3c4cdef0b15177628d86f70c950cfe3c4833f0bba30542eb89c88f9f1bdc37186b31ece3144325431b86360d841b38a288bbb173c2ee89ca880f101c1b1835d1301119e87785c0880f26441af897e867f0cfc23384070cae13ac36f820b055a170c3d08570880f0cfc32b820b080d1f3635f90511fc1101e36f84068f570f643fc4179a2b62302078c6f70a361acc3c887ad10ae23448298835101205e40788d1a8ed70ea45d5446784161daa078c9f108ba2eac23384a5094e03c484992508ed71e2419f84570dc638243c4819d0dc63d9c7d8876b0f551ef64ed84c913b91eee12b829e8f631c8481643c788460f1c04290e88f57270c2ee8bee8f53142c245c7a7091612241de8d308f4f142c23690511a620f4424845718ae615c23d1c50d0d5622d424545718d5615c4698848a8b6f0a7c2db82a28f431c7c38b86788f3f2354247479d9f1e0c7a3c4c33f0f0f01a48fd478189a201a485c819923511dee1dc80228e7f0fbc29b8dfa8d63065c3e6466188ca1b7c35885230d5a1cfa19fc6610b9e176461086a9067e19823b5c45d0a36132436f873f0d5a0044191837101de475239fc6c30dbe42d42e183d90c72129441c8bb68e4f03fc0348201063a1c461568240830f1bfc0c346ed89ae01a40cb91a8833b03fc0c9c19307de1aac10590b4804b01a4171823f033a008c01284088507188c1414661983219842ef86a913911ac62918465063e0c8c1b880ef01ad12a61ec80ef09511aa61028069246e1b7c15682af080d0b8e171911e8ca3146c35986508d1f0d945624651861a19443d246738dee2062330c5d31829197e1028b568ca3197c855464f86d2456231fc71f091111c62388a848be318f4333437b86c20dd4891851702520dea267c4cf1cf517be1b38f648bdb145c42b45eb828a20da2f4c63d0a9917862b786f482e3143c0b845c78a12065c0b690f1023916de02281ea8b4f1434245846f1e71167e081811e854b0db415244af83fa008a023c50d152e1ed407384e7032e0f7c02384391a5212ba2bfc4c50f81099e2ad86d104cd15e61d884770cfe1a044658d1e8aa321946c0417186da021c788817108164002152c637010e0a922a6c7550c323114334438f881a0e3a2a5c07702a514fe26387568a5f1f7417c452b84b63e6402d45258c561c9228cc6fb20d914561de85a48a07082461b45018cfa1a1c3ab44f988ba1f9a270c6151131130683285c889731af431a8552896740cc7ef85a7204912be0b6877902d112ae1b6829e846b08d47b0449f86da021c31b82a688ef187c44d44738c3e156c84544618c2247ca226c4c717551116303809c887f128c7ba443b846a3d7a0dec55b0b9a161a025c04b037910a635a8dd0882b24dc1b28a0e86231ab435183110b8d0ffe1fc85c687fb18cc1e7850b1a290f9e1e484e9215a1c5438b84c087c31b6c86543df8a1a12421dbc69f0d4213a416443b58d7a1c0486c8db0873715b40d68594871f26e425585f687133144704438585620a7a0d2cae9034a2bca1bbcaed1c110d662ed89d0868f0da41a843458f021ec41db433f8dc61764147433b89c61414248430f876247e214bc6ed1f2108d611a84a3093a407a11ad021093e40ba01fc403046a06b41878297046a06b401f8d4d01f607ac13d91b686230ae491c430f88060c3c11a81ad052d0c3e2018235035a353415b90ef236d0c2e698848c85d311945ed42cb97f22fd45f88beb0c82475a162cbed098e2f72150c6c708290a6e15882a28533065c2848126852f00fc0f58567236d0a5626384cb13c50a3e60c8c2d0bba273a060c0c10cea07aa146c63501510a1e0608d3e84ab131c6264237887e39ba115cabb06ca) (ReplayFast.packedGroup 6 0x2eda137c02504de37947c983a90b062b245068b0508623ab435987ad10123e4c1dd83cd075240542b380250dc61b9c733866f1756147c46883b5157d10c63598aa1127a280c03b83670861160e0128d9b04de298c6f290150656070401289b7004a1b8c35986e71cce421c4c8426f9d5a160c137845313ce221401286e30ef62afc33786e70d6617744a4477b80d21b7423583ef2452204c0fc87930ef5252622b8ac28b070cac2c18025128d160e195802508a60d9435989b713ce1eb440387a511821b8c69d866f235a26fc50a80770192160c22b8ffb176d17d608b81ec8b0717d4216426f84de0094702426f929224fc4a48ac908a60094137889b0b060094229894915923ab452791ac8b07114c4a48ac90df22b142c180250d6646b44ad8a0684df2a845548a0306ce09bc553494993b6114c012832b1292252c4a78933039e0d8c52749db8656114c01289bf0dce035459c8b351aca2caa4dfca15039e2cd24dbc6f70df22e024c8c0d506ca1e2c2a487d91e11044e36e8112930b0d8c1b3893c821b0db408640f1838203c2058c63105a602c46e781df240a0a9a419c833053d260616981df231626124bfc63923ad065631b819492a729141b18aca926f1b8c34a492d89aa11ac2858515124734c4721421b8252086a20ac367147d0ed636e83b4867f105419f83671281244e343847c91b31f04189845d01aa2a92468ca0712262aca45acded19a9226e1958ac4910b009471b48278c5a209a3f3c3c901e11e7601d8172877f0efc91545d796f238ac10544e385621e72247c6ad23d1101e1e48406872b18fc1ca8488867f0d8c20a403f86ca489a012c8b5004a00fc19f85d70231101e271833d0c7e0e56236846f04150c8e8cb8d1a82330f2403484eb13ca15ac23690a481e3165c2cd86ab0ad615b438f8d31091d009601288b51136101c56580258646174c01f833f004a0fdc5f040258646174c2eb803f067e00941b180f10ad2479408c8a4081e3174c01f833f07ee261c5f884c708ba37544618fcd0c6a077c0bb892101f643ec60f8371099a3092012c3230ba6175c01f80f1004a261c1ca86f70df6332a1cac33f02660ea4313856923ca174c1e286e70fce23641ca47e78c3a186c52a439594d618746f68ca08233189c2b481330dfe1af436f820516520e545bc80a881e30c8c2e988b5184a0c8c2e988b51106175c01f80f111a2131c22e85d300d213c422888850a921f9c4b480cf032e048a078c323116a174c2eb80f10232131c65340f18bae0c8c45a89870ba6234417d8923110a03c46054923807e261c2e9888311a20cfc319879b11322362468c5d317e10fde84a86df040a0aec8f34323867e0c8c01f856923ca101c7008be50dce0c8c2eb8407185e0cfc09983a9007e15a48f284071b5a0f141fb86f70ad2479431388d910732f4c3118a4487ef29bc62086231bda328a012c33f026600fc6a581e10c4e3e5437f86bd0dbe081459483f7072a3e3c0124323880e0c8c1b1836511a220e45f248d1807e101c19f806909e229144b68635032e046c0bb48398646101c2eb8dad007e0cfc6388c2f107218d48f2817700d203ec8778c0f17ea0dc406b4323880e22d42eb832317ca101c4688909898e2fd2468c8d1080e1144471c8d5184d23464718407164636b45fa8c2708ba157c46848e3880e308246cc45d098e23443e085591bc50c8e2038be5080e175c63888b5007e0cfc1918b231b5a32ec6808d0708ba157c4688a9b0c2a1e6c63348d18d663d02191c03f080e175c6388dad067e0bec034832311a2183c52b817701f623648f2837121dd236646a8cb301ae337a46ac61517a523465fa80f1181d0c8e01f833f0c660f147ca89d902ee48ac07d869f04020c8a45ac03f067e425415d803f067e1b7c10291e691630b7c85f489b8ba62b1a44cc6110c3a2a2a43dc87b15f92216308861b18b1220e37b86f919f921ee56a8af51aa22c42424cad91592103457c483986c60d7420a809d14611f3e2b486271a9604cc3e78f95169216e22ebc727007d16460348201047d082e0f081d9004502a65e08f9503c2008a01fc33f0bae02a41058591247a0f24271833d0c7e0264357846d13ca00fc08383228b230cfc2eb85910151198631390588b23159c282839307920cf407486af10f641421f6d0510d49082e2829241067d02a605485df080e2b2c19780a883cb13344ff87308153101c4248885067e02a431a90dd0ace082c7c781e484172214024833f015216441f685d709e210241ec819d022e048c077819704161b9c3718fb11c123eec3308883125a03544cc40a9910a175c278833f13160eec0268f8f0ace1b7c35e889901521b9c41c489993160eec0268f8f0ace079643d81e49023068c1fa8810910b0cfc028cbc10e1a159c0d186bd02620eec7f08f8f10f624a407d805090f71b7c104850310d70aec18f47ef820e22fa2ebc4070fde175c435463f8b2e166c355863e90d7101c3f78849939e174c4e547bd83c621242c9479d85560a7a2ebc5df0bae308214ac2950f790fb62b385970dbe019c01f8b290b860fb415d879c862b0c5408f47ef867e101c3cfcde508b1101e22b84068d4b34c489b43d5802e0f543f783c10d7a164c35586a50d3e1e7a42fc0e3239120ee2688748905f0b4c0ef89208f9f1af437f85691e89)))) (q (q (ReplayFast.packedGroup 6 0x22ee6c0909d0752216c41f89b91175242607386c9002a1ba4450883f09d60f7c1d48fa711772c5c8628bcd18122fbc45d8bfc8f5f1b743d742dd85b20b722a5c2572251127e24f82a90549038e07580e304f5105620a8967147e152c5e648d59eba491c0e58a0680bb2afc55d805d157921be437849e9133141492048839eee2cfa43dc61111a911362268ac685bb0b7455948718c76199a3fcc6130ff1212630a8b4a8ff339f42ae8fa703820ea42fe454d8c7615323ead05104ae2c821cac3951d5900fe35c803e8d63139c3584579899615e23e5c4c92151140e2b98502837b18640de452b86d214aa1dfc56b077d19ee35c8f1484f31be413c434f899621c21a4c6f70fa905061a4834e825719ec0954139828204e23d9c62b24411eae35c8ee48f4722d4611479f8c463fca3bdc363142917f615285fd1e21194639d8fda8bbf30345f185a917e5068631881a08acb0b3415345639ace1884930454992122f92174c2e917b1080e10182408a7700140bd4529a0a244da25bc99306c6260a226c35d17290ffe0bb87150a76155a1f1cfcd158d0f560ff823b055206fa1dace8715790e5604e9268870b084c84e87a30d420ffa0d2c1ff0349049e073850d024d0dfe1ad8ea2803309141ab4015804a24dc2e988b5004a1b8c7418019070a0dfc00a4019926e174c01288b500321e7c1c243878c7a346a1bfc113001a379401284f1032e01a419f80df02ee449c4cf433f80d2065c3e5430599ea173c680426588ca148c3d9424d89a212da0e8c9f11756033c1d4811f081203bc3d541a584ae06fa098c1e10261068e55f84c715790346278837e80af103466a4015870a00541e2922b0ad618cc51580570a160f5404490e880af0e1400a898f038200642288de51456009402b85d31132220c563832b129a1acc5a8877b1321015e0e08b231596158c4a8805706561acc5b88b550996264202bc6171f410056515801914ae0e1400a80571d5a174c87583c90d661e44829883d01a20cac56481a309a2044c73d887a8347177c0d181a5080e265c4ce85231331068e86f8add15e2472c57d40d18ba60f2401280d109a2044c73d8b6516da2ddc5a38d5116f503462ef802501a2101c4d289a7134626ac62e89b081a3009487580d117022dbc5ae810989921942068c02501a22d8c5b98b4f11762daa068c0250bbe174c1e4863d21be0ed408490590e3e13ac1ca405780320e1400a90eb1456295c359833f00ae283c56c89411092074202bc3c90d7a015c268846b21ae026431f90891351015e00c8b23004a015c00c8025080e26b202bc32b14c500565158ead126e174c1c281a3002a044c56340159456006452b89370346009454f8acf127e2af4564802521ee2c142e986b30f22414c26687fb0c7a093486f82fd060a2afc35987ad10121e4441a845d089a27c429487f920d200dc0688057070e0f8c2b2801483470cac00c83850346044c4c289370ba628ac52b8025136e25345bb8b7b0d661e343aa85d3004a18f433586e70d661e4482990df0a221fec26b86e31cce26442a4845b0d16393c2fc8265143d068e1958025126e28ac00c8a57070a251c01289b703452a5e06a89f08347174c01286e703462cb2539c4cb098e2baa4c2c01908b123664c2893283471acc3d6880911b203544c883a913e207040d18b5a926f009400c893694df0ea44594a638d662dc45c28b5f20fe2dc42648b5e94ab0f248a44a31958e0d944b44a2b804a38dc1c281df22924814166918b053928a63b6823e82270fbc2b38113057238ba442c123017604823d8c68f12cd0e1600c80250dc61a542ec827480330064442426f89a20e82136c3c91fad006613680250e1609bc169826d00320e140ee81d70f621c8c45b47b184de18c4169845310660ac48644385857208ea00cc26f08a60b4c13686310f421ec41c2801903ba22da2e2c5c51ae2170c1fa8da293e70f2c0248490916f41443edc8b709d61f6c69849e785a627ca136c45304d92606024816884db221413789e706da2604373826f13ce0db431882d3004a0e140e0826c93ff0b4c121418586da02040c249f38c6203624f3c26f110a02c44f34385870a08ea4f3c9e708a61b9c0e0802504db1b8c13a8e67235a33041368cd493cf09bc44289e385a624824eec3850479006600c81d722bd25265fc84c717d1234612982a284df09bc0128e1090bf18b4286916507920f54355885f04f5042608485171b5509be46886bd129218b48a2926908a62ef4012826f13b71acc45a8cc119aa1f4c8d6488f88be223a4dfc05d17e1107e20f92770811252622b894891a309bc4684415882a259a468c02511a126a623583a106160fac2048421020e2eec1d3494f8df22d842658ce2929732442658cdc92931b8c012866f1d5a114c37b86e304de00943599087220222d43d288c119823cfc28b8cd491a309d42e788b5966e0cac563477b96da132c5a8430f87be45cc2d3426f861e09bc01288850e1701a485c80e709d622bc2c1c46f0b3d0c3e22b86e708a60c3c7c983a90dc6009473390870cde44048d68cd5116a11d42068d72861f114c442826f13ce1b8c04e8bbd004a1acc73382750cde44048d6830f24aa160c4688d72861f0ec4034870b06260c3c0c480cf00e6486487e4583a4aa3434501443189d6213a1dac9b11352) (q (ReplayFast.packedGroup 6 0x1a542278a14884b0f3c2858767072a039c788906308491696018805d0dc644042d284c90f09169613a86130062017437c80150f6205f40bd83a90d8e169459747b18062017400a85fd11421ba4363878585fe2cba2fec87710b61c1c59a83950aba26e466483a9038217f43b34031802a1e1401886f90dc6440474191ad1cce185410c834f0d8a0ea445a88b321ed00c63c2803100ba0054371839510f63a0c8d6800d0f6222d444688a313d521ee59984cb16591fe61158a9f007e251a3c2c78500ba00c400a86f90d6646b430a87ad0f1a201c3aa87b1218a251c66a840d085a01dc50a47b18dc63a0c227800d0d2a21c445a4785806201748628767953e0d944a3470b8dc61c2c741403180ba1be400a86b316662cac0188b35153e1d9c4a3836502fa1eb43c6832f0752202c40289a1166210342fb904f165e22cc4414767966615e459690b9165e43dc26488ba8bd3216c41585878b0e1a2c240405d80ba33020a7c4c70aa102f622e824e80bb02f402e80150ece17a43c284511d5a0f4c37c86c9029e03cc1ea817a8f0b02f4228805d21721d9c2f483d30df21b2400a86e3072a440410c8e668bd302f42f48263084e1b8c195894c8bd302f431b805d00061d9c37c86c9002a1b8c359832b0d2a226c2ae866f0bd218f4462873105fa1e1417f8e6708be2b022d2c4d508d616923b3c4530179053e75682ff029d113e4178e82889b370c560414f8df21b2437187f9220102f60a780bd0ece295c00a86e31c221a5431e8ead0df21b8c35988750d2902f6371805d0df2113405e841f8cde044c4ed40bd80ba02f40a78767089a1b8c26d8015089e31ac4a9863d1d06335420680690226107c32d9042889b1d9c02e90b9029e0054226844f076a31ac13e89530c7a0ec4589838f14751d9e22b80bc829f053c05e805d002a1d9c37c86c90dc61acc089845710f60cac3d28acb158e3a0c433855f0c7616cc0ef80690a8f07c411f444d9cb21be4359832b0f162af455d8ac5103a485a0a7c87f029e017405e822b089a1ec431a854700061b8c1958e83156605dc0ef806905ce28a2226c01508ae113243fc0bd00ba1d9c3bcc635032e1b8c741921901be05da3b3c6e31bfa02f40a7801508ae226c226c6e31cce19bc66a8695076218f41c7414f829e02f402e84cf075200541e4817d1135053e05e805d099e0ea428290b90d7e005411585471b7a053c1e487b083f33704565414f86562acc3288acb00af015c4ac40bd817a11347568c490df21acc195878d0ffe312449f8abb140e01dc560840d085902f60a783d5017a017400a86e306563a0c8d68069245207e444d863502ed07e6741817d15820ea420688b31ada282a05ec44d029e0b742658d7900ba1b8c1958e8300d248a405e8547156611ac409800312821f6c011848707d607e22a3c35d1af9113602e90b907aa053a00cc2d700310f5637191010996399a0a7c14f18921b2400a83950df205ea0a7c6f90d920054371814f08990b766c78ac2829f1b2400a86e905ba01740a781131462137c11588a70eaa005471b81df01623f4c178887115950b7637c86c9002a1b8c37488a105ba0f5435987a4889b05ec1eac6151bf90b7636480150dd2227c0a7805d0df21acc1ea854705ba1d9c22f87510abe044c22647679c1e2b022a3c05d029e1b8c7419149079a0eec66190a287ab42e4702404f80ce013a0a7c015029e0f5223bcd790aa208aa1eac6c90dc6440444d8e6708ee46b20a7c6c9002a053c35986e912a222820a7c05d21721b2400a86e304561ba445088a9102e20341959101130a335449f8acb081a151c0a7829083a329cc56f84c915c505260738369128234c202ec149002a017471b86c90dc60cac7338abf098e1ba4450889f105620d4278806903a1017671b8149080e0172174c633079e47848a687a681a721fc174405d82920054371805d0656226c7338abf08ba131c3b3877880bb226c195805d0dc63a0c0a48505002a01a44cb80e9131e22dc7568a0713321b8c741850509ce122422b86ab0d5e1a5406988f3116a07041ea499789ce160c69b498f8aba184c195805d0292141427386f9002a263c4cb8999875205f24cbc0e9116e1b24359848908b641a416e899186d225024c7c0e90a0a22dc49f835b06c2250455943018df215742c383010ea1254637c87a5244e395a0a4c05d0d920054371832b220224fc4a886e91142261434a832b157e1b2437488a1107e22a440686f90c2205ec0a48cd4930b1b8c7418069065624fc00a86b3130a226c22980b1235a0e54913498590b61be466485ef038227fc50349519d362b0a4a0c2e504ae08c611890988f77008416981750c620da43dd405d865601743648015157e05a63718e8302d21c2c0678e67098e11743ab477988a237f2023c36b008d05a6284819709e20474326816d02d211443bc8017020524260e0886e80bb0174371910080bb0cac48486f90d920054371805d1282399c10c86170c2a25367418dfd0f36281a4a0c6f90d921b8c3fcce670432184c44d405d8d92242400280150dd22284415832b0dc6399c02e8395157e2eac1d491491d0501763648909000a005437488a110ee017444d87f90729017648486c9000a005437488a110560cac02e889a926f2f1c4328bd89213039c48484c3042611bc82580690b3d) (ReplayFast.packedGroup 6 0x32422efc0030c6a2c9439885de93572bac16f900483cb230443381e491c7238c30d861117a125ae33e83a9229119f6359891311421ba433e9152922720ac48948b196722caa400c35b0ba50c9e86d83268e63000c27190db0021177e737809e8ba71c1c6c18dbd1afe22c4518447d82f61ba437c88a1159220ac4b591ff0bbd044e6a58ead15d61acc398847d14ae26ac26181130ba61e343c8880120a60014579889b03c926ae5798d4b08fa295c756889b06ed11f66a58aeb15e640ec7eb90b10ad60ea41e689ab130e11f459c8023124203ec15690ee88fb3ab437488a1105628340bd868708fa2d82506cad7141a2eac3b0896093571ab4802473193561cc444d8b388e6326ac5798aeb1d5a352c22b8a570dca13c435990eb113617fe3c687911002414c0f2c6e31c1236142ff837103ca1cc41978b0c8bff3ccc88b81f10a2217fc86f8c209357352c22b8a571d5a2bcc4d54b49857e24824d5d0eb13550dde3718376968f0cbc5034b399f62131c7dd4b2b8dc63ec47dd8e091b3e2eaa071c6ab01c6472255ccac91426031455c4b298c7a21ca57bc50d002e03ac79c49e18d662bb43d6817b10121a0423e89e115cd2b6615891e305660042242c46b09aa1b8407f8748821b43e42868f3b20a2008c242810c941f097c7f64817914e1d54450881715ed28265048a0f0c462b62591c3a91fad2c461b2836312652bf6275830a95f7102c1924a518c3618745284a098c361874504494b8d0e11f44a5421f86d2096c10f491392261e9257bd04d0cce102c57b4af9a1420c9257bc6390649200e104880315eb0acc7984af39a960052575cd4b00612ba685085b8808b3ce4022895295c7096410f4ab5956a27423dbc6c70f6d2b7e2ed897c956b2ad46164ad598aa33142068cf095372f54614840d1809299e4ef8c890bb63262525ca4b1876188c5334a4b8c3a186c52543b3824a0eca41cca73107127be723918693ab2a6c4ea89ee931310344c44ab58582291a4eac61b13a9018e122840b00c52a9e1ac8c2c954326ec5df85db176521ce359887294b7296c6274473876211ca54dc61f13a92a1e597916d163d0e6e65a8ce1098a3252106c62707360832539c61d0c3628d21ccc27b0731296e2628c42945b1bec37e8a2c93ff27fc52d861b1531298e64283b1189d0546287815094b325bc1b08b9a94a734843098d868463096c1184a2194421e2a31fc3c90c7d28ae79f8c28910f1ad44434a29895e3632511ccaf191e131466d4a1f8b161d342ad8cfa93ff188c30e8c6493b7008c14980bb097526de87290e893631b7c1028e8e882b1954303412b8e121e645c9812b082926b600b8101820200e24d5c17b15da1b1461249a98ab616ca4d3c6211445269630f87089347194c4cfc56f18dd267637b86fb19ad224e4498a4693331ad4434498f876237c409a498584ca3012407c2ad101d2536166823c8e171c2c54c8619151110ce4a68a4687af0e5c21983d692a7023479c494d86be2e6a462c94d1b7636fa43fc5a30b423f623e0c3030ac111e643f88c519e50c4e3c683130f821ff423c495180d20abc8fe494f97f22cbc1ba8b8c929b326c6d28c968bcf1bdc2f3494b8dee1bec63e49418df6301a462c6190c3e319245dc6190c3e2f4a44dc0690487090c155823e860b37b466b4191860a0642449c36712dd220e3108619148921fe30d861918a921ee1f782af1c5d21266818cdb0a3632ba3fcc6ff11251ec635a8e288f370aa415882408f0b338428d8cb48ba71bdc4a74305860a174c2ec8cec8ef7106c138477989a20ee41f584088ecf372c67b470d8e1a187430d861914a51c363868a870c46314a386c61f0c422962385c61d0c4233ca10ecca5043a350c2898cbc8ceb106c03145cb8dba29942e5464586ce01dc7e545b18dfe15bc238cdaf08e2008a2d2ca910b71151e0e58282889f159c33a870d0b25110629a9044884b142c220441f80be181a132c36104c90f5631e863b196109fe03b827e82d3157c3228f3f093616c20aacbdf098e2fba095c96702522ff2089c6c50d86252a079c12b02f5017636384c902f500c602e80311671015e0c48154806300c4228816900ba03cc2d280570df21b8c20f40f380ba0f540b480570062005438584510d66109407988670ece1b8c0898e830d2a113c45a81df00d21b942af863b0a8e16ca385c03102d21de402b43d588ae00c20b4c03108a20f5401886f900ba005437181690ece1c2c5978e670d8e131c0bd470b80ba18545954169965e1b1c0b445a58ef62a7a212c61110910f563718e830062101c02bc3d50dc6399c018801500ae11448d6405784ea1b8c1d8866f08ae015c34a43d58062017400a83d5235a114401843d584ea1c2c3b384e70dc61acc0be83a9099e13ec597845b19aa41bc291866e81e71be43fc87a4806300c402e86f9002a1b8c079842522020f5473385a5089e1e1430b8a148f0b05ec1a786c5075222d42fec5672455113e3718e830df2113c0068695116a18447f145a58dc63a0c018879b07291096079805d0df20054371827522023a0c7338613084a05f410c83a90d8a1b1c45a88b3165d109637180f31cce0f5474182750062017400a85fd11421ba44f586810d8e22d457b8a6f165d03ce018805d0df2005437185a501e610948808b2f0d8e13240bd86170c22))) (q (ReplayFast.packedGroup 6 0x1bdc30f86b30f1620743ec8547065e23144c14547927e281c5658547132524d630f802d004a2bb426186c30d66177c12885b48ea300b44c781930c3e00b40128aed09861b0c37b86b304a216d45f88b9512d209945ff45b58dee1e2c40e87910a0a156c43485bb0752122422d875105da24fc5598ac104ca2afa128c251099d064e30f802d004a2bb437b86b30b6a2ce47d880ff08e6064c2ef45b58b6a00b44c7862b0c3e009457684c30ef623a680286af0d5a2ba48ec477b8dee1acc30f87a51116115c3bd87b397c240745f2477b8dee187c359878b105a11cc4df45b58dee187c359878b103a00b4012804f0b6a3ec41d8908d1eba491c4748a068b6b00b401285b5131e19ee37b86b30cf628dc2398a408cf71bdc30f86b30f161f6436481cf0cf63ef43d846c9957a11cc563467b8dee035433d8be08b6b1bdc30f86b30f162074012895f127e24d41d88bb488970b7c3d98333002e04ea13fcabf15821f2c561402d806200b475684af1afd00b6016820f1c6d00b671b80310dc61acc6fe861f005a17642e78695116a3d5c122866f0dee1c243e4827f0656251c4908a6905a6285213fc0311eae091449f8921057e0b4c13f8a06805b1b8c6fe861f00621acc016832b0d921a542da84af08962c7a2dac6e31bfa0cac3648695128e187c50a85b5011e2812364c94712420b4c047877b142900b63718dfd005a1b22225c6fd08951b2637186950c3e267c2dac6b308972d2423d402d8dc6265c8808dfd0af2399c2758069153e1b2449f861f00621acc49082d3011e08fc50381f100ee3c6c6b78e7f09921e9452e886713461e8c2ad88690b6a16cc225802c94f72e442578a3c94d301dc3e1499788ae1b8c4cb866e933f1bec56049978dc6267c282869514d222d40348b5903fe1f6c235846d1a62265a534c61913c1267e37186950c3217646fe8e670cfa131c4cf8a5da41a2afa4cfc99f0df633524cfc6190bb200c43598473116a24844cf82bf0c7221ca52bc6f70f1527562ad881d104637cc2dd45158a2a0cbc4ea4a0d8a22179a4a2c6250566105249dc94506ca0d8c49d4945928a0d9c5094a05839e317a4f0c6b30dee27663d289ab911640722b9c55b08e603542b9413589960ec409a89650d16490a4c7c20516b119f61d8867c92d71efc57681cf00a1165e5818ae70af22b7228ac5970a29255606a91a08a8f0b042a348e39b96126c4aa48c5839e2ed43d883a90d1a3d2c19d477b839e01dc77545759cd605ea2b9c687131d1456583861b15a512b62bb84ac834b15cc0d243e78aea1dea1dbc46d0a29035e1db83e681831b3406b40bf817e03021c4c3891ecd0e1627583848fa71be43e9483b88d620ea03ac6fb00e92176366885c84a30944672467b8b9e19ea1e3c01b078d099e35a82668543184c15041a585ca0692458d06b17a917fe17089d88b2f187c7164591848a1f0a2b2c465140912be3d9801700360af4356834f82760cca15ec41d00b5081e23586e101fe339440991e907d63e3a028ca8314ba15e4534404f95d6014402740b199d60abc84a404f809e02c410380e30b2d081e1e4804f809e081c575889b16721b8407f848f0b2d013e10380b115d60af431a836d009d0af6575859115d61b8c57982071fae003c47180b1057a38249348aec857b1b8c47182df06d6382436189b511620dda103c4af0162081c1b6863515d60eec1e682bd09c60d3c59c44af95d602c410382bd079a0eec1b6863507522bcc25742bd86da18d403491e30d561ab42b2817714f60af2257c4e316560d3e7c78d8c840f0ea40588af31a96421c1038395013a2ef444d83278dc63ec41a78f66840f23141e683bb1a960c9c1038bbd24d21b9426180b1210e2bac5798197095e17fc59c44af80d2046c257823e8bff1acc37685fe840f0c9c0588aeb0a12065c0668929040e2ce44a5c069012d0c9e058832724d2352c5de908707522bac579894b130e05ea4a5c6ed13c10c9e6a58aeb01620dac28483cd210e0ea45798197019a24a41038987011a036c0678326840f081c84148c59a96421c1d480b115d61af43169145177a49a422b88c520761ab48028004918b2bcc576817b0cfa4502241c0ef0f6d0c9e37488a11056252c24183b502f5027e16989dc809f138c04f869f0d5a0db431a804f04f603ec193404f8102039402740cd86d60b7c09b80df01f6415c06648b1913e414c45088771ae642fc1f148018c7245ba3f3c4d50c7d1cc67dd84c91ecd174e37483771142227c1ad887720a6174a058c7e70161177e4e5832f158d0dde0bd8aed0df230aa185c46b09aa0c2a06ec1fd01b907960fe84ac822715a43138a910c1503667858aca8163352c05888e303ca261c0898aeb15e61acc1bb8b3923c6156406c835b06d22ef43d2886700d2248411f82bf03e2177c26388c510e616cc64640d9822607945798aeb1a96261c05888e306ee2ce48f1855922920f3431a86b3243e036412282bf0e62131c6bc88c516c209e44398c928e631cc42ef8d8314622fd46de863b1aaa17e2398c6f70df232da2efc94917ea2ca45f943778dd2228444f887720a620041bb817b12d62d82058c113016207945798b231161079608980031a962bac57986b3135635fc5de85df11c61e94450873109861b940f2863522920f3456c921e8e630ddc57689eb12d6) (q (ReplayFast.packedGroup 6 0x397c01f80150bb2173c373805706ca1a5445a8457134619bc8808a5d0d66177202bc03f0b9e176400a8e5f0c3e00b40e086e30d662a7c5658ac708ae268c7ab8acf22022afc12286f70192281c0ab8d7f10ba2aca01fc6e30cde397c30f802d03821b8c35986f71c6e00fc1b287bf211a1ec43c584c307520ec4346855b0fb2399c45a82f900d222cc0678583091900fe01681c11c6e00c437f86f70c3e1b8c54f805b026a4404034805d1d1607740eb90510fb6335402b88b5007e09fa02bc5bb10b2414c02b91d703f218e416987a080bb38dc05a908d0f620ea42ad88b31169016e54f802d038238dc01886e300ba3a2c6bf81dd03ae061c73384e70a5241440cf80e109f6404402d41879afe00c430f83b10b1a216422b905303f2015c45a81558cb245d202ec0310dee187c0e086e30f721efc84687b11182130c1d483b10ab2399c28284fb099e2b044f9846d20a22afc20e81af117240aa02bc7c11b2100fe35f846b0ef248a436e90891026008a016c04f005a2f340c3803f005a013c0aa8057004a259c5f78c090d1e11cc02e4155805a013c4b38ac50d1e015c19789c9007e013c016818702aa3072239c6fb17f9055601286f715da130c0aa898f0ea201a460a845707960ee460c83ed0c8248740fe9168830f015c3118615007e00b4027818708e6307416f8025005a013c5f78c17147e30240b284c90a3617ea239c18700ae009401f802d009e259c5f78c0917261b1c26486e91142112e41f916d17f90b7620582450c15061e30d802d009e115c60c4057809e00b413a403f807e11ac027802d158a015c0188ce5065e2724899881307d603847c78a28825707f46c64057809e00b4562803f04ea0cbc4e48ce508d644cc40983eb01c2061a01fc04f005a2b144b3868f007e305c19789c900621acc4c78c1517fa1f4c60e403f809e00b401f8275183a1bdc02b844b147d015e56289670d1e2f7c35986230e121e6402b8058807f013c0168ac512ce1a3c5ef80d517261bf413a832f004a272401f812b0c560b7493380f30c36279c60c42dd89b623a2095c04f005a2e4c37e896717be2b1406a868f0d6628fc311812a807f000c1b7402d807e00b41154207845e484a016c02d007e35fc7568025040e0c9c257847305ba36f426484bf8a363db2239cdbd004a053c6bc86bf1d5a35fc282865103f2360c2ae863d089a0cd62918564829f1b1c0a74327957e0d944b04207807e00b4012832705ba15e41038d78864f00fc6bf8ead005a00942258d831b7a135c226840d064e35e435f8505099e19441d4895903f10c9e20683b1066a0e3c25f85110c721ebc5184309978e2f5c8d08bc482d313044f5403f82d200b401f906b131e261c184802512ba2f2c55d8bc7179e13244f588a110562a5c5e284eb064e2f4c30c817b0df62f22193c92105a63f4c0e78a3482d30c2401f906b02d200b2184c03f20d600b4012898f08ae08a63598bd7179e2f4c37b86190c8221d20f2c95d178a2aec5e380d301aa14fa0bec95d178a2aec5e3895517ad02be17687b0807f00fc057817d03ca304c2648bf883cb00b4057817d0c3e07944a0802500ba2fe20f2c02d004a187c3df803f02fa2b0c5f681cf0d8e05ec37e86f914f630320bec0af0dc63824016803f02d306640824135958615e455e40af807e187c01680250dc61bdc05780b5026a395402e8fba826b00b44c7861f0d661bdc3c5881d0f4a00b4012813500ba2fc42dd89ab039e2fd44f18a38826b00fc30f802d004a2bb435986f70f1620743d288c110ce1b0c4b28bed181605a42dd8c0d039e29ec1328bfa816b2b0c02e8abe815f1acc30f86f70f4a219c016802515da130c01f80ff015e11ac672830907b2144442583711e6607c468c8781115a177a057c6f7007e187c0168025015e3ec41d88326815f00fc016861f004a2bb405a86b30dee1e2c416881d0f4a222c26182290d9219ec09a800313ce1eca01fc02d015e05f401286e30d6638244b8898f159e187c22b8c25185e0794615803f111621c20f2cc2509ce1d441d483cb077221a47c783ed0dfa15dc0f28b9c82fb05f405786e31c1105f6057802d004a1acc0be898f0327187c012898703262af45f0855b08ae2f940698bdb0df61ec417681808327187c359867d098e2afc4b0857317e105f64a084db17d211cc1148c2482930ec424040af8326141405786c30dee187c01680250dc61acc57687a50f161e44261888b103a05246c288f3060237e41768457159505260168193015e151c4c7802508ae1bdc30f86b30f1620743ec8aed098614140be83a909120cec23681490b6a231452089e1148916d65038ac916262b2a0bec17d10d2307a2a3c02d131e00b401280af0326187c2a384570dee1acc3d288c115da130c36185b517e2308460f8da717fd151e0128250832700b430f80af004a1bdc359878b103a064c3718fb1242e36120c9c02d131e00b4012861f0ef6009457684c301fe401408280a1233d02be4958193005a02bc225802508ae151a495c02d032602bc225898f0dee187c359878b103a009457684c30ea20ea44348ac7176a290219cc38106711d46034850509120cec35086af08da34c40fe8239055a0c7a057c1930dee187c01686b30ea224d40578fbb12be0cbc49589b304ca27124afc6f7127e2acc1328ac08a8f) (ReplayFast.packedGroup 6 0x65c84e80e70d6204741e585c70a520e1418b824f84ae47720a6c6df00ba27cc0f58f8f0a0608244354111846200947dd86c70dc63d9c26486e9113e20d402c8111064e093c24f814c864f142c27590cf0ae2116c3d38209117e12a485a4111846200947dd86c70dc63d9c26486e91142216c02c85970a2a0444016423180b208ae36f820505c638ac0ba898e82ff1614033c8f30ac101660fc857b00b205fc26d834f01fe08ac029c1972352019c029422b88a200b20bfc05908ae07e47dd805902fe114402c80250dc622c40a78fb1213a100c35841f980d208040e8c2cd048105fe0bf805908a213c47dd80250dc615ec458802d1176053c0e0805d1f6214144f988b7035a382437b81d10752177c54981f92119074619e833b0fde27920bfc05908a200b40ee81d700b208ac05ac505116d016602c8025016a42e40e885970af605fc26f834e82ff18dc15282b302fd074605a850100b105fe00184e31e6501660bf80b503a20bfc0cc805883a300942bd8597005a13541a7417f816a12140be80b503ba125a0bec48b0556248205ac6e3016a3d9c7dd84c9004a12fc704411181ba361471c89b881bb18ac28680e706da427445783cb07721aac237905102222b8a05ac787016902f62dd8bcf0aa22f8205ac0dd06da02d40028987004a1ba445088a710b620fc3aa817d010e02f430c849508220ea443781c10eba1624345817f1cfa307a0bfcf11083605d406f817117fd05f645d81d10ae5037606e80b5004a114c23b861f02f9037605a8005130e009435a86e91142229c42d882b04621234193817f05be0da406e863708fa28c40fc854d1b0503760b280dd06e228c40fc8de11b7905fe00280250dd22284415848d02fd08c645d8476816b02d458b82308a4b1bfc292453f81022bda06ec4c10f4902d603491fb01ba00b40ee81d720a20704275853f01690d3e07f805d022e00e20a6c34f028a00943718fbb1ece3ec436386e9114220ac4f8848d1c122bb428d8d2d03f20bcc885814d15910d3e0a280250dc63eec7b38fb11afe1b1c37488a1105612340bf8d2a85430dc4798424f800a1b8c0e080250af6353c7dd8f671f621b1c150845d0dd23614450882b069e0db4043824e869f009424687bf1afe0b7c1a74515804a14542cbc6e311623d9c2bc8fb08a2b1b8c0e080250af601747dd8f670a2a1b1c15084c90f7e3614374856f1142216c15e858d1c7235fa2c2c8bb0f7d160e102905b1e620b843524501a266039424bc4df01fe014e01c83eb00a502f66078be5017a2fd224ac8a70eaa228442d8be10b062f92176c6b517c214045ec855b05da161444a8495092e16f22c2c8671182238a2c1c9090b7515ce4c38025000a2af42b2c5511575158e37d8ad08a032f845498bd8845305ec3df82f50a0107464c38025000a1ba4450882b126e07440a789f105e608a20e8cbe117d207445f2448b80d2122c79982ad0471123630c848d159505fe6bf80050dd22284415817b0dfa05fc17a8b8d172216a45c5448d92da2fd454b8be4864f16ec51887be845700941158193045108ae1158d79029e0c9a245c6e122660b8c69f4477805a07044c3800508ee1efa144c7d1233508c61b68069213a13ac45783cb07721aac357846f1e7605d40fe81bf04721f543b4848a81bb18dc28583c300d213ac0178489076e038435586af0f4e05d40fe80dd04720a2487440b5898200b40e08025045223cc30f87bf211a15841d48025091a12240678723016a0b7c118456197e6132460640b58d6a2ebc3d8878b0d1a1f6417c80b48a8f01a4358453f9b7a07e45188a93064d135e1d4908d09831bdc4a0448b89d6039c2d3447384ba3d5a20fc13721310e8e20d802285fb1e2c7df87b080a301442cb836312d50a562b7865918dd07464da88a70eaa40720c3c13701be05b20a0c6590281020e0728082828b0a5419781d08283097437a41118c560af479c828b0746182a02ec0211c0d015e02e8ba8802b015c2ec80150dc6114c34a40579c22005401886290dc61ad466a848b2202145c02b832b127e061c0888e67083e1bdc4da8d2d0ea6228431c83710bde193c50341118a2e1b0c37b84cb1b66117c4da8d2d0ea6102c450863905fa0444302405799aa1b8c24591010a2e00c400a857b00ae051420f8d2d0ea6050431c83710c9e11ca0a0c57b002a1b8c245910100ae051428586bf19aa145c01886f7136a1d4c45083710282251c2f78a14828b335428b8d7f028a107e26482ff14b9051601886c30dee26d4696875302f6228431c8563107e088c496814480af3354371848b2202145c0188e67099636cc4da87530816015c1b8852b083d122e2288014815f02bc470405791522034450883f10561bdc02b8f650bde2362239c6b508e6122a257c1290fe1085610a856089171b0c37b89b502f62284588893d2436280a239c619134d107e6bf86c30dee086426589b511421f5c4158d7f153e2c7c4a380d50ec20b6c2c282f88827408c2d78fdc87d3142c275848a84ff1ad431081cf20c1061e5678ab315860dec560414d9d5a18e43209175146105165988a87128d050612d83e706d21bfc327816506aa0fa40a041358ab61eaa02ec25f2251016e35a87a50f7205fc0e78a2c80af24cc50e8a191436132c0a687f1028a104a01fc2bb083d00568d6861f0dc6))))) (q (q (q (ReplayFast.packedGroup 6 0x3cc4008822505520cf40df83a90382287a0c9c0691c5648dc15685828307139c2828491226e01a41e5852903fa068a004c047001205fa003c1f9000d025e0eb8096800f001c2758069005e0f0c17f83b703062792044c089084905a6276876e8027310c6278ba512ee45b46254007a07a1e1c01a80071d5a15ec0c981c50306267435a879120a61e343fe80e900d213ac0f2819102d207040f681af0042107424281b313ca34bc1d480131172287a0b4c20102d1079601a80071d5a15ec0c981c5019e060c4ce820903ca291a104c6b50f1a1ff42dd8053161d07960e78acc830703840748182838b01a421841938e1a13dc0a34007832622bc23786a70d42039c28684eb00d2001c0d1c7111e61064e457814120a20f2c84e414183fa2bd4590412b8f0a3422088ce392119043e1028ed2817b073c0294059951629f41618a6c80a71ad417e40398dbe08148ce40358072114402c803500b6014c7d886e31ece132c01280bd01f218843df926906c60b7c56789b506fe2b0207ccb471305014e01a805b00a602ce100848a80a7140401a405181fe1b8489984df01be0394011829307d612f201cc57b00b200d402d80ff004a00e40f38597005a136c029403980b203e42bd803501fe009403380391d5a00b40e081ed0f7e130c08b4039806a1bb402c80f9006a016c012803900a2016407c80250d862bb461c9269076a420c2bc8205021e2aea033c2e1025500e607f803922661a6435386ab0d5e22fc07281fd052d00e607f86e1098612f489983eb01ca00e202dc02504a2121201ac05b08a200d47dd86c7004a019c59c86e9114220ac7d880590dc63d9c2d480b3022218845034111804a016401a806716721b8c7dd86c70dd2228442d805b017a39f408887bf1b0a15bc756814124d102ce19782f505e6260c31087be806b019c02d8059004a0bec10786a908a2261c00286e91142216c415883f03262b1c56188df157e281c46e8331157a156c2d486210fc610442c48035075e07143a180b30eea2b020c9c987000a1ba4450882b0d6a043c3818621146e28f45208a390b52156c22e82ef1129043e37488a110b6043c2dd858907c62f846058685043104462dd83e30f7d019e02d845300b20444756805b004a1b8c44180671f761b1c2758575099211447b3406780b2220c0888ead00b6009427580690f52433c0fe86ab1e620ab411c81c1035e064c228806683270aec37a4169847608fc08382ad0639044658b805a817b15ec46a400981ce139c0cb87b5008e1ea41ef86ab0b8e036c004895704be09c202dc05901f2016c088802502d202f4756802d03821efc37286a90326079205ec02500b605a40888059032e13c40348123023603940c1898702d201a40cb84f10246033c22b80bd0a92068c4a483090dee0bb426383b101ea2fc205ec98701f2380c450885b017a043c55e88651575060e03486df040a299491b82af0b8505a63718fbb1162053c7d84111822205a40e0805901f2001401285970dbe08143df9269072a3a042b7805106e220c42e14169804a165c4c78111930e016407c8005004a1ba4450885b017a043c088856507690446012800500b203e40bd884d0df6158c1d88ae0821f0bc40e78229146d016e02d857b00b2043c0bf802d1d5a03e401281690222033c01681c11d5a03e435a84c10f161ec43ec868d0ab60be4563417f8a0a065c073879d0d61043e02d8059008e0dbc016850509ce27cc05a82df035e00741c0810e822300b40e084d70675016e35f8059004a15ec08884eb00b605fc0f380690e9e060c104884f009207b401081ad13ca090424381d2841313ac073850d213a0c3c4f9858f0772027450786250829060e02c81c101f2009436f8183072a019e03387be82ff016c02c80f9004a1b8c016823101ce143484e88af1ece3eec1d483b9079611bc36384c912a61ba4426809d141e44a444f8c6b071222f202dc11100b215ec02d878703cd016e088817f130e1c8c1ad8059004a1b8c016909d06d60f2c45b805b12961cc20bfc72309d615c432b405b81f21ba402d88a082230444391835b0dc601642bd870d004a05fc016909d07520f2c45b82091ece3eec26486c710990826275806903fa082411c417f89d60444391872106b627cc2bd805903da06bc0d98021038200940bf8213883a182a104c213055a3cc2088c1110dc60164012857b02d200b44c780e70a1a42744578f671f760ea41e586af08de414436384c91f4e254c10484ad1b0905a635481e682231b8c02c857b0e1a009408881c1005a08c484e8f671f76177c1d484c902d104462758059004a1b8c0888fd304621cc2088c4eb00b215ec0f380690222048c3f281990a1a42744f98045234a0ee404e805703fa1c42088c02500b215ec0f3806909d61c34067804901ce07b475680210b0a27941d4908d0dee0442118c02d01ce143484e88af07720f2c35586af08de41444a981fd037e283c04e4111984a156c2dd87b110c61a243ef82f91606132457840078d7e124418a800680b301640ce823108ae0442118c2310dc601647048fbb004a3d9c264851b1a5a1d4c31c8371062e095c7d84317804a1b1c374889f106a1b7c22e91670f6e0f64077846684af13ac22041118222114408884f104623eec02c80250dc615ec458814f1f6214140a6802d06da) (q (ReplayFast.packedGroup 6 0x25bc6f586b50af6079c4c68a470026274411680a18506088a009c98d044e1ad42bd8aa10e16028438487ad0fbe202c23180cf01aa299c01781e50a6a0874009808f00ee3ba2050cadf126101869198035159a028400392331ece382437b80611b0a044416f819502ca0ce47da41958c261ad442c8cc905e21e420b2c2df246600d4829883d0e660dc46668afe8223001c91980351c1a09c2030d233000e3824050803500c20b7c1998165024a0dc46028c35200a3ed2030c0a100c2044407f8195056e45844a2419581fe18c479990ef0a41044691980071f6a00d470681951c1201844e881cd0222187c111c453116104469198035000e3d9c28d86f70d6a04445f384c50c95044637b8110832b001c91980a1006a37ac0ca827103970da412d8f8c832b001c91980351bd609c401a8007246625bc7048f6704ae06545cd8be724b630142318da9095d0656003923300c2028470486311ece12140b8c035000e48cc4b786b51f6a2e6c60282db0d9a1bdc09484650e8a45b431c8841108e20943fa855922e102869198035159a001c9198035148e028450b8d848143001c9198e0900c200d48a786f7006a001c9198a470c4226343d8855b0456308a030d233006a2b340e58223014248cc0038035032a27440b88be7185a382439e82151846001c9198e0905e60bc430c8f67006a3014796845f00c222c41d888e70291018691980070a1e1dfc03090731cea3ed429a84c51cc9065616f9233000e00d4616861904a207343dc88f311823614315816504b638241b886f7044905c600392330d7e42e42868fb502e248cc0038035185a0db417889d11ece382439e86cd0a361dcc2928d8482e348cc0038035185a186435a857b0329028691980070446072c01a82391c1a30b430c86b5044e1eb440580a100a61ec484780cf0d160ea45f383b1116205c460240a19c1a30b430c81c1039a277c050849f076222c211cc1cb044648cc00380351c1a3d9c616861904722e6c37e8110847342e47da80e70a1a30b430c86b5039a26ec37e89e90f5a202c1b685130eea04940b681890a89088e9198007006a30b411182391c1109c66c2825711e508e630c8deb0dee08e412bc1cd13a1088e0039233006a30b430c8deb03961ad42bd8257032b0da43808e090e7a1bdc0ca87a51162222c333866d0be218e415f8d85044618ac12d85b684af00d4919896f246600d46f586190d6a089c0038e0904a20734029908d1736033c1d4826f130a3ed2128d233000e00d44e84239a4b6014a0e5d233006a15ec00381e704722c644cd8a110582072c16a8fc8847348cc01a857b000e08c60f3898d05aa2ad47e4422b8dbe3d5c1588e8e8453187c114406188be130c200806106f908a61d880a084433fdc56342158c32176c365864113aa223433482210429064e35a8192844b10dc3d8420986ba2b320f2ca79044e24e454e8a3304ca29c20eece630eb907161d28422836734bc85b417d8c7a1b342f340b58d9a148c2f340978d6a18640c14007812e115c01a86a9012e1d646118c2d000e2f9c61880f5076202d2057c621015d02ce37680b2816b11445ea40a18d6a42343c582f5103a20b42c34097800e00d405084f7012e453c6f58be718220b4c0c2822b1242125c61181c10ab602d41d8845302fa2b6a05ac7070f1202d20bec55b0e0a0bac5ea8bf7076213140e24097800e025c37080ff00ce44cc26f805109160aac49082870e91025e05084f7000e00d404b82d3045624840e08be70366339c0be8cdb0ab61bdc443861f08a6313a0d9c22505a624840e081b30c3e34720bcc1791a3506ce35a8193098a288c65e855b0dee221a04bc0a109ee001c01a86b503ca025c5808cab1502339c22e8621039e1bdc366878b105a07744d88cdb0ab606cc104814908a6296a0eec6b50f1a1ff40ee817d88a6298a04bc035000e028427b81e5045205f404b8acc82fb13dc1d88453006a2f5204bc17d0ab6025c3108a46812f1ad404b86f7197a2a7426281cf0325025e35a878d0f161ff441680970b1508a601a8007014213dc0f286b50af6263c4d881c1022a43b43c687fd03ba08961d88d1c83bb1ad43a6839b032506ce35a8f3483470b7c0b2417d951e18840d140a1806a02840be8067246601446f5417d806a02840be9233229e30441158c231862222428d8bf682fb48cc61640a1a4660282057c1cf0f610286003857b015e03fc03384df00a2122c15580a1028317d40be40a180ce0144899809509be0414370892103ba02844ed40af800e1aa401a82250c3208a40a08b0119b632ac2e6845d0da226742ad80ae8283089401a8141133a00d456686190d6a1eb4404855b0b9a1ec401a82f5036508a630c80350d6a32146398c8f0306327204bc1cf05ea025a112c0351859082622e8f3709f107f692d84f883cb00d45f341c588ba1b4446741bda32a06f205acc1117ce06fc05a8bab15dd06fe17981b38b522fda0d1c6b519de288c0c9c3130d0a1a1c465858a83071bdc3208322828300d461140b59602344457240978b5229c2008cc6907623272003c00708ae001c0088069028203a404b80b48283139c2829137092211bc23683cb02ea05041f64011800e060c0748069016a07f41208007006a060c07480b503fa0b8401081930eb2453c2bd870b0d6a26743c682ad0ffa) (ReplayFast.packedGroup 6 0x1d6401f80a1012a2fda050c06909e214240cb888507fd0256228806909e2023c6c98a4717ce496c618896f17aa117437b877d00ee20b4000c001090202541d489e480fb00143ac8acc807f004c20380048027001400384f3183500160039233000a004c0128f67029a03e40288fbb0d8e132437488a1105601f44138453007e3ec44588bab0c460ea429d8133072901f600280132466001c0a6805101f2036430e8f671f76132401286c70dd23824576836300f9014626f80510886013a009d233000e004c60d8595246600140098007183604446c98a4700a222c431184df0886453c55a8c2d133a1e343aa866b0e7e01666a5813e80a30f1431986e101fe137c24784430b31004e0029233000e3d9c8a78a471836004c1f288271b262f9c22988b10c4600fc56687ad101218b47da84c51756387428f83a90da2113c611403f8dee3822009d233000a004c5f38d93148e30b430e8f67159a453c7da8c05098a144c06e4013a466001452382d5156a001c60d83c9218a004c4b788b1011e01dc6ac8d5b01e20a0a009c4eb218a0f2431980c3005e142c09689f3244a022471184eb005e142c24487a901d23cc40d7803e800b1e1c0b280c5018e014408c805b004a00146078c3901420164009837680b30284374889f20a6228435985e5026601641d48aed1226321a02cc61d14a22a0c03f8058818f01440038c0880a31e1c02840678d86146c8d08bb110a501460338051018a0094919810f149231ac617861d0f9e137c8998c2b018e033c37c8be924ba03ca087c0c50d861bdc0338051004a016c3e78013072a2bb410c84c3018e2f940878be0818f11ac92082c90e3e15ac4d6817680cf014406280250d66016c0338127184a2bc458d84c9018e380a093c6f7018a0144033812700b6261c0128119000a380c03e817a824f28241e28133002501f61ad9269157e0b7c03e8ac080cf0314028805b130e00940938a4917f231ac617861d09921ba40338376824f1bdc062805100b6261c0128119000a380c450882b024e05ec098801317ea2f943b581328263004c03f8a72824f0014701889f20a60ed417991a10595043e35989d8818f228443b8a130c3a019c5828ab90f4a027449d4067914220ac09983a9078a0f245d58817187d016e35e86df1c56379487182050ace4254063804e80a30314087806701fe016c26f80510281043e0038025183a2fbc264851b214e380a082c4c91ed9031606292331821031608780c500c218b47ca81270209043e9198acd018a1ae491980610c5a0f940bb914f023203ec087813121da291c0bf8171197a327469a84c51c3905fe30b8c2882e343b43d288c118462fdc28d8a2a826304cc1d483c5148e05c465e8c690c4604c20b8c133078a291c0b8862317a905c607d86f702660ea46a581c100d2453c35c87a50e121eb446087df101205c46398e49019e047c6bd84c3043a3b720b8cd1b0c7241d419240c5818a05960828067024f01440cc40f78792049a062d233018a2b32063c10f063e082c34e80c703a9031603083f724662fdc03086b9023248cc8a7816521da3f9c062809d01ee288c262812b1939059603081192466453c09983a9078a27fc098812b184504c68a78c9d098a0c12095c1831859049e071900e818b04fc7f390ed0f4a1e3409388c1100a34bc2f38d1b109204ac65c8a71018a2e9a08cc4eb023218fc86b8e2b0262159c0ec87cc824f34247cb81271a0505364e4832f1589049e2af827882231f9c26a844281ef07f45f340dd8df6192a050c6c70d8a329a030d233000e306a01ac51b0a8214c46e5401387a63fba003c03524662b340099233000e00d422b8c2d06b248cc00380350026018422b8c2d0c32382437b80a101ba2f9c22888b1076208a407a82f105e6308c2c6819d10c23ed4404845d0291037622b8c2d032e2c5c85c8127116203747da8125180a361429180f6814348cc00380350026115c2bd8230808f011c0bf40618026115c003923300c200d45534061802600d4003923312de37ac704806117ce028406a86f72466001c01a861904ae014a030c035000e48cc704801300c2028622b8c2c80c3004c28284f1006a48cc6f586f70c3201840298a43211d01869198035000e095a009d233002600d4566401380c248cc00380350142044400392331c121bdc7b3801300c200d435a857b1f6a05340b28859105209440e685db0ba20a3c61181571b0a184c3a683a9213a2f9c0df8790829b004c08880072466018401a857b013a09442ed85d1051e11cc6114111800e48cc0308035014200d49198e0d000e382437b8f67002601842bd8fb5022205c461682510ba2308c0a68be708ba13147a88222829b0db428688af09d6053429f86ab0d5e200c828417180c2176c1284111800e48cc70480351c1a1bdc0308a47154e09442e8822d1736308c1158d85049209fa009c0612466001c01a80130143274491980350221004e00982df000e48cc704803512de3d9c6f580610d6a3ed4366851b014209442e88c2303961b7c6c2861310ae0dc46ef8afe81431bdc35a898d148e27442ed822d014230b2009c061246600d400982510223174439f8c228027001c9198e090dee00d44b786b51f6a004c6c28613130a2e6a009c007246601847048f67002618ac0b84013a466001c70486f7006a))) (q (ReplayFast.packedGroup 6 0x482a051c0b7014609ca0a2c6b50c321e420a0c07f077e0f140a841318b7e044e0898132825b119447e412b8d9e0dd42f641278d9e0dd43388818823b145c6dc88010bcd046e366863d2005046636986cb170d04460008e6680a3014421d410f800209d2080c51b1c2a346a07fc00114ba2fda07dc631095503e662d8c651b9631a200bc017207503ce32086cf20a61fdc6c88303135103c62b48d9906d2096c0d38675057644a2077c4650a4601d2007c6350ad2087c00740e380020e0a06ec49b09463dca06cc0011c6d03160008e8281873f9424e8f4e808b03343298cd11eae15bc286909d0b8a0f2c0da840113f5005e229845704ba03140608049002e030c38b87190089031635e862d018a1cec1c680c2818b031409990751ff903360008030818f00043d140c5813a0982061c2a904c219543128678818306bc0f640bf8c322882059c1bd1b9502c635c83650f1900de22e86cb0a36131468d817914be230446188c71056208440685a9094a150c01b81ef07ba0d12050c6b70f19024e0e78aae811f0e0c020407d839e066a033c4ed16fa31d2030c34b0dd501660d881ea80a3058c11a403d8d723f1a01ac63d1b89001e2628034800300f40288759000e016403080010186065c1b6850909e2330c49480df019a171a030c05109e200040038759007a016403e806100cd01f631a86df131637945e08567198617fc1e682c5051a03ec190811f1cde439c05f4067807a01443ac8001000e016403e8067018501f622b805080cf00f4028875900ce22c4003805907920304049845d079a0eec7c783a91c12023c000807d01420da40588cc312521db407d8d7b063a033c1b88d9d090102c6000803d00a21d64049808f00ce22c470483a9000e01641e4807d01420da438084b88143186c060845d1b261bdc6bf82550f1620b492d848080cf00f40288759000e016400083c5018501660a68c1a80a30004028805900c3330c31a80670b36164c0f1806080cf0f341dd81011251016600080510c6a016401e8cc301860ea491980b1079a0eec49480c10142019c06f80fb221e02cc1c4812514c1030e31a87bd0b3502c61e480e30b25016605880510b2a0162058c03d00a2016427b8f670002024c41383e5015a028406080fb0fd22eb481d80c30dbe0b1419080b11c11030e01e805100b213dc41380a10182024c00080ad01f61fa45d683a9175620a48298f67011e382428d81b31e7e0dc46c288970639024e7dd8bf680b300040288cc30002014431a86bd007a016436f8567246645e45e0898b0e7e0a3416280a10802024a060cfb117cd02ce7058c04812703ec3b240598002014431a80590bfe401202cc03d2466016404980a19ece05149278bf6812700f4028923300fa01647b3809302660282058c371018102867048d2f011e01f46c28611014200942e940a19b263d9c5fb8deb0255024e01e9233011e0f14458861b1c12091c01a8bf680b30144000863500b20f241e08afc811f177c611407d81b230b2033cf8f00cd01862b5806080cf008c07d87e105c501863708f8f10a2008a02dc6350ada076c2cc40598d56365c8284051807a001c0a68060807b07e400040338412383455b400b99e22b5446b400588ba019c28d84828003001c0008005001601440a6400b8e4e00160028457000200cc7dd86c7000e0534012800509e201f401e8509218a065c7d88b3908ba1d5c37480cf113e048c08e8835007603bc00590cd094d00f6000803300fa001407c80d90c3a1b8c7048ead1f76009401e8b3915d900f67568007029a013c27886b30a0a0e4c1e492251c1613ec1508e168067001422b807d107201f400284f100d2083c00080250d6600f435e8407009e1d3c0f081d900b2050c0cb811b024205dc105827b12521c8431384090f36473c1cf82011f1a07541209269177a0afc019847b0a9100ce78d8eb11f8240d48188033012501660008005007a016c03e8025080e13c44c38ead0aea152404780690d6613043c8905300b2131c050865b0f362fcc1ea887320123c841348a49149a28ec3e98a6a814315a431385a5026501665f48be117b6372c2918bd8807b001c5f78007000209f460c86b3183a1bdc3c890530d523054320902b17f9004e04a8046800301640098001000a028426c899d229e291c22b84db01fe110c0cb90b9185a46a4602811d1b262f9c30e803d08be033c06f87ad101212041d48216814301640098001000a1d6422b914f148e38245fb8ab5185a1bdc30e807d008e364c5f380a10dbe20440e09061048a11746028523016a146431c917d153502863ac8e0908ae301422e8523016a146431c8afb027d025628480e7079e474a02cc00508ae016436f8001000a004c3ac8e090dee25bc52382d5156a01f445880771022023c0e08d59050501f6228800480b3000400280130eb2115c70486f712de291c75682d5156a30b430e84511162023c03b8d590f4a0a0c44581c100b219aa000c001000a004c20380b2807f33fc6858cd318ca1f4c68240018002115c002400180261af400086df040a425405885670d3a175a000c07d007e001400987591b26453c278806908a227fc04a8cb91a1634d437b878b105a00042848197110a05dc38a86270aae04fc506400198ca326465c845d153225f46ca808f00ee000204ac0050026) (q (ReplayFast.packedGroup 6 0xc408385cf0bb2031c0b289a30a5a03fa083c6e3008a04440ed84cb042e26d4450882b1a2e0822022c6e30002005485c81db01fe01143e58208808b000400a86e30b9e1764063804502c9023e380808e8167043c10c8b08813f15dc1004037a46a0a9a016c4d11fe9002e17f800308d6204c0058d5d04de1c7c0168421006e027c083830b00b602cc0b38926820f1c7c00183eb02760174059c167054d027e03487790016357403480030e3e00dc13780e102ea277201bc00b1aba1c5c26782ff08b21dc401f402d806e1d2c016803f85a60312016c00b04de0bfc0168003033e0c2c0d58d5d007e18040b381a8807f002c01b87a11ab900b6010802c806f002c26782ff08b1002e1dc846b10260bfc0058037005a008c07e850509a204f2016c62b0aee00b201bce4300160ee40cf8923001618ac1dc82ff005b0964109400b831e0ee42358813000605142a582ff217213445de811f005a0f241d48001000611ac6bf800b006e22b405986d913de384c61181b5018a10a4034803f0c62027a059c4d108d600dc45690b905fe35fc0a28bbd023e00b41e483a9102606c400186bf097606ec288921f0c1e1c5431887711c26308c3c89053028600fa01bd0b909a20bfc0058145023e0f241d4846b102606c400080030d7e00dc0dd81b7243e1c5438f8e43020e1dc411f80c4806f35fc5de802d0db21b7425a89ef1c26308c0da80c5085201a401f920705a600da005c145023e42e405981270dba002a093c3c91156136470990b909a20bfc08f802d08d6204c22b81070a0a00740d8800100061afc10381bb036e1c54283822f09620a744a68211055e172c09340b3915642e4268814505fe047c01683c9075206c4001846b0d7e22b400584bd0976081c0db83f90a221c543188771129a27b4059400b9afe0bfc01683c90752000436086d913de384c92f8457027e002c3398190828b0ee4491811f2172000c38f82372425047e0c783b908d6204c85c84d10006047c88491291bba06bc1f6813d8a6e41e208fc1b1077211ac40984d10d7e04f484480231a6203f40a2811e827b42e40de80fd01c204f488741bd8db20ee40de41b596ea33646628cf702562eca0c7d0b905fe06d40c783b9079211ac40990b905fe000c0ee8e430e3e08e46a980fd02ea07ac0d782ad106508e6455853683bb13447fa83b901c206f60ba80c4831f0fe423588130772000400181bd003a236c0c741bd88d6204c3ee41b5855a39bc159829c83630bfc00087010dfe1c3c6ae8feb011d05161fc84052321050e2148766827715ac1d3413794a644b40a08fe6815f0d8c0574129827606c2084c1cf03b903ce8c682f10dee03cc0a241058582191201bc29d056208f201ac5d91845009601284270cba14f422c4025806a00940828ff7006d041660a86b50c3207f45ff403786c20414012851b006e23046a281090d6a18640fe81bc821300045ba403786c2041437b883f046a45b46624035804a0d84161809708962302012c10901ae009403f8de50cba0d8428d86cd006e04dc09480350e8904de6638c790c2218f40da4037892614f429a865d004a3794084807f0cb6035c2bd83610a361bdc32082c31ce6230446390530f221fb4415883f101a18448b6803718f504260128de5078a197408481330cb504266f28361020a308c16188c1107e45b43f686410a361b34249853d00022da41ba8343048a45f429a8ccf1ce6184442b402584722f3c7fb8361020a042411c8c23026e009461e413786c2146c37b84c5061a20ac4fa8bab0c1e376a084c361020a197462a84790d6a07f462541058a361bdc0848104804b08e41b08143066e1bdc012812922da1d14420863d1146091c611866118c1009628d813718960094082423986c21bdc16188c1118620fc451916d048e312c3208361012e0b0c46087ed1056231c4068037178a035c5e6403786c2146c262845d006e11fc2f58542826f146c5d78b43173e25cc1ba8d4506c223044618235114604dc12382391895091e36684c902121ba211cc53d092614d406b84f518660e0c4bd413792ea311c62b8b4506f62e82059cd39184604fc60d85c910b2414c07c80b3071e30a2059ccd30166335a005d0eb1a72384c0168c231bd600fc4cc87910ff6002a02fc13707ce017c31491290576181a057c55b015d08d635a889c84630db4292422d89d60a220cec363033908ae31d855f0b66208c446846084530dd48a540a389a61c5c3b84027804e028a0a6c36d029901f6310807c830f0dac0c34225800222d2111c0010cdd087e00091ac843300046ba4217800238420ebc01d0f7506960eb81a48417000489d42098002247a102c613060105ae000816a840318ac57141fd8df609920fcc4cf107507be37b832283cf05740dc41e58abe13820f1c6432395078630a88808197032416e80ca83b7000488041d9938e00048da8b3283ab0da416788d0839b1ae41b1861d0f59072e03480c4837f118c0008b26837b00045b44093812628920dac6b70bcd06ce0008dfc833b188c3c5409381262dd20cdc6bb018906560ff8b5882ff000459e40b980022cc2027c0b9009d05ee371816482e30dc458a416580021a520b1c6b50c4214620a8c021003607b20a6c081054504663628118824f43b44fc899b135e27f450089bb0c220d7409340b7855e) (ReplayFast.packedGroup 6 0x5cc73b85cd184622cc79480ff07f6131473641738d761afc0888165016e04fc4598f2901fe0fec2628e210cc639a209fc6970d761c6c1588607027d05a605b91fc82cf1af435d86bf016604440b0c3b1036502de34b86930d361c6c05b82ad202e0aac0b440b782c2115c34b86930d361c7435d871b055a0abc80b82ab055202dc0b9416182c2059c0c741618d761af40b086bb02ce1a6c38e853900020ab471a880f24bd063e35d81db0d7603fc28d822282cf059c34b887a82e70c7c1a8925f027e38ea0b7c6bb0cb604fc73b416782e6063c35d816f1846059c11181650c820abc73b418f8d7605bc61181670b9a05920b9c6bd0d7602ca0b7c697019a1c6c80b4169863e00c20b3c6bb05a203120b0c0050165057643c815b88be29d20a9cf7f0bd90516002810e81e303c414241438a1208c209ec55b05b21a44133818110120bdc2d441318df61472094c16f103605ca00bc0170261041e24d843e80a301445f88107096502b605683690e0218d416782770f421264093c82f018902b617380ac823f479406241138ad2488c146410790fe104a04bc001012d015e1b58056812f2cb40838be5000e270455e811117d23fdc26e84f309ea2f845ec8bdd0de21a7c0898bdf231a0bc404b411389e62f7426e8bd91c7a041c5f280d923ca292c1da8182820f2054088400380061dda07bc0030b55028e8fa8c22800f001c0518acf0d9e03dc565832d159a041c0f8820f00023fdc56385d5042a2b14106822b1591041e0038107060e0c0c0f980a3041e031456384dd09e61dbc5678abf158613b48ea8abc820f028c1078107018a13742798acf157e2b0c28d85351fe1041e08280f701462b2c2ea8220820b001c19680a3159903de003832d0146205456640d9878a48ac34f86f0800f028c00080d9155e3fdc27a8aab0b5a2ac455682151552035c26e84f315462a940038ac281b3083c06c40a3814603dc29e832900022cfc0008ffb1fee13d459b84dd0b5a211459d82150baa2cd482280d71a4503de10784f303b1028e107820a813f07240824071902a300a037c59d0bc501b635b870880d72b6c4a18077142101561e78633026603dc1df89b6801f077c00740418c220eaa001c8df0006000419588e48007241c037804100aa000c4698367120a01b40358fc302d2240447d864111ea1d140a988f1019e028a037c90500da1e5441e84dd09e623c447b877511e90106020806d00d6233446f81e911dd000e483800311ee0154036807100d623d4037815b108e1e640f488de80df115c48088f5120a1ce403688ef00de13943a2878f0c8223ea037c9050e7223bc3b888f080070104466800306ca237a001c9070f8a000c482804100da01c403588df11ea1ae4163884710161e643fa87ad03d2054c43e88ef019e23ac276806f11fe096c04f88ed0c3e044c47c409f8f5233a400e8129013d01be4828041020e01c44858615120207dc476405d8d6a2692001c71906d2000c482804100da01ac46688df11d623c443e87f30fea1e5c46481e91a8e23bc1f088e480ab2334020c90509e623d447b804111a6015404e806d00e201ac03788df02c20174477815b1082210c41686ef0f8623e426e88f1026613143b5405d8df60dac380806d00e2143424c8901120e073440582c680ab0004020806d00e2234c475890711ee23941af88370fe6202c16388f48083010402a806b00e201bc77a805d05663c0a02ec07100aa01ac020811f00ba3c5a08fc04100aa01c4035806f056a3bd202ec5371c4a3c4a02ac0550082017408f836d197e0abc0d49104823f010465f806b00de355c02a836d0d76047c156838300c224bc0d486db0389047e02085370286241a02ec53700aa010403582b5027a1b6436d86d7070623ec8d882b1024e047c878805c827b015415a86bb0566049c3758d29220a1bfc30141278a6e0104036806b024e3b8202ec13d11e201ac02e8f0f09463b5a09ec06b1e0e3c0476884a31222245428b890e80bb1cb4478891d0a26246a02ac04100da01ac037805504a63b6202ac05d00aa0d34156892e80ab093c020805d027a0504287805504ba0a944978d3d055e193c1e3413d80e201ac03782531de9017609e8041028a0174210414588420ab40dc414380d601bc77d8ef90e5a3bca02ec1fb037236843278a2f057a0b3402e413d808201ac03885371e26241c47a851711ed01060208341010e04f439b886d0286241c0ae88ed028a187c47c4145828a23e20aec7370c6201b4038806f1b423c8c7c0828b08d210045b3414580da01c40358145122e2f740ad83b1082d051647a806d00e201ac16388430ffe10bc1d888ee8287241c47b88f500da01c416388470fea23ac43e88de8083010439b813d810e01c403588f7027a207c480829111d904f647a883d00da01c416389068277002c5ee404182ba0db435d823100820584392411f9de23c7c2d78f0c808301c403583410082047c6b44041810e494c15984210081049e76d8e251dc5047e88190d4820f446c1a0404584b618ac29582bb0c11001600080450dc604440ed84cb01b2085c37b8031002a01a408383a90762087c287811f136a001445080ff09be22cc112855b08a605ec39e823524120d6c3fc411f808a1b8c08881070762087c2ec845302c9041e3718001008a04440ed84cb042e)))) (q (q (ReplayFast.packedGroup 6 0x145c34067800a2c9a032c0051639017e002896e809f00144e84031800a326200acc29000b000400286e30d6602cc01886270ad2013c0e0805f00fe04cc10f83a9042e1bdc00a80cb1cbd005600a806480bf1b8c00080050166431410b81110062189c062813302ee0ea406f833f03b6132c0338024802b000401880050dc602cc8c080c4800b00040188015000a085c3718457032e03140bd805f00d203442ec86b1019e0444228821f0762053c2f480ff1116407414a80c680e30ef40864065940e0004776405b8c3e06ca01dcb8316fe35445a640278416009c2a38110804f13c401d805b0416009c1668f6e804f016c01d820b016606cc1d8850901c20594000822301ea031c0d28069032e048c13580cf01ca0a4c851802507e243846fa88290a22153c41e888f004e30a202dc0b300b6017e30c805e80b7000459e800124be088c1138e0d007602cc35a86cf1736115c0b2805b185218f4339405b8d9e18ac339879100f6028a01dc1970a1200ec1ad871906d6088c0008b3d0d9e02cc523862124be1ad427885570a22215a029c67f110d00ee029805b016613c41058faf0075016e30780710e1500ee02d803a80bf115c0b2403b8a12065c06d816d0246019401d895700be0acc041405b804a039c08880cf04461bdc35a845f0f1620b40a484510365014e00080b30d6a10cc10580530e76088c113925f02ca1c2c27880b90222171c067805b004a1e943c588c1105a36448708a6f018d016e00084f10416065c28480d100d20394090864d08a21922029c4f10002065c284808d00a6016c2e38435011d02360cb85090252171c21e80e5011905a637b851908aa179a086c3d10219036607f84f301fe05a40008b2f000e270c07f816f17f21b3c0a18bf517da2afc35c85cd0c822fbc63b84f50d3e03648f2883914720d8c62885e682df050c5fa8abf00022cbc0b78bf102e62fbc0798bf882e700045978bed02de2fc4369814317ea001c4e18abf0d722fe429a8c510c82412432d91811ba628e47f883630c3a0c0c42b416f9fee03fa0b4cff717e1050e40a80fe804f009c0a14145804e08c209ec02703a5043e01385b08203009c23840e9804e3622070c0270ca1034e0138cf8819b009c22440bd804e07d205bc02715090226013914480e3009c1c6405b804e40a202ac0270aa5014e0138724805f00bc2748b7d137900be2288b1700aa009400083c30a160bfc275802f0912033c22d805b0c1e18cc31b8629019a0c6c70986fb0f5a1e44384878b10161fac3ef8071016e014c04482f905b206fa044c093039e15f447e8a7080a7014c05e808901261b5453840b79586250c55b916d15dd02263c5881d0f22014c05e8093152a0b64102407199e22c244bc8bb304362a2202dc05b09d611440a282e90189016e56684eb08a6016c174820a80b7142c1e184eb0912016c0178b1700aa1ae422880e90112102c18d845b004a0bfc38581db0a32144c07f405b87860fa4228800105fe016c0a28acd144e015422883c307d2016c0a28b9b004a015458b8451005e0fa41e1805b028a02cc6bf850b09d6122422d83b701c21bec16d80c508a605d40b281950302308a02acb1708a2000402a862900620bfc10e8001144e015431786290c6e18cc390860f004a1bec1e1850b09d600bc0748489076e384c449845b0f5a1e443c580711016414c27f812522120dc485b8b1d197a34245c3855d11f9015617f80250df60f0c28580b7043a0154275802f01d20fa4244899108b6022420584fd1016034c4498e130f59034e229870a80ab009c28580550496049c39e40558a1601541fe40b78786000400280310266043a038c21d19ee33c4679817d1959019e23a8d17081620a4192905312fd009610484dd0412009406b8c0717d6025c05b8bfb098a040410488151806301c31c86410c7a2ffc6008de515f2371a012cc07041200945fe806709de2ffc29384570a222224601406780022ff4560820900e2082427a8beb180e2fec3668b310d6a1bdc012876f00ce2ffc04b80d3027902e607385c6802f15a400b40a38c7219040514025804a02de2798208804b082440a8c0317f602dc5c789630412301c0128168816f2fec05b8ac1180e02e416c86b902de258c22686f702e6300c60085690c4e003c0998d4b14760ea40e0877d01961f645e482f9079e035404b417397fa082460186b9089a186426e8beb03063fdc5ff416f8412113456086b9180601044608c07070e05a626e8bea82cf035409fc2f90382226a05bc0071389020e0cb808300ae349c15a83e681570ec4443406f87623972013c0270d76072a013c027016e1c4c35d871b222a0312026c17b151900d62e68034804f009c05b86bb12420312013c167009a066c0e0806f004e02dc34b86bb0e36090415c82b11c9a181c0b540279c7e001c69980b71c3602ac93c875b22621af435d86bf0b3a22cc1c58e4b0812390426184f113ee076c0b280b3022203fc6b089d70cca009c2508367032501be0038167009a34cc05b8e1b015649e43b187c703360fec90182411c8a0ae43738e4d0cc601bc09f404d809a05a435e86970d761c6c0b985b902ca02cc06380cd0b9a05ba0b9c19b016e080a0b4c6bd0d7e0f5a0b3c19b07521af435d816902ce02cc22881db000a1aec35f81110d7a02cc0b280b70482) (q (ReplayFast.packedGroup 6 0xe633f86fb030202cc31086cf0222024c0554035800a060400c809d004615bc03880750166188435a80250df61eb440580350d4643e40d980390e7a00a408880d1044600841d881cf00a6047201cc56f19a2194c1ce85c0806b01d40598621000a060435a801900e2009437d87ad1016027400e8023021e01fc01a80290e7a33442058fd501b100d60028019013a01c4012801d0046043c01a81b700ea02cc31081810d6a1bec3d6880b0ade0444111811d004100d600280750166006404e80710046009400e810f00fe03140c086fb1eca2304740803906e218e439a82228047031c00c8071000a027403a80b30c421ad41b58181006a189401286fb0f5a202c00e822d0222117c11186cb11c200843f882d702a5008600c81da803b00740108577004502be37d82d718c6034201ac165018e02cc03a803501a21304057405980b2060405f80c680e3006403840db8c82031a011c02304be084a069c00501060452066c0050c52255a044c5590cfe047200bc0170111030e28b8222817f02e40b280d1039e021a03ac0050171015606c81b3081a119406581db05b21b542898074806f157430986f90d6a1e2c6bb840d006303d409680e0804f29d407a400d8df606dc412846501b1001600680050033009c0684005804a0dac01880050032096c1aa801102c90066038803104460034059836b0e02005400c8011006e015420681b280ab03441aa8245162a15740af80cb02ba025a00cc165000b197405f82230062003405980c3002a18f400280db081a01cc2fb8a0b024621e4005881d105a06ac5ee892521c20bdc0684005802a18f400680b30aba1ad41b585171aa20064070800b021a117c002824516160a040b880f4800b145c32e835521320dc416b82df06921b3c00240199aa2197437b84650d9a01544608877112a00642fc40c380620dac12d833306aa1ab415d81a68063076c06181250446003405986b50002034406980150aba00c405fc73d019900c600a8517000a1b3c16c80311aa218f43a387451182038441f800b22ba0432018c0df081a01d405f845f0252002c01840d38002088c28b812501a614ac327840b0c720b1c40588c70e5e1b3c06540d3818601c411181b301a60ab40f340d38e7a05940a28d510029030e092845303660044111800d01660dac38081db01a600542ae80c31082210c40281e1048a0d44068803705be04440ad80ca81a7145c00881570a56193c0d180c7081618e408c8df7058d030e20682c71c32455409d812280e34494066400d801a009405680d11b4200540a08083018e05ac0d9855f0d72088c19a8071012e002c06c40838c1e04dc056808880ff05ec03f8513010502fe36680ee816b1ae40ce408d902a049a045c4c502f1021e35a80be81031adc05a4073881a148c0f140718abe1b2c37b81e5081a117c43c8a7f1b9a3dea006c00d018901be36580c680cf049c059403781a600da030c5f90c8e133202ac0df011a146c68d838701f218e48ba8014808b015403080450e5101862d080dc80ab041c394849d20710116061849d0b4640da01fc2db05b2019a008c011005e00fc00880ad01661ad422b8045033600dc0b98070808b002c008403f802200bc01f8045083a006c1cb909d011500fe31881d480230acc1b48631002200fc14f401188a60acc22b83710022044c059805b00a9016637b822280ab088c7ab80c70166156c0e086cb0366025c1d8858b10b2414c0c190b68023114c1b880ad036200440638015044606bc7bd401186d20acc22981c1002a02b403780730022018402c81850189004622981c1002a02b403782b300aa0d5c0088081130101ce173841e80df02cc0d98173149e0442008c025002a02b4059855d06d2115c0e08d9308a60acc1b8863105ae0b7c17290f903d60b4c1518073002201bc1f88de880df00940cd818f036e0d2202cc025002a02b4059845308ae0704159836906e24264092806f00b230d4111406f8e02299408081d701890166012819b01c201bc0a740118aba0234008898880ab0ab402a819901c6021c056836d0c620acc0ea80fb029a05640348058810f01540cc80e3015a0db431882b3056e075407d814d02b2090402c4055810e038c318836900a9021e38080e280e303fc0128465036900de318836d0a1a050c04381bd0e023c8c788813d006e01c20dec1270016005405986131c2600cc00081b70326076c11181bb8bda00920a1c00b000206dc00a812701661574709822301a2032c0a182d9004a06bc077403b801a031a002c0050075009e002802680d7001403541b7800a289a0dac00521e904de002813681270014049417f800a05fa07cc00501f100ce00280328023001400841b1800a27ba0d7c005153506ae0028a628353001452c41a5800a224a0cfc00513fd066e002821c822b001408a4195800a10ca0a3c005028d064e002925e8323001492d418f800a070a0c1c0051e590606002914e82fb0014876417b800a3eaa0bac0051bb105ce0028dea82df0014529416d800a240a0a7c00518e504a60028cb8824700146554121800a2e6a086c005187903d60028b4c81cb001456d40e1800a310a06fc00518c9036e0028c4e81a3001456640cb800a2cf205cc005148d028e0028a9c811f0014685408d800a31a2041c005197901fe0028ce680f7) (ReplayFast.packedGroup 6 0x6443d6870910121f7c0158121008603642d4845703b50076068836304c6088c37b83a91b26009c00e81910e121f7c01581210086036470b8024805700ac231401d81a2025c0148017024200f400a801d08a606ca01bc3b100cd005e1b58016805707040e78fd70165005e380801700321c5442a4027804e00ac01b8165011a016c05940378172188c0d9402b81a2000401384530ced009e30e80b901a218640598611002a4604105401d87520ec409980b280230ea4045400f804a00040088125001e02cc00e80150c2605f4006800506d21c040688173006e009c05e901b0446145c0158110804f157430986b50f16088c013845f0221009e6458026806f034400780b3003a00542ae800d0d6a0da4380800b034200bc02a4011803a00540068011001e02cc0028369162a0d540688173048a0124005802f006d01260068005001e02cc00e80150c260044068817306d20d4c16b86b502fa1c243ef80c505a6064472882f8803b003400886550c9d00360008005001e0034059801d121a07040aa8025018e1bec0688173010e19da00ec2ad000a0034327801d055e06e200ec25b068e0b94173852b230602141d1400d800200540b280490016003c059855d02de05f435a800506d203440b9805f01621e443c5880520a600740068024809301240028172809300040b2800f016600542ae816f02fa1ad4002836904c60cdc3c687910f161c243fe88050eaa414c3ec882d0f32088c31e85f9048a034402f8891012e007406a82f9038e013c01d837106aa04943a088a5014a103c335403b8d6a1d7c33980c70d0206dc5378480801f0004056800f00761ab408f400f8092003c00a40498092034201dc0f102fa0054002817301a21ae41b487a50f2223043fd80c5044642fc01d40498c2219da021c0d1001604440218019004201d41b186b90072027438f8025002a1be4319871501061eb440584db032e155c288888f0365011e346888680870004065800b0322034416c81a5018a02e411186f7008606cc05a87d9027d010e2298165000202e400580d100be069406582d90c3a1ae408880c50446295c3ec8166805b02cc0998d4b07520704297401d8d1a0b5c34182d900c201ea005c4d10086002c1e483db22ca09b404c856d009207e405d83988017002c12683910085002e029802d018e088c000802d008600bc005814701661ad408c804d01a21bdc00e85110bce18e402582d10f4100760218001005a002c026802f028e02cc35a80d1008e064c1b886f70f22414c268846b08ae406c025871f0e46009428b8f3f102601a400a801d0ef22bf44e69078809700b4005804d01661ad401781470f1620746ae83a900fa02e2023c02d01661ad4017800b028e0004021811908ae06ec80d4043801600bc016819f0086033c02b84cf11320ea40598059018e0134025804680b300b4062805719520fbc36e85050f2622da02bc02f08b1014e01680c4809b065400c81a480971bdc34480a3011e04240324043805a002c017819f09a211ac1ed83a1063202cc1d480250df6069402180c7008f156c44384290099010e26883730e1e0e841e5846b07de22b418880fd016d008e0118032807300643138020806b1e346a587ff03821e7c03180c8801f003c06240298a1e00a40d9861f0166186c31180c502ca20bc05c4029806a00e438f80210a1a00946c980430002088c0c980288087143c0d9402990ae01bc37d879120a6215c3408028806b14240128035044500e638f8021006500a638f906f0a321cd431c91f1002900860118019005215a400b8001004a008408886b70df601d41118165019618743678791107a04740ed8509020a013c0cb818702ed00a611180250df6008408886b701a6008c3c887fb20a6005400b800108be00641b5802902ca032c36784cd06e200e406385670dba010c6a483508087006401280210222005c000801501a6001404e80230df61adc3c8905300520dac22f87fb019600e406386dd02ca1d1c28886af05ce0344194804f01520fc46eb4039a17e0b5c48c402982ca046c07f4023800a060200bc005002e0062010c0290032001442f873d008e00a400c885f012a1cf200cc075000a0dac0598019004600940c080210072076c31080eb0d6a1bec3c5881d1906030c075850d0df61eb44068131024a010c025818914ee0f7a01cc0590165008600281810072009437d8019013a01d405986210222008402b8053110e01660e780d080a7188435a80530445015e088807102c202ca029c6fb0f5a202c0444039800a060401c80190e3e008c03a80b30c421ad41b5802500fe024c07f837108ca04c4092804306a6062416f822301a2406c0c086f701fe146c2a24039804a01d4059801900e2001404e86250df6060485c8f651182031402c856f18de197c31c8223036600e439780358a2e076a011c019000a027438080230ade031401a8053020207fc0974053800a006404e805300ae0dc403a80b30c421ad40128093830203fc70b822280a70dac01a80050032060401180750166188435a870101d2009437d807f0f5a202c07f9113246100d601286af000a006401a871f030201c403a80b30c421ad41b586fb0f161eb4416880b0446014c057868b2172060431086b500fe04c484e81252241014e0d981db02221fc422f83b30291))) (q (q (ReplayFast.packedGroup 5 0x3f52007c0050016000c22b807f0a6a1ae4072806500d6003c6b580911f25003e002800b08ae01fc063800f20f60052007c00300f20012006c40b0df6000c002800b0c720c9400a91cb0be6000401840098006001400981da8007000c0078009016600340d9861f00520092004c0050006003c01080050016036411181db001a06cc001800f024202cc30f86b50066005a001c0b3001a06cc30f8223000a002c06c86b50006006409081950012076c00bc85d02fd002600480038166088c00681b3000602e40d280d10166073c002805f001a06cc30f82230dee1ad40648245003a02cc00681b30c3e088c37b86b50f2220f4002800b01b21abc0128e170a4600a475292308007017c0d280b901a2076c30f80050016036428d86b50dee15140c5816d031a07bc366885700ee1eb4403842d088e03dc91f80030136256c1d6805d0f9229a420c846503fa005c16c8378805302cc35a80050016036402f822303fa0482004c0090009009e42e80ca8043143407384e702720a6200ec6b50f161f64273913709f6033c1d4804705f1005e0e786210dee1ad43c6878b02c6179c098816920d21bbc3ec840b0c7200542ac82f90c1a052c2c8400d805e001600b8165000a009c00680d102ea025c02f8191003a02e435c800101960b64260877d0fb20be40e7802c803b1304068800101960b6406280050322025c0ba86b9001a009c38487910f5a1e2c3ef880905f2007424083a9230202cc09a8581018e23f445980d8803b025c22f8024801b005437c8005004e007408886b70446017c31e80d102e601044608029007a001400b8173004e088c006804300420362014c0d50d6e1eb440486731b221a040638481075200040d980c50bfa00ec05940218c7a0204012401d8222007400a80170446048400680430051007600a8005044618f435b833703520104460822902fd0016000801702ca00741118039002a00140218021019a06cc014c0d9004701cc012401d8222009c00b80d1004600fc090819300521ae40b280cb044602e43678783002a00ac0d986cf003a036c339402b8dfa1ae403680a10ce61fd43ff86390c821cac06382450ade45f430680b308160ec421540298326005c09086fd01a2008c35c802702ca032c11186cf00da19cc3fa86390c7a19043958015014e031a00ec6cf0dfa1e4433987eb0c7218f41a18015048a178200bc45702fe009c6c98223002e00cc09081db0256009200bc2230dee025c00b8027001e060402180d908ba115c2bf81da802f005c05c809708a600dc0d94017803a00ac0148017007b00040c9402b81a20d8c13182230dee025c1d48d93004e) (ReplayFast.packedGroup 4 0x1c4d080f31395003e00389c8801b0034005c01d0026002c034826a801700640108057003a008400280190006003c034800b23620fd44f28459003e006c78880ed0b3d002e00c802108b2003c03484090872002c38a871924260744119829a801f005434f800b0e2a007400c8951001e0e0c15984450331003e4a880150d46002c38c801d00060094007835106a60ac43268023055208ea011c1170181003e00e8003003200940028027055614cc007802307e601a40a8823e801f042c0078102804f0074001802512421f940818025022e07b40d690c8804b005401080190d3e491422c4023870601448df894f008a2e8a001cff5000500862d68002803b2d0400140198de6000a00bc4f500050056378800280271374001400f8fca090a006c00713a5002e2aa80028013035c00140058ede000e0048003000a29540624009800a002401781b28013034405c80050016036400184270c46088c004885f001a0092004c1810172003c02f82230c46034435c80050016036400980150072048400080270011004e0b28005001603640118222801f059411186f70c46034435c80050016036400180b10dde027c027800f080e076a007c6f70c461e448298003070e00d400a400d83021bec0078791107a414c3c580050016115c03f8d5f001a)) (q (ReplayFast.packedGroup 2 0x140008003001a002c00380d9130600740ec84b7139e187428d8889001e002400d89950bb9000600080210016001400e8007001a273c3208011001e00742e6800700250046001800b01b200340048635002a006404b869f03b200442c9401d800e272a00dc003001603640048019012e13140ec40139326) (ReplayFast.packedGroup 0 0xb80190042)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42190 : (runProg 6 (evenMask 217) (s42190,get4 s42190 0) p42190).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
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
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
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
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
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
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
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
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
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
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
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
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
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
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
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
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6277 := (m.poolC false [12, 43] [57] 0 0 (by decide))
  have Z6279 := (m.poolC false [12, 43] [60] 0 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 36] [57] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h46 h64 h69 h76 h87 h90 h96 h100 h104 h109 h116 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u12 := (R u76 Z546 76)
  have u23 := (R u87 Z1129 87)
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s42190 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3613,Z7675,(R u1 Z4 1)⟩,⟨(R u87 Z948 87),(R Z5192 u127 127),(R u87 Z948 87),(R u87 Z948 87)⟩,⟨(R u104 (R u100 Z1855 100) 104),(R (R (R Z5628 u32 32) u96 96) u109 109),(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨Z2761,Z6452,Z2761,Z2761⟩⟩,⟨⟨Z290,Z3821,Z290,Z290⟩,⟨Z1101,Z5296,Z1101,Z1101⟩,⟨(R Z2161 u46 46),Z5770,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z2940 57),Z6742,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z535,(R (R Z4459 u32 32) u96 96),Z535,Z535⟩,⟨(R u28 Z1344 28),(R Z5401 u90 90),(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨(R Z2319 u46 46),(R Z5867 u127 127),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7002,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u7 Z720 7),Z5059,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u87 Z1590 87),(R Z5505 u127 127),(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨Z2570,Z6148,Z2570,Z2570⟩,⟨Z3424,Z7337,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3672,Z7779,(R u65 Z33 65)⟩,⟨(R u28 Z981 28),Z5218,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R (R (R Z1921 u69 69) u103 103) u109 109),(R (R Z5644 u32 32) u96 96),(R (R (R Z1921 u69 69) u103 103) u109 109),(R (R (R Z1921 u69 69) u103 103) u109 109)⟩,⟨(R u62 Z2790 62),Z6518,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R (R u7 Z317 7) u23 23),Z3859,(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨Z1125,(R Z5316 u90 90),Z1125,Z1125⟩,⟨Z2206,(R Z5791 u109 109),Z2206,Z2206⟩,⟨(R u121 Z2956 121),Z6852,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R u76 Z597 76) u92 92),Z4709,(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨(R Z1390 u92 92),(R Z5423 u109 109),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2412,Z5956,Z2412,Z2412⟩,⟨(R u126 Z3208 126),(R Z7036 u116 116),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5089 u32 32) u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1701 65),Z5536,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2619,Z6244,Z2619,Z2619⟩,⟨Z3472,Z7405,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3737,Z7839,(R u65 Z65 65)⟩,⟨(R (R Z1021 u92 92) u116 116),(R (R Z5242 u32 32) u96 96),(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨Z1975,Z5722,Z1975,Z1975⟩,⟨Z2830,Z6606,Z2830,Z2830⟩⟩,⟨⟨(R u65 Z422 65),Z3882,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1195,(R (R (R (R Z5344 u32 32) u90 90) u96 96) u109 109),Z1195,Z1195⟩,⟨Z2241,(R Z5819 u109 109),Z2241,Z2241⟩,⟨Z3018,Z6892,Z3018,Z3018⟩⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u109 109),(R Z4949 u90 90),(R (R (R Z651 u69 69) u79 79) u109 109),(R (R (R Z651 u69 69) u79 79) u109 109)⟩,⟨Z1464,Z5454,Z1464,Z1464⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z6020,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3318,Z7182,Z3318,Z3318⟩⟩,⟨⟨Z864,(R (R Z5117 u32 32) u96 96),Z864,Z864⟩,⟨Z1746,(R Z5585 u127 127),Z1746,Z1746⟩,⟨(R Z2660 u116 116),Z6296,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3524,(R Z7484 u116 116),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3782,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨(R Z1074 u69 69),Z5270,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u57 Z2091 57),Z5748,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2882,(R Z6668 u116 116),Z2882,Z2882⟩⟩,⟨⟨(R u76 Z470 76),Z4313,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u121 Z1276 121),(R (R Z5374 u90 90) u109 109),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u76 Z2278 76),Z5848,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u121 Z3060 121),Z6929,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z692,(R (R Z4982 u32 32) u96 96),Z692,Z692⟩,⟨(R u62 Z1510 62),Z5479,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u57 Z2521 57),Z6070,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3355,Z7262,Z3355,Z3355⟩⟩,⟨⟨Z906,(R Z5156 u127 127),Z906,Z906⟩,⟨(R Z1787 u36 36),(R (R Z5612 u32 32) u96 96),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2690 u36 36),Z6380,(R Z2690 u36 36),(R Z2690 u36 36)⟩,⟨Z3581,Z7606,Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3633,(R Z7687 u116 116),(R u1 Z12 1)⟩,⟨Z958,(R Z5197 u90 90),Z958,Z958⟩,⟨(R (R u100 Z1868 100) u116 116),(R (R Z5632 u32 32) u96 96),(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨Z2769,Z6469,Z2769,Z2769⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z3826,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1105,Z5301,Z1105,Z1105⟩,⟨Z2183,Z5777,Z2183,Z2183⟩,⟨(R u57 Z2944 57),Z6775,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u76 Z576 76),Z4539,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u28 Z1350 28),(R Z5406 u90 90),(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨(R u126 Z2390 126),(R Z5871 u127 127),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R (R u62 (R Z3194 u46 46) 62) u64 64),Z7010,(R (R u62 (R Z3194 u46 46) 62) u64 64),(R (R u62 (R Z3194 u46 46) 62) u64 64)⟩⟩,⟨⟨Z758,Z5069,Z758,Z758⟩,⟨(R u1 Z1666 1),(R (R Z5510 u32 32) u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2582,Z6176,Z2582,Z2582⟩,⟨Z3430,Z7364,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3707,Z7784,(R u1 Z37 1)⟩,⟨(R u28 Z985 28),(R (R Z5222 u32 32) u96 96),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z1934,(R (R Z5648 u32 32) u96 96),Z1934,Z1934⟩,⟨(R u126 Z2806 126),Z6572,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u7 Z339 7),Z3863,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u87 (R u71 Z1158 71) 87),(R Z5321 u90 90),(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨Z2213,Z5799,Z2213,Z2213⟩,⟨(R u121 Z2960 121),Z6870,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z609,Z4906,Z609,Z609⟩,⟨(R u28 Z1396 28),(R Z5430 u127 127),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2418,Z5972,Z2418,Z2418⟩,⟨Z3229,Z7076,Z3229,Z3229⟩⟩,⟨⟨(R u1 Z830 1),Z5095,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1712,(R Z5558 u127 127),Z1712,Z1712⟩,⟨Z2626,Z6264,Z2626,Z2626⟩,⟨Z3489,Z7430,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3753,(R Z7852 u116 116),(R u65 Z69 65)⟩,⟨Z1032,(R (R (R Z5246 u32 32) u96 96) u127 127),Z1032,Z1032⟩,⟨(R u7 Z1995 7),(R Z5728 u109 109),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2839,Z6620,Z2839,Z2839⟩⟩,⟨⟨(R u65 Z430 65),Z3886,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1205 u23 23),(R (R (R Z5348 u32 32) u90 90) u96 96),(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z2248,(R Z5829 u109 109),Z2248,Z2248⟩,⟨(R u57 Z3022 57),Z6897,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z655,Z4955,Z655,Z655⟩,⟨Z1479,Z5460,Z1479,Z1479⟩,⟨(R u104 Z2482 104),Z6032,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3322,Z7198,Z3322,Z3322⟩⟩,⟨⟨Z875,(R (R Z5121 u32 32) u96 96),Z875,Z875⟩,⟨(R u100 Z1752 100),(R (R (R Z5600 u32 32) u96 96) u109 109),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R Z2664 u116 116),Z6316,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3534,(R Z7520 u116 116),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z187 76) 100),Z3787,(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,⟨Z1079,(R Z5276 u127 127),Z1079,Z1079⟩,⟨(R u57 Z2100 57),(R Z5752 u127 127),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R Z2900 u64 64),(R Z6694 u116 116),(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z4369 u32 32) u96 96),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R Z1282 u90 90),(R (R Z5382 u90 90) u109 109),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u100 Z2282 100),Z5854,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨(R Z3092 u64 64),Z6956,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z699,(R (R Z4986 u32 32) u96 96),Z699,Z699⟩,⟨(R u126 Z1535 126),(R Z5486 u109 109),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u121 Z2538 121),Z6080,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3375,Z7277,Z3375,Z3375⟩⟩,⟨⟨Z913,(R Z5170 u109 109),Z913,Z913⟩,⟨Z1791,(R (R (R Z5616 u32 32) u96 96) u127 127),Z1791,Z1791⟩,⟨Z2722,Z6408,Z2722,Z2722⟩,⟨Z3586,Z7619,Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3647,Z7712,(R u1 Z16 1)⟩,⟨(R u28 Z972 28),(R Z5206 u90 90),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1888,(R (R Z5636 u32 32) u96 96),Z1888,Z1888⟩,⟨(R u62 Z2774 62),Z6480,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R Z298 u69 69),Z3830,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1114,(R Z5306 u127 127),Z1114,Z1114⟩,⟨Z2188,(R Z5782 u127 127),Z2188,Z2188⟩,⟨(R u57 Z2948 57),Z6800,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u76 Z583 76),Z4595,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1359,(R (R Z5411 u90 90) u127 127),Z1359,Z1359⟩,⟨Z2401,Z5894,Z2401,Z2401⟩,⟨(R u126 Z3199 126),Z7023,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R Z780 u12 12),(R Z5074 u90 90),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u1 Z1678 1),(R (R Z5514 u32 32) u96 96),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2605,Z6192,Z2605,Z2605⟩,⟨Z3446,Z7377,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3713,(R Z7792 u116 116),(R u1 Z41 1)⟩,⟨(R u28 Z990 28),Z5232,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R (R Z1950 u40 40) u46 46),(R (R (R Z5652 u32 32) u96 96) u127 127),(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨(R u126 Z2813 126),Z6580,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u1 Z389 1),Z3874,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u87 (R u71 Z1167 71) 87),(R (R Z5326 u90 90) u127 127),(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨Z2233,(R Z5810 u127 127),Z2233,Z2233⟩,⟨(R u121 Z2964 121),(R Z6879 u116 116),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z621,Z4919,Z621,Z621⟩,⟨(R (R u28 (R Z1415 u12 12) 28) u32 32),(R (R (R Z5435 u32 32) u96 96) u109 109),(R (R u28 (R Z1415 u12 12) 28) u32 32),(R (R u28 (R Z1415 u12 12) 28) u32 32)⟩,⟨Z2427,Z5996,Z2427,Z2427⟩,⟨(R Z3233 u64 64),Z7112,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u65 Z845 65),(R Z5101 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1729,(R Z5571 u127 127),Z1729,Z1729⟩,⟨Z2634,Z6271,Z2634,Z2634⟩,⟨Z3501,Z7462,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3759,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1049 u23 23),Z5261,(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R u104 (R u100 Z2067 100) 104),Z5739,(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,⟨(R Z2851 u23 23),Z6632,(R Z2851 u23 23),(R Z2851 u23 23)⟩⟩,⟨⟨Z447,(R (R Z4201 u32 32) u96 96),Z447,Z447⟩,⟨(R u87 Z1215 87),(R (R Z5365 u90 90) u109 109),(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨(R u100 Z2270 100),(R (R Z5834 u109 109) u127 127),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R u57 Z3032 57),Z6908,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z675 u46 46),Z4963,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1495,Z5468,Z1495,Z1495⟩,⟨(R u104 Z2489 104),Z6047,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3327,Z7221,Z3327,Z3327⟩⟩,⟨⟨Z885,(R (R Z5125 u32 32) u96 96),Z885,Z885⟩,⟨Z1756,(R (R Z5604 u32 32) u96 96),Z1756,Z1756⟩,⟨Z2670,Z6348,Z2670,Z2670⟩,⟨Z3548,Z7561,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3799,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1084,Z5283,Z1084,Z1084⟩,⟨(R u121 Z2123 121),Z5758,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u104 Z2912 104),(R Z6704 u116 116),(R u104 Z2912 104),(R u104 Z2912 104)⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4435 u32 32) u96 96),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u28 Z1299 28),(R (R Z5389 u90 90) u127 127),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R u100 (R u76 Z2286 76) 100),Z5858,(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,⟨(R (R Z3121 u92 92) u116 116),Z6968,(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩⟩,⟨⟨Z703,(R (R (R Z4990 u32 32) u96 96) u127 127),Z703,Z703⟩,⟨Z1553,Z5491,Z1553,Z1553⟩,⟨(R u121 Z2547 121),Z6100,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3385,Z7287,Z3385,Z3385⟩⟩,⟨⟨Z917,Z5181,Z917,Z917⟩,⟨Z1805,(R (R Z5620 u32 32) u96 96),Z1805,Z1805⟩,⟨Z2729,Z6425,Z2729,Z2729⟩,⟨Z3594,(R Z7630 u116 116),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3666,Z7727,(R u65 Z22 65)⟩,⟨Z977,Z5212,Z977,Z977⟩,⟨Z1897,(R (R Z5640 u32 32) u96 96),Z1897,Z1897⟩,⟨(R u62 Z2783 62),Z6500,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u7 Z306 7),Z3839,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1119,Z5310,Z1119,Z1119⟩,⟨Z2193,Z5786,Z2193,Z2193⟩,⟨(R u121 Z2952 121),Z6823,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R (R u76 Z593 76) u92 92),(R Z4633 u109 109),(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨Z1386,(R Z5415 u90 90),Z1386,Z1386⟩,⟨Z2405,Z5926,Z2405,Z2405⟩,⟨(R u126 Z3203 126),Z7031,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R (R (R Z808 u72 72) u79 79) u96 96),(R (R Z5080 u90 90) u109 109),(R (R (R Z808 u72 72) u79 79) u96 96),(R (R (R Z808 u72 72) u79 79) u96 96)⟩,⟨(R u65 Z1694 65),(R (R Z5518 u32 32) u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2611,Z6224,Z2611,Z2611⟩,⟨Z3458,Z7387,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3722,Z7829,(R u1 Z45 1)⟩,⟨(R Z1017 u92 92),(R (R Z5238 u32 32) u96 96),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u104 Z1963 104),Z5713,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2825,(R Z6596 u116 116),Z2825,Z2825⟩⟩,⟨⟨(R u1 Z405 1),Z3878,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u87 (R u71 Z1174 71) 87),(R (R Z5339 u90 90) u127 127),(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨Z2237,Z5814,Z2237,Z2237⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6887,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R (R Z646 u69 69) u79 79),Z4935,(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨Z1450,(R (R Z5439 u32 32) u96 96),Z1450,Z1450⟩,⟨(R (R (R Z2452 u79 79) u103 103) u127 127),Z6006,(R (R (R Z2452 u79 79) u103 103) u127 127),(R (R (R Z2452 u79 79) u103 103) u127 127)⟩,⟨(R u126 Z3302 126),Z7146,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u65 Z853 65),Z5111,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1740 100),(R Z5580 u127 127),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2655,Z6280,Z2655,Z2655⟩,⟨Z3517,Z7475,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z141,Z3775,Z141,Z141⟩,⟨Z1056,Z5265,Z1056,Z1056⟩,⟨(R u104 (R (R Z2080 u72 72) u103 103) 104),Z5743,(R u104 (R (R Z2080 u72 72) u103 103) 104),(R u104 (R (R Z2080 u72 72) u103 103) 104)⟩,⟨(R u87 Z2864 87),Z6652,(R u87 Z2864 87),(R u87 Z2864 87)⟩⟩,⟨⟨(R Z461 u12 12),Z4243,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u57 Z1239 57),(R Z5370 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2274,Z5841,Z2274,Z2274⟩,⟨(R u121 Z3047 121),Z6920,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z680,Z4975,Z680,Z680⟩,⟨Z1499,(R Z5473 u109 109),Z1499,Z1499⟩,⟨Z2507,Z6057,Z2507,Z2507⟩,⟨Z3341,Z7244,Z3341,Z3341⟩⟩,⟨⟨Z894,Z5145,Z894,Z894⟩,⟨Z1765,(R (R Z5608 u32 32) u96 96),Z1765,Z1765⟩,⟨Z2677,Z6368,Z2677,Z2677⟩,⟨Z3566,Z7598,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z268,Z3805,Z268,Z268⟩,⟨Z1090,(R Z5290 u109 109),Z1090,Z1090⟩,⟨Z2145,(R Z5763 u109 109),Z2145,Z2145⟩,⟨(R Z2926 u116 116),(R Z6712 u116 116),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨Z519,(R (R Z4447 u32 32) u96 96),Z519,Z519⟩,⟨Z1313,(R (R Z5394 u90 90) u109 109),Z1313,Z1313⟩,⟨Z2310,Z5863,Z2310,Z2310⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6979,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u7 Z713 7),Z5045,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1574 u23 23) u32 32),Z5500,(R (R Z1574 u23 23) u32 32),(R (R Z1574 u23 23) u32 32)⟩,⟨Z2556,Z6120,Z2556,Z2556⟩,⟨Z3412,Z7303,Z3412,Z3412⟩⟩,⟨⟨(R Z942 u23 23),Z5188,(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R u100 Z1848 100),(R (R (R Z5624 u32 32) u96 96) u127 127),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2741,Z6436,Z2741,Z2741⟩,⟨Z3608,Z7656,Z3608,Z3608⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3620,(R Z7676 u116 116),(R u1 Z5 1)⟩,⟨(R u87 Z950 87),(R Z5193 u90 90),(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R u104 (R u100 Z1857 100) 104),(R (R (R Z5629 u32 32) u96 96) u109 109),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨Z2764,Z6460,Z2764,Z2764⟩⟩,⟨⟨Z291,Z3823,Z291,Z291⟩,⟨Z1102,(R Z5297 u127 127),Z1102,Z1102⟩,⟨(R Z2162 u46 46),Z5771,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z2941 57),Z6758,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R Z545 u67 67) u79 79),(R (R Z4461 u32 32) u96 96),(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨(R u28 Z1346 28),(R (R Z5402 u90 90) u127 127),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R Z2320 u46 46),(R Z5868 u127 127),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u62 Z3181 62),Z7003,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5060 u32 32) u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R Z1602 u79 79) u96 96) u127 127),Z5506,(R (R (R Z1602 u79 79) u96 96) u127 127),(R (R (R Z1602 u79 79) u96 96) u127 127)⟩,⟨Z2576,Z6160,Z2576,Z2576⟩,⟨Z3425,Z7339,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3675,(R Z7780 u116 116),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z982,Z5219,Z982,Z982⟩,⟨(R (R Z1922 u69 69) u109 109),(R (R Z5645 u32 32) u96 96),(R (R Z1922 u69 69) u109 109),(R (R Z1922 u69 69) u109 109)⟩,⟨(R u62 Z2792 62),Z6524,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z335 7),Z3860,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1126,(R Z5317 u90 90),Z1126,Z1126⟩,⟨Z2207,(R Z5793 u109 109),Z2207,Z2207⟩,⟨(R u121 Z2957 121),Z6857,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R u76 Z598 76) u92 92),Z4711,(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨(R Z1391 u92 92),Z5426,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2413,Z5960,Z2413,Z2413⟩,⟨(R u126 Z3209 126),Z7047,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u1 Z825 1),Z5091,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1703 65),Z5537,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2620,Z6248,Z2620,Z2620⟩,⟨Z3473,Z7407,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3738,(R Z7842 u116 116),(R u65 Z66 65)⟩,⟨(R (R Z1022 u92 92) u116 116),(R (R Z5243 u32 32) u96 96),(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨(R u7 Z1990 7),Z5723,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2831,Z6608,Z2831,Z2831⟩⟩,⟨⟨(R u65 Z424 65),Z3883,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1198,(R (R (R Z5345 u32 32) u90 90) u96 96),Z1198,Z1198⟩,⟨Z2242,(R Z5821 u109 109),Z2242,Z2242⟩,⟨(R u57 Z3019 57),Z6893,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z652,(R Z4950 u90 90),Z652,Z652⟩,⟨Z1469,(R Z5456 u109 109),Z1469,Z1469⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6024 u116 116),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3319,Z7184,Z3319,Z3319⟩⟩,⟨⟨Z869,(R (R Z5118 u32 32) u96 96),Z869,Z869⟩,⟨(R u100 Z1749 100),(R Z5586 u127 127),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R Z2661 u116 116),Z6300,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3527,Z7495,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z3783,(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨Z1076,Z5272,Z1076,Z1076⟩,⟨(R u57 Z2093 57),(R Z5749 u127 127),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2885,Z6672,Z2885,Z2885⟩⟩,⟨⟨Z473,(R (R Z4317 u32 32) u96 96),Z473,Z473⟩,⟨(R u121 Z1277 121),(R Z5375 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u100 Z2279 100),(R Z5849 u127 127),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3071,Z6931,Z3071,Z3071⟩⟩,⟨⟨Z693,(R (R (R Z4983 u32 32) u96 96) u109 109),Z693,Z693⟩,⟨(R u62 Z1518 62),(R Z5480 u127 127),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u57 Z2524 57),Z6076,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3357,Z7266,Z3357,Z3357⟩⟩,⟨⟨Z909,Z5158,Z909,Z909⟩,⟨(R Z1788 u36 36),(R (R Z5613 u32 32) u96 96),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2691 u36 36),Z6392,(R Z2691 u36 36),(R Z2691 u36 36)⟩,⟨Z3582,Z7612,Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3642,Z7699,(R u1 Z13 1)⟩,⟨(R u87 Z961 87),(R (R Z5200 u90 90) u109 109),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z1871,(R (R Z5633 u32 32) u96 96),Z1871,Z1871⟩,⟨Z2770,Z6470,Z2770,Z2770⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),Z3827,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1108,Z5303,Z1108,Z1108⟩,⟨Z2185,Z5779,Z2185,Z2185⟩,⟨(R u57 Z2945 57),Z6787,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z577 76),Z4543,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u28 Z1351 28),(R Z5408 u90 90),(R u28 Z1351 28),(R u28 Z1351 28)⟩,⟨(R u126 Z2391 126),(R Z5872 u127 127),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨(R u126 Z3195 126),Z7016,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z762,Z5070,Z762,Z762⟩,⟨(R u1 Z1672 1),(R (R Z5511 u32 32) u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2585,Z6180,Z2585,Z2585⟩,⟨Z3441,Z7366,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3708,(R Z7785 u116 116),(R u1 Z38 1)⟩,⟨(R u28 Z987 28),Z5226,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R (R Z1945 u40 40) u46 46),(R (R (R Z5649 u32 32) u96 96) u127 127),(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨(R u126 Z2807 126),Z6576,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z340 7),Z3866,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u87 (R u71 Z1161 71) 87),(R Z5322 u90 90),(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨Z2220,Z5800,Z2220,Z2220⟩,⟨(R u121 Z2961 121),Z6871,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z611,(R (R Z4908 u32 32) u96 96),Z611,Z611⟩,⟨(R u28 Z1398 28),(R (R Z5432 u32 32) u96 96),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2423,Z5980,Z2423,Z2423⟩,⟨Z3230,Z7078,Z3230,Z3230⟩⟩,⟨⟨Z833,Z5098,Z833,Z833⟩,⟨Z1717,(R Z5561 u109 109),Z1717,Z1717⟩,⟨Z2629,Z6268,Z2629,Z2629⟩,⟨Z3491,Z7438,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3754,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1044 u23 23),Z5258,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u7 Z1996 7),(R Z5730 u109 109),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2842,(R Z6622 u116 116),Z2842,Z2842⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4069 u32 32) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1207 u23 23) u32 32),(R (R (R Z5349 u32 32) u90 90) u96 96),(R (R Z1207 u23 23) u32 32),(R (R Z1207 u23 23) u32 32)⟩,⟨Z2254,(R (R Z5831 u109 109) u127 127),Z2254,Z2254⟩,⟨(R u57 Z3029 57),Z6898,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z657,Z4960,Z657,Z657⟩,⟨Z1485,Z5461,Z1485,Z1485⟩,⟨(R u104 Z2485 104),Z6036,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3323,Z7209,Z3323,Z3323⟩⟩,⟨⟨Z877,(R (R Z5122 u32 32) u96 96),Z877,Z877⟩,⟨(R u100 Z1753 100),(R (R Z5601 u32 32) u96 96),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2665,Z6324,Z2665,Z2665⟩,⟨Z3545,Z7533,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3789,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1080,Z5280,Z1080,Z1080⟩,⟨(R u121 Z2112 121),Z5754,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z2902 u40 40) u64 64),(R Z6695 u116 116),(R (R Z2902 u40 40) u64 64),(R (R Z2902 u40 40) u64 64)⟩⟩,⟨⟨Z484,(R (R Z4371 u32 32) u96 96),Z484,Z484⟩,⟨(R u28 Z1289 28),(R Z5383 u90 90),(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨(R u100 (R u76 Z2283 76) 100),Z5855,(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,⟨(R Z3118 u116 116),(R Z6957 u116 116),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z700,(R (R Z4987 u32 32) u96 96),Z700,Z700⟩,⟨(R u126 Z1536 126),(R (R Z5487 u109 109) u127 127),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u121 Z2541 121),Z6089,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3378,Z7279,Z3378,Z3378⟩⟩,⟨⟨(R Z914 u90 90),(R (R Z5171 u109 109) u127 127),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u100 Z1793 100),(R (R (R Z5617 u32 32) u96 96) u109 109),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2723,Z6416,Z2723,Z2723⟩,⟨Z3589,Z7620,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3649,Z7719,(R u1 Z17 1)⟩,⟨Z973,(R (R Z5207 u90 90) u127 127),Z973,Z973⟩,⟨Z1893,(R (R (R Z5637 u32 32) u96 96) u127 127),Z1893,Z1893⟩,⟨(R u62 Z2777 62),Z6484,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 Z302 7),Z3833,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1115,Z5307,Z1115,Z1115⟩,⟨Z2189,Z5783,Z2189,Z2189⟩,⟨(R u121 Z2949 121),(R Z6804 u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u76 Z585 76),Z4603,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1379,(R Z5412 u90 90),Z1379,Z1379⟩,⟨Z2402,Z5898,Z2402,Z2402⟩,⟨(R u126 Z3200 126),Z7024,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z782 u32 32),(R (R (R Z5075 u32 32) u90 90) u96 96),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1680,(R (R Z5515 u32 32) u96 96),Z1680,Z1680⟩,⟨(R Z2607 u116 116),Z6200,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3447,Z7384,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3715,(R Z7796 u116 116),(R u1 Z42 1)⟩,⟨Z997,Z5233,Z997,Z997⟩,⟨(R u104 Z1951 104),(R Z5709 u109 109),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u126 Z2815 126),Z6588,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u1 Z392 1),Z3875,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u87 (R u71 Z1169 71) 87),(R (R (R Z5327 u32 32) u90 90) u96 96),(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨Z2234,Z5811,Z2234,Z2234⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6884,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z623,Z4922,Z623,Z623⟩,⟨(R (R u28 (R Z1419 u12 12) 28) u32 32),(R (R Z5436 u32 32) u96 96),(R (R u28 (R Z1419 u12 12) 28) u32 32),(R (R u28 (R Z1419 u12 12) 28) u32 32)⟩,⟨(R (R (R Z2449 u79 79) u103 103) u109 109),Z5998,(R (R (R Z2449 u79 79) u103 103) u109 109),(R (R (R Z2449 u79 79) u103 103) u109 109)⟩,⟨(R Z3234 u64 64),Z7122,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5102 u32 32) u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1730,Z5575,Z1730,Z1730⟩,⟨Z2635,Z6272,Z2635,Z2635⟩,⟨Z3503,Z7464,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3760,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u87 Z1051 87),Z5262,(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨(R u104 (R u100 Z2068 100) 104),Z5740,(R u104 (R u100 Z2068 100) 104),(R u104 (R u100 Z2068 100) 104)⟩,⟨Z2852,Z6640,Z2852,Z2852⟩⟩,⟨⟨Z450,(R (R Z4203 u32 32) u96 96),Z450,Z450⟩,⟨Z1221,(R Z5367 u90 90),Z1221,Z1221⟩,⟨Z2271,(R Z5835 u109 109),Z2271,Z2271⟩,⟨(R u57 Z3033 57),Z6911,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z677 u46 46),(R (R Z4966 u32 32) u96 96),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1496,Z5469,Z1496,Z1496⟩,⟨(R u104 Z2495 104),Z6048,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3328,Z7232,Z3328,Z3328⟩⟩,⟨⟨Z887,(R (R (R Z5126 u32 32) u96 96) u127 127),Z887,Z887⟩,⟨Z1757,(R (R Z5605 u32 32) u96 96),Z1757,Z1757⟩,⟨Z2671,Z6352,Z2671,Z2671⟩,⟨Z3550,(R Z7562 u116 116),Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z247,Z3800,Z247,Z247⟩,⟨Z1086,(R Z5284 u127 127),Z1086,Z1086⟩,⟨(R u121 Z2125 121),Z5759,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2913,Z6705,Z2913,Z2913⟩⟩,⟨⟨(R Z515 u12 12),(R (R (R Z4437 u32 32) u96 96) u109 109),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u28 Z1300 28),(R (R Z5390 u90 90) u109 109),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R u76 Z2287 76),Z5860,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R (R Z3123 u92 92) u116 116),Z6973,(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨Z704,(R Z5004 u109 109),Z704,Z704⟩,⟨Z1565,(R Z5493 u127 127),Z1565,Z1565⟩,⟨(R u121 Z2548 121),Z6104,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3386,(R Z7288 u116 116),Z3386,Z3386⟩⟩,⟨⟨Z926,Z5184,Z926,Z926⟩,⟨(R (R Z1817 u67 67) u103 103),(R (R Z5621 u32 32) u96 96),(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨Z2731,Z6426,Z2731,Z2731⟩,⟨Z3595,Z7631,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3668,Z7770,(R u65 Z23 65)⟩,⟨(R u28 Z978 28),(R Z5214 u109 109),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1903,(R (R Z5641 u32 32) u96 96),Z1903,Z1903⟩,⟨(R u62 Z2786 62),Z6502,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u7 Z308 7),Z3840,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1121,(R Z5311 u127 127),Z1121,Z1121⟩,⟨Z2194,(R Z5787 u127 127),Z2194,Z2194⟩,⟨(R u121 Z2953 121),Z6833,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z4647 u109 109) u127 127),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1387,(R (R Z5416 u90 90) u127 127),Z1387,Z1387⟩,⟨Z2407,Z5930,Z2407,Z2407⟩,⟨(R u126 Z3204 126),(R Z7032 u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z811,(R Z5086 u90 90),Z811,Z811⟩,⟨(R u65 Z1695 65),(R (R Z5519 u32 32) u96 96),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2612 u116 116),Z6232,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3469,Z7392,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3729,(R Z7830 u116 116),(R u65 Z62 65)⟩,⟨(R (R Z1018 u92 92) u116 116),(R (R (R Z5239 u32 32) u96 96) u109 109),(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨(R u104 Z1965 104),Z5714,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨Z2826,Z6598,Z2826,Z2826⟩⟩,⟨⟨(R u65 Z415 65),Z3879,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u87 (R u71 Z1175 71) 87),(R (R (R Z5341 u32 32) u90 90) u96 96),(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨Z2238,(R Z5815 u127 127),Z2238,Z2238⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6888,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R (R (R Z647 u69 69) u79 79) u109 109),(R Z4936 u127 127),(R (R (R Z647 u69 69) u79 79) u109 109),(R (R (R Z647 u69 69) u79 79) u109 109)⟩,⟨Z1455,(R (R Z5440 u32 32) u96 96),Z1455,Z1455⟩,⟨(R (R (R (R Z2453 u79 79) u103 103) u109 109) u127 127),Z6007,(R (R (R (R Z2453 u79 79) u103 103) u109 109) u127 127),(R (R (R (R Z2453 u79 79) u103 103) u109 109) u127 127)⟩,⟨(R u126 Z3304 126),Z7160,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u65 Z854 65),Z5113,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1741 100),Z5581,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2656,Z6284,Z2656,Z2656⟩,⟨Z3519,Z7476,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3776,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1058,Z5266,Z1058,Z1058⟩,⟨Z2083,Z5745,Z2083,Z2083⟩,⟨(R (R Z2872 u103 103) u127 127),Z6660,(R (R Z2872 u103 103) u127 127),(R (R Z2872 u103 103) u127 127)⟩⟩,⟨⟨(R Z462 u12 12),Z4247,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u57 Z1242 57),(R Z5371 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u76 Z2275 76),Z5845,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u121 Z3048 121),Z6923,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z683,(R Z4978 u127 127),Z683,Z683⟩,⟨Z1500,Z5476,Z1500,Z1500⟩,⟨(R u57 Z2509 57),Z6059,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3351,Z7258,Z3351,Z3351⟩⟩,⟨⟨Z897,Z5148,Z897,Z897⟩,⟨Z1777,(R (R (R Z5609 u32 32) u96 96) u109 109),Z1777,Z1777⟩,⟨Z2679,Z6376,Z2679,Z2679⟩,⟨Z3568,Z7599,Z3568,Z3568⟩⟩⟩,⟨⟨⟨Z269,Z3806,Z269,Z269⟩,⟨Z1092,(R (R Z5291 u109 109) u127 127),Z1092,Z1092⟩,⟨Z2151,(R Z5764 u109 109),Z2151,Z2151⟩,⟨(R u57 Z2933 57),Z6713,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u76 Z522 76),(R (R Z4451 u32 32) u96 96),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1341,(R (R (R Z5396 u90 90) u109 109) u127 127),Z1341,Z1341⟩,⟨Z2313,Z5864,Z2313,Z2313⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6981,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u7 Z714 7),Z5047,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1577 u23 23) u32 32),(R Z5502 u127 127),(R (R Z1577 u23 23) u32 32),(R (R Z1577 u23 23) u32 32)⟩,⟨Z2560,Z6124,Z2560,Z2560⟩,⟨Z3413,Z7314,Z3413,Z3413⟩⟩,⟨⟨(R Z943 u23 23),(R Z5189 u127 127),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R u104 (R u100 Z1849 100) 104),(R (R (R Z5625 u32 32) u96 96) u109 109),(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨Z2743,Z6440,Z2743,Z2743⟩,⟨Z3609,Z7661,Z3609,Z3609⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3627,Z7677,(R u1 Z6 1)⟩,⟨Z952,(R Z5194 u90 90),Z952,Z952⟩,⟨(R u100 Z1859 100),(R (R (R Z5630 u32 32) u96 96) u109 109),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2766,Z6464,Z2766,Z2766⟩⟩,⟨⟨Z292,Z3824,Z292,Z292⟩,⟨Z1103,Z5299,Z1103,Z1103⟩,⟨Z2177,Z5772,Z2177,Z2177⟩,⟨(R u57 Z2942 57),Z6760,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u76 Z573 76),(R (R Z4463 u32 32) u96 96),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u28 Z1347 28),(R Z5404 u90 90),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u126 Z2386 126),Z5869,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨(R u62 Z3183 62),Z7005,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨(R u7 Z723 7),Z5067,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1659,(R Z5507 u127 127),Z1659,Z1659⟩,⟨Z2579,Z6168,Z2579,Z2579⟩,⟨Z3427,Z7347,Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z35,Z3677,Z7781,Z35⟩,⟨Z983,Z5220,Z983,Z983⟩,⟨(R (R (R Z1923 u69 69) u103 103) u109 109),(R (R (R Z5646 u32 32) u96 96) u127 127),(R (R (R Z1923 u69 69) u103 103) u109 109),(R (R (R Z1923 u69 69) u103 103) u109 109)⟩,⟨(R u126 Z2800 126),(R Z6528 u116 116),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u7 Z336 7),Z3861,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1127,(R Z5318 u90 90),Z1127,Z1127⟩,⟨Z2210,(R Z5794 u109 109),Z2210,Z2210⟩,⟨(R u121 Z2958 121),Z6863,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z599,Z4715,Z599,Z599⟩,⟨(R Z1392 u92 92),Z5427,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2415,Z5964,Z2415,Z2415⟩,⟨(R u126 Z3210 126),Z7062,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u1 Z827 1),Z5093,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u65 Z1704 65),Z5540,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2622,Z6252,Z2622,Z2622⟩,⟨Z3481,Z7417,Z3481,Z3481⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3739,(R Z7849 u116 116),(R u65 Z67 65)⟩,⟨Z1023,(R (R Z5244 u32 32) u96 96),Z1023,Z1023⟩,⟨(R u7 Z1992 7),(R Z5724 u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2836,Z6614,Z2836,Z2836⟩⟩,⟨⟨(R u65 Z427 65),Z3884,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1203 u23 23) u32 32),(R (R (R Z5346 u32 32) u90 90) u96 96),(R (R Z1203 u23 23) u32 32),(R (R Z1203 u23 23) u32 32)⟩,⟨Z2243,(R Z5826 u109 109),Z2243,Z2243⟩,⟨(R u57 Z3020 57),Z6894,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z653,(R (R Z4951 u90 90) u127 127),Z653,Z653⟩,⟨Z1470,Z5458,Z1470,Z1470⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),Z6028,(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,⟨Z3320,Z7185,Z3320,Z3320⟩⟩,⟨⟨Z871,(R (R (R Z5119 u32 32) u96 96) u109 109),Z871,Z871⟩,⟨(R u100 Z1750 100),(R (R Z5598 u32 32) u96 96),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R Z2662 u116 116),Z6304,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3530,(R Z7499 u116 116),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3784,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1077,Z5273,Z1077,Z1077⟩,⟨(R u57 Z2095 57),Z5750,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2891,Z6690,Z2891,Z2891⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z4319 u32 32) u96 96),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u121 Z1279 121),(R Z5380 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2280,Z5850,Z2280,Z2280⟩,⟨(R u28 Z3081 28),Z6940,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨Z695,(R (R Z4984 u32 32) u96 96),Z695,Z695⟩,⟨(R u62 Z1519 62),(R Z5483 u109 109),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u57 Z2525 57),Z6077,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3372,Z7272,Z3372,Z3372⟩⟩,⟨⟨(R Z911 u90 90),(R Z5167 u109 109),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R Z1789 u36 36),(R (R Z5614 u32 32) u96 96),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2719,Z6400,Z2719,Z2719⟩,⟨Z3583,Z7614,Z3583,Z3583⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3644,Z7701,(R u1 Z14 1)⟩,⟨(R Z967 u67 67),(R Z5204 u90 90),(R Z967 u67 67),(R Z967 u67 67)⟩,⟨Z1879,(R (R Z5634 u32 32) u96 96),Z1879,Z1879⟩,⟨Z2771,Z6471,Z2771,Z2771⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z3828,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1110,Z5304,Z1110,Z1110⟩,⟨Z2186,Z5780,Z2186,Z2186⟩,⟨(R u57 Z2946 57),Z6789,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z579 76),Z4547,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1352,(R Z5409 u90 90),Z1352,Z1352⟩,⟨(R u126 Z2393 126),Z5878,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨(R u126 Z3197 126),Z7019,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z773,Z5071,Z773,Z773⟩,⟨(R u1 Z1675 1),(R (R Z5512 u32 32) u96 96),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2586,Z6184,Z2586,Z2586⟩,⟨Z3443,Z7367,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3710,Z7786,(R u1 Z39 1)⟩,⟨(R u28 Z988 28),(R Z5227 u109 109),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R (R Z1948 u40 40) u46 46),(R (R Z5650 u32 32) u96 96),(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨(R u126 Z2809 126),Z6577,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z342 7),Z3868,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u87 (R u71 Z1163 71) 87),(R Z5324 u90 90),(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨Z2226,Z5805,Z2226,Z2226⟩,⟨(R u121 Z2962 121),Z6873,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z615,(R Z4913 u109 109),Z615,Z615⟩,⟨(R u28 Z1403 28),(R (R Z5433 u32 32) u96 96),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2425,Z5984,Z2425,Z2425⟩,⟨Z3231,Z7089,Z3231,Z3231⟩⟩,⟨⟨(R u65 Z840 65),Z5099,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1718,(R Z5562 u109 109),Z1718,Z1718⟩,⟨Z2631,Z6269,Z2631,Z2631⟩,⟨Z3498,Z7440,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3756,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1046 u23 23),Z5259,(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R u7 Z1997 7),Z5734,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2848 u23 23),Z6626,(R Z2848 u23 23),(R Z2848 u23 23)⟩⟩,⟨⟨Z436,(R (R Z4071 u32 32) u96 96),Z436,Z436⟩,⟨(R u87 Z1209 87),(R (R (R Z5350 u32 32) u90 90) u96 96),(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨(R (R Z2266 u12 12) u36 36),(R Z5832 u109 109),(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨(R u57 Z3030 57),(R Z6899 u116 116),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z663,Z4961,Z663,Z663⟩,⟨Z1487,Z5462,Z1487,Z1487⟩,⟨Z2487,Z6040,Z2487,Z2487⟩,⟨Z3325,Z7211,Z3325,Z3325⟩⟩,⟨⟨Z879,(R (R Z5123 u32 32) u96 96),Z879,Z879⟩,⟨(R u100 Z1754 100),(R (R Z5602 u32 32) u96 96),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2667,Z6328,Z2667,Z2667⟩,⟨Z3546,Z7540,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3793,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1081,Z5281,Z1081,Z1081⟩,⟨(R u121 Z2117 121),Z5756,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z2904 u40 40) u64 64),Z6698,(R (R Z2904 u40 40) u64 64),(R (R Z2904 u40 40) u64 64)⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4427 u32 32) u96 96),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u28 Z1290 28),(R Z5386 u90 90),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u76 Z2284 76),(R Z5856 u127 127),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R (R Z3119 u92 92) u116 116),Z6965,(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨Z701,(R (R Z4988 u32 32) u96 96),Z701,Z701⟩,⟨(R u126 Z1546 126),Z5489,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 Z2542 121),Z6092,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3382,(R Z7281 u116 116),Z3382,Z3382⟩⟩,⟨⟨(R Z915 u90 90),Z5178,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u100 Z1794 100),(R (R Z5618 u32 32) u96 96),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2725,Z6420,Z2725,Z2725⟩,⟨Z3591,(R Z7621 u116 116),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3651,(R Z7721 u116 116),(R u1 Z18 1)⟩,⟨(R u28 Z975 28),(R (R Z5209 u32 32) u96 96),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1894,(R (R Z5638 u32 32) u96 96),Z1894,Z1894⟩,⟨(R u62 Z2780 62),(R Z6488 u116 116),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 Z303 7),Z3835,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1116,Z5308,Z1116,Z1116⟩,⟨Z2190,Z5784,Z2190,Z2190⟩,⟨(R u121 Z2950 121),Z6812,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u76 Z587 76),(R Z4619 u127 127),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1381,(R Z5413 u90 90),Z1381,Z1381⟩,⟨Z2403,Z5906,Z2403,Z2403⟩,⟨(R u126 Z3201 126),(R Z7025 u116 116),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R (R Z783 u12 12) u32 32),(R Z5078 u90 90),(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨(R u65 Z1689 65),(R (R Z5516 u32 32) u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2608 u116 116),Z6208,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3451,Z7385,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3716,(R Z7813 u116 116),(R u1 Z43 1)⟩,⟨Z999,(R (R Z5236 u32 32) u96 96),Z999,Z999⟩,⟨(R u104 Z1954 104),Z5710,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u126 Z2816 126),Z6590,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u1 Z398 1),Z3876,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u87 (R u71 Z1171 71) 87),(R (R Z5332 u90 90) u109 109),(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨Z2235,Z5812,Z2235,Z2235⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6885,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z625,(R (R Z4924 u32 32) u96 96),Z625,Z625⟩,⟨(R (R u28 (R Z1420 u12 12) 28) u32 32),(R (R Z5437 u32 32) u96 96),(R (R u28 (R Z1420 u12 12) 28) u32 32),(R (R u28 (R Z1420 u12 12) 28) u32 32)⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),Z6004,(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,⟨(R Z3235 u64 64),Z7139,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u65 Z849 65),(R Z5107 u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1734 u36 36),Z5577,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2637,Z6277,Z2637,Z2637⟩,⟨Z3505,Z7468,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3762,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u87 Z1053 87),Z5263,(R u87 Z1053 87),(R u87 Z1053 87)⟩,⟨(R u104 Z2070 104),Z5741,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u87 Z2855 87),Z6644,(R u87 Z2855 87),(R u87 Z2855 87)⟩⟩,⟨⟨Z459,Z4211,Z459,Z459⟩,⟨(R (R Z1234 u72 72) u96 96),(R Z5368 u90 90),(R (R Z1234 u72 72) u96 96),(R (R Z1234 u72 72) u96 96)⟩,⟨(R u76 Z2272 76),(R (R Z5836 u109 109) u127 127),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u57 Z3034 57),Z6913,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z678 u46 46),Z4968,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1497,Z5470,Z1497,Z1497⟩,⟨(R u104 Z2500 104),Z6052,(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨Z3335,Z7234,Z3335,Z3335⟩⟩,⟨⟨Z888,Z5142,Z888,Z888⟩,⟨Z1758,(R (R Z5606 u32 32) u96 96),Z1758,Z1758⟩,⟨Z2673,Z6356,Z2673,Z2673⟩,⟨Z3563,Z7572,Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z259,Z3801,Z259,Z259⟩,⟨Z1087,(R Z5287 u109 109),Z1087,Z1087⟩,⟨(R Z2131 u109 109),(R Z5760 u127 127),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u104 Z2920 104),Z6708,(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨(R Z517 u12 12),(R (R (R Z4439 u32 32) u96 96) u109 109),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u28 Z1302 28),(R (R Z5392 u90 90) u109 109),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u100 (R u76 Z2288 76) 100),(R Z5861 u127 127),(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,⟨Z3124,Z6976,Z3124,Z3124⟩⟩,⟨⟨(R u7 Z707 7),Z5006,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1566,Z5497,Z1566,Z1566⟩,⟨(R u121 Z2550 121),Z6108,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3388,Z7289,Z3388,Z3388⟩⟩,⟨⟨(R Z938 u23 23),Z5185,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u104 (R u100 Z1845 100) 104),(R (R Z5622 u32 32) u96 96),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨Z2735,Z6427,Z2735,Z2735⟩,⟨Z3596,Z7637,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3670,Z7776,(R u65 Z31 65)⟩,⟨(R u28 Z979 28),Z5215,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R (R (R Z1919 u69 69) u103 103) u109 109),(R (R (R Z5642 u32 32) u96 96) u127 127),(R (R (R Z1919 u69 69) u103 103) u109 109),(R (R (R Z1919 u69 69) u103 103) u109 109)⟩,⟨(R u62 Z2787 62),Z6508,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u7 Z311 7),Z3854,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨Z1123,(R Z5312 u127 127),Z1123,Z1123⟩,⟨Z2196,(R Z5788 u127 127),Z2196,Z2196⟩,⟨(R u121 Z2954 121),Z6835,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R (R u76 Z595 76) u92 92),(R Z4671 u127 127),(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨(R Z1388 u92 92),(R (R Z5417 u90 90) u127 127),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2409,Z5942,Z2409,Z2409⟩,⟨(R u126 Z3206 126),Z7033,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5087 u90 90) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1698 65),(R (R (R Z5520 u32 32) u96 96) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2613,Z6236,Z2613,Z2613⟩,⟨Z3470,(R Z7393 u116 116),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3733,Z7831,(R u65 Z63 65)⟩,⟨(R Z1019 u116 116),(R (R Z5240 u32 32) u96 96),(R Z1019 u116 116),(R Z1019 u116 116)⟩,⟨(R u104 Z1966 104),Z5715,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z2827,Z6600,Z2827,Z2827⟩⟩,⟨⟨(R u65 Z418 65),Z3880,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u87 Z1177 87),(R (R (R Z5342 u32 32) u90 90) u96 96),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2239,(R Z5816 u127 127),Z2239,Z2239⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6889,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R (R (R Z649 u69 69) u79 79) u109 109),(R Z4937 u90 90),(R (R (R Z649 u69 69) u79 79) u109 109),(R (R (R Z649 u69 69) u79 79) u109 109)⟩,⟨Z1459,(R (R Z5441 u32 32) u96 96),Z1459,Z1459⟩,⟨Z2454,Z6008,Z2454,Z2454⟩,⟨(R (R Z3315 u96 96) u127 127),Z7167,(R (R Z3315 u96 96) u127 127),(R (R Z3315 u96 96) u127 127)⟩⟩,⟨⟨(R u65 Z856 65),(R Z5114 u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1743,(R Z5583 u127 127),Z1743,Z1743⟩,⟨Z2658,(R Z6288 u116 116),Z2658,Z2658⟩,⟨Z3521,(R Z7477 u116 116),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3778,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R u87 Z1064 87),(R Z5267 u127 127),(R u87 Z1064 87),(R u87 Z1064 87)⟩,⟨(R u57 Z2086 57),(R Z5746 u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2878,Z6661,Z2878,Z2878⟩⟩,⟨⟨(R Z464 u12 12),(R (R (R Z4261 u32 32) u90 90) u96 96),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u57 Z1248 57),(R (R Z5372 u90 90) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u100 Z2276 100),(R Z5846 u127 127),(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R u121 Z3058 121),Z6926,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z687,(R (R Z4980 u32 32) u96 96),Z687,Z687⟩,⟨(R u62 Z1507 62),Z5477,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u57 Z2512 57),Z6060,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3352,Z7259,Z3352,Z3352⟩⟩,⟨⟨Z902,Z5150,Z902,Z902⟩,⟨Z1779,(R (R Z5610 u32 32) u96 96),Z1779,Z1779⟩,⟨Z2681,Z6377,Z2681,Z2681⟩,⟨Z3569,(R Z7603 u116 116),Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z270,Z3808,Z270,Z270⟩,⟨Z1098,Z5294,Z1098,Z1098⟩,⟨(R Z2157 u46 46),(R (R Z5767 u109 109) u127 127),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z2938 57),Z6725,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u76 Z523 76),(R (R Z4453 u32 32) u96 96),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u28 Z1342 28),(R Z5398 u90 90),(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨(R Z2316 u46 46),(R Z5865 u127 127),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6986,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u7 Z716 7),Z5054,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1578 u23 23) u32 32),Z5503,(R (R Z1578 u23 23) u32 32),(R (R Z1578 u23 23) u32 32)⟩,⟨Z2564,Z6128,Z2564,Z2564⟩,⟨Z3415,Z7316,Z3415,Z3415⟩⟩,⟨⟨Z945,Z5190,Z945,Z945⟩,⟨(R u104 (R u100 Z1851 100) 104),(R (R (R Z5626 u32 32) u96 96) u109 109),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨Z2744,(R Z6444 u116 116),Z2744,Z2744⟩,⟨Z3610,Z7667,Z3610,Z3610⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3632,Z7682,(R u1 Z7 1)⟩,⟨(R u87 Z954 87),(R (R (R Z5195 u32 32) u90 90) u96 96),(R u87 Z954 87),(R u87 Z954 87)⟩,⟨(R u104 (R u100 Z1862 100) 104),(R (R (R (R Z5631 u32 32) u96 96) u109 109) u127 127),(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨Z2767,Z6468,Z2767,Z2767⟩⟩,⟨⟨Z293,Z3825,Z293,Z293⟩,⟨Z1104,Z5300,Z1104,Z1104⟩,⟨Z2180,(R Z5773 u127 127),Z2180,Z2180⟩,⟨(R u57 Z2943 57),Z6773,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u76 Z574 76),(R (R (R Z4467 u32 32) u96 96) u127 127),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u28 Z1349 28),(R Z5405 u90 90),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u126 Z2388 126),(R Z5870 u127 127),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨(R u62 Z3192 62),Z7006,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u7 Z725 7),Z5068,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1663 1),(R Z5508 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2581,Z6172,Z2581,Z2581⟩,⟨Z3428,Z7349,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3682,Z7783,(R u1 Z36 1)⟩,⟨(R u28 Z984 28),(R Z5221 u127 127),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1924,(R (R Z5647 u32 32) u96 96),Z1924,Z1924⟩,⟨(R u126 Z2803 126),Z6532,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 Z337 7),Z3862,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1128,(R (R Z5319 u90 90) u109 109),Z1128,Z1128⟩,⟨Z2212,Z5797,Z2212,Z2212⟩,⟨(R u121 Z2959 121),Z6865,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z602,Z4904,Z602,Z602⟩,⟨Z1393,Z5429,Z1393,Z1393⟩,⟨Z2417,Z5968,Z2417,Z2417⟩,⟨Z3228,Z7064,Z3228,Z3228⟩⟩,⟨⟨(R u1 Z828 1),(R Z5094 u109 109),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1706,Z5557,Z1706,Z1706⟩,⟨Z2623,Z6260,Z2623,Z2623⟩,⟨Z3488,Z7428,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3741,Z7850,(R u65 Z68 65)⟩,⟨Z1030,(R (R Z5245 u32 32) u96 96),Z1030,Z1030⟩,⟨(R u7 Z1993 7),(R Z5726 u109 109),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2837,Z6616,Z2837,Z2837⟩⟩,⟨⟨(R u65 Z428 65),Z3885,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1204 u23 23) u32 32),(R (R (R Z5347 u32 32) u90 90) u96 96),(R (R Z1204 u23 23) u32 32),(R (R Z1204 u23 23) u32 32)⟩,⟨Z2245,(R Z5828 u109 109),Z2245,Z2245⟩,⟨(R u57 Z3021 57),Z6895,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z654,(R (R Z4953 u32 32) u96 96),Z654,Z654⟩,⟨Z1472,Z5459,Z1472,Z1472⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z6030,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3321,Z7196,Z3321,Z3321⟩⟩,⟨⟨Z873,(R (R Z5120 u32 32) u96 96),Z873,Z873⟩,⟨(R u100 Z1751 100),(R (R Z5599 u32 32) u96 96),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R Z2663 u116 116),Z6308,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3531,Z7506,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z3786,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨Z1078,Z5274,Z1078,Z1078⟩,⟨(R u57 Z2099 57),(R Z5751 u127 127),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R Z2899 u40 40) u64 64),Z6692,(R (R Z2899 u40 40) u64 64),(R (R Z2899 u40 40) u64 64)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4365 u127 127),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u121 Z1280 121),(R (R Z5381 u90 90) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u76 Z2281 76),(R Z5852 u127 127),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u28 Z3091 28),Z6942,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨Z696,(R (R Z4985 u32 32) u96 96),Z696,Z696⟩,⟨(R u62 Z1520 62),(R Z5484 u109 109),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u121 Z2535 121),Z6079,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3373,(R Z7276 u116 116),Z3373,Z3373⟩⟩,⟨⟨(R Z912 u90 90),(R Z5168 u109 109),(R Z912 u90 90),(R Z912 u90 90)⟩,⟨(R Z1790 u36 36),(R (R Z5615 u32 32) u96 96),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2720,Z6404,Z2720,Z2720⟩,⟨Z3585,Z7615,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3645,Z7706,(R u1 Z15 1)⟩,⟨Z970,(R Z5205 u90 90),Z970,Z970⟩,⟨Z1885,(R (R Z5635 u32 32) u96 96),Z1885,Z1885⟩,⟨Z2772,Z6472,Z2772,Z2772⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z3829,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1113,Z5305,Z1113,Z1113⟩,⟨Z2187,Z5781,Z2187,Z2187⟩,⟨(R u57 Z2947 57),Z6793,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 Z581 76),(R Z4591 u109 109),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1358,(R Z5410 u90 90),Z1358,Z1358⟩,⟨(R u126 Z2394 126),Z5890,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨(R u126 Z3198 126),Z7021,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R (R Z779 u12 12) u32 32),(R Z5072 u127 127),(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨(R u1 Z1677 1),(R (R (R Z5513 u32 32) u96 96) u109 109),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2596,Z6188,Z2596,Z2596⟩,⟨Z3445,Z7371,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3712,Z7791,(R u1 Z40 1)⟩,⟨Z989,Z5231,Z989,Z989⟩,⟨(R Z1949 u46 46),(R (R (R Z5651 u32 32) u96 96) u127 127),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u126 Z2812 126),Z6579,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z387,Z3873,Z387,Z387⟩,⟨(R u87 (R u71 Z1165 71) 87),(R Z5325 u90 90),(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨Z2230,Z5809,Z2230,Z2230⟩,⟨(R u121 Z2963 121),Z6878,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z620,Z4917,Z620,Z620⟩,⟨(R u28 Z1409 28),(R (R Z5434 u32 32) u96 96),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2426,Z5988,Z2426,Z2426⟩,⟨(R Z3232 u64 64),Z7101,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u65 Z843 65),Z5100,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1720,(R (R Z5565 u109 109) u127 127),Z1720,Z1720⟩,⟨Z2632,Z6270,Z2632,Z2632⟩,⟨Z3500,Z7455,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z87,Z3757,Z87,Z87⟩,⟨(R Z1047 u23 23),(R Z5260 u109 109),(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨(R Z1998 u40 40),Z5736,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R Z2850 u23 23),Z6628,(R Z2850 u23 23),(R Z2850 u23 23)⟩⟩,⟨⟨Z440,Z4197,Z440,Z440⟩,⟨(R u87 Z1212 87),(R (R (R (R Z5351 u32 32) u90 90) u96 96) u127 127),(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2269,(R Z5833 u109 109),Z2269,Z2269⟩,⟨(R u57 Z3031 57),Z6900,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z666,Z4962,Z666,Z666⟩,⟨Z1490,(R Z5463 u127 127),Z1490,Z1490⟩,⟨(R u104 Z2488 104),Z6044,(R u104 Z2488 104),(R u104 Z2488 104)⟩,⟨Z3326,Z7220,Z3326,Z3326⟩⟩,⟨⟨Z882,(R (R Z5124 u32 32) u96 96),Z882,Z882⟩,⟨Z1755,(R (R Z5603 u32 32) u96 96),Z1755,Z1755⟩,⟨Z2668,Z6340,Z2668,Z2668⟩,⟨Z3547,Z7553,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3795,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1082,Z5282,Z1082,Z1082⟩,⟨(R u121 Z2119 121),Z5757,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2908,Z6700,Z2908,Z2908⟩⟩,⟨⟨Z493,(R (R Z4431 u32 32) u96 96),Z493,Z493⟩,⟨(R u28 Z1291 28),(R Z5388 u90 90),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u100 Z2285 100),Z5857,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R Z3120 u92 92),Z6967,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨Z702,(R (R Z4989 u32 32) u96 96),Z702,Z702⟩,⟨(R (R Z1547 u90 90) u96 96),Z5490,(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u121 Z2544 121),(R Z6095 u116 116),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3384,Z7282,Z3384,Z3384⟩⟩,⟨⟨(R Z916 u90 90),Z5180,(R Z916 u90 90),(R Z916 u90 90)⟩,⟨(R u100 Z1799 100),(R (R Z5619 u32 32) u96 96),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2726,Z6424,Z2726,Z2726⟩,⟨Z3593,Z7622,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3663,Z7722,(R u65 Z21 65)⟩,⟨Z976,Z5211,Z976,Z976⟩,⟨Z1895,(R (R Z5639 u32 32) u96 96),Z1895,Z1895⟩,⟨(R u62 Z2781 62),Z6492,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z304 7),Z3837,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1118,(R Z5309 u127 127),Z1118,Z1118⟩,⟨Z2191,(R Z5785 u127 127),Z2191,Z2191⟩,⟨(R u121 Z2951 121),(R Z6816 u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u76 Z590 76),(R Z4623 u109 109),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1384,(R (R Z5414 u90 90) u127 127),Z1384,Z1384⟩,⟨Z2404,Z5918,Z2404,Z2404⟩,⟨(R u126 Z3202 126),Z7026,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u76 Z797 76),(R Z5079 u90 90),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u65 Z1692 65),(R (R Z5517 u32 32) u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2610 u116 116),Z6212,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3456,(R Z7386 u116 116),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3719,(R Z7828 u116 116),(R u1 Z44 1)⟩,⟨Z1008,(R (R Z5237 u32 32) u96 96),Z1008,Z1008⟩,⟨Z1957,Z5712,Z1957,Z1957⟩,⟨(R u126 Z2818 126),Z6592,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u1 Z404 1),Z3877,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u87 (R u71 Z1172 71) 87),(R Z5338 u90 90),(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨Z2236,(R Z5813 u127 127),Z2236,Z2236⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6886,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z631,Z4934,Z631,Z631⟩,⟨Z1447,(R (R Z5438 u32 32) u96 96),Z1447,Z1447⟩,⟨(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127),Z6005,(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127),(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127)⟩,⟨(R u126 Z3301 126),Z7141,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u65 Z851 65),Z5110,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1735 u36 36),Z5578,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2651,Z6279,Z2651,Z2651⟩,⟨Z3506,Z7470,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3763,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1054,Z5264,Z1054,Z1054⟩,⟨(R u104 (R u100 Z2073 100) 104),(R Z5742 u127 127),(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R u87 Z2858 87),(R Z6648 u116 116),(R u87 Z2858 87),(R u87 Z2858 87)⟩⟩,⟨⟨Z460,Z4239,Z460,Z460⟩,⟨Z1235,(R Z5369 u90 90),Z1235,Z1235⟩,⟨(R u100 Z2273 100),(R (R Z5837 u109 109) u127 127),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u121 Z3046 121),Z6916,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z679,(R Z4971 u109 109),Z679,Z679⟩,⟨Z1498,(R Z5472 u127 127),Z1498,Z1498⟩,⟨Z2503,Z6056,Z2503,Z2503⟩,⟨Z3337,Z7242,Z3337,Z3337⟩⟩,⟨⟨Z891,Z5144,Z891,Z891⟩,⟨Z1763,(R (R (R Z5607 u32 32) u96 96) u127 127),Z1763,Z1763⟩,⟨Z2675,Z6360,Z2675,Z2675⟩,⟨Z3564,Z7582,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z267,Z3803,Z267,Z267⟩,⟨Z1088,(R Z5288 u109 109),Z1088,Z1088⟩,⟨Z2136,(R Z5761 u109 109),Z2136,Z2136⟩,⟨(R u104 Z2924 104),(R Z6710 u116 116),(R u104 Z2924 104),(R u104 Z2924 104)⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4443 u32 32) u96 96),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1305,(R (R Z5393 u90 90) u109 109),Z1305,Z1305⟩,⟨Z2308,(R Z5862 u127 127),Z2308,Z2308⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6978,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u7 Z710 7),Z5010,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1569,Z5499,Z1569,Z1569⟩,⟨(R u121 Z2551 121),Z6112,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3390,Z7301,Z3390,Z3390⟩⟩,⟨⟨(R Z940 u23 23),Z5187,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u100 Z1846 100),(R (R Z5623 u32 32) u96 96),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2740,Z6428,Z2740,Z2740⟩,⟨Z3606,Z7654,Z3606,Z3606⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3671,Z7778,(R u65 Z32 65)⟩,⟨Z980,Z5217,Z980,Z980⟩,⟨(R (R Z1920 u69 69) u103 103),(R (R Z5643 u32 32) u96 96),(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,⟨(R u62 Z2789 62),Z6512,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z315 7),Z3858,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1124,(R (R (R Z5314 u32 32) u90 90) u96 96),Z1124,Z1124⟩,⟨Z2198,(R Z5790 u109 109),Z2198,Z2198⟩,⟨(R u121 Z2955 121),Z6850,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R Z4707 u127 127),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R Z1389 u92 92),(R (R Z5418 u32 32) u96 96),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2411,Z5950,Z2411,Z2411⟩,⟨(R u126 Z3207 126),Z7035,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u1 Z817 1),Z5088,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1700 65),(R Z5534 u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2617,Z6240,Z2617,Z2617⟩,⟨Z3471,(R Z7397 u116 116),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3735,Z7837,(R u65 Z64 65)⟩,⟨(R (R Z1020 u92 92) u116 116),(R (R Z5241 u32 32) u96 96),(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨Z1968,(R Z5716 u127 127),Z1968,Z1968⟩,⟨Z2828,Z6602,Z2828,Z2828⟩⟩,⟨⟨(R u65 Z421 65),Z3881,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1182,(R (R (R Z5343 u32 32) u90 90) u96 96),Z1182,Z1182⟩,⟨Z2240,(R Z5818 u109 109),Z2240,Z2240⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6890,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R (R Z650 u69 69) u109 109),(R (R (R Z4939 u32 32) u90 90) u96 96),(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,⟨Z1461,(R (R (R Z5442 u32 32) u96 96) u127 127),Z1461,Z1461⟩,⟨Z2461,Z6016,Z2461,Z2461⟩,⟨Z3317,Z7179,Z3317,Z3317⟩⟩,⟨⟨Z859,(R (R Z5116 u32 32) u96 96),Z859,Z859⟩,⟨Z1744,Z5584,Z1744,Z1744⟩,⟨Z2659,Z6292,Z2659,Z2659⟩,⟨Z3522,Z7478,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3780,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1067,Z5268,Z1067,Z1067⟩,⟨(R u57 Z2089 57),Z5747,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2879,Z6664,Z2879,Z2879⟩⟩,⟨⟨(R u76 Z467 76),(R (R (R Z4263 u32 32) u90 90) u96 96),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u121 Z1274 121),(R Z5373 u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u100 (R u76 Z2277 76) 100),Z5847,(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,⟨(R u121 Z3059 121),Z6928,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z689,(R (R Z4981 u32 32) u96 96),Z689,Z689⟩,⟨(R u62 Z1509 62),Z5478,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u57 Z2518 57),Z6068,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3353,Z7261,Z3353,Z3353⟩⟩,⟨⟨Z903,Z5155,Z903,Z903⟩,⟨Z1782,(R (R Z5611 u32 32) u96 96),Z1782,Z1782⟩,⟨Z2684,Z6379,Z2684,Z2684⟩,⟨Z3570,Z7604,Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z271,Z3809,Z271,Z271⟩,⟨Z1100,Z5295,Z1100,Z1100⟩,⟨(R Z2159 u46 46),Z5769,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z2939 57),(R Z6729 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u76 Z529 76),(R (R Z4455 u32 32) u96 96),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u28 Z1343 28),(R Z5399 u90 90),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R Z2318 u46 46),Z5866,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6988,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u7 Z719 7),(R Z5057 u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1579 u23 23),Z5504,(R Z1579 u23 23),(R Z1579 u23 23)⟩,⟨Z2567,Z6136,Z2567,Z2567⟩,⟨Z3422,Z7326,Z3422,Z3422⟩⟩,⟨⟨Z947,(R Z5191 u127 127),Z947,Z947⟩,⟨(R u100 Z1853 100),(R (R (R Z5627 u32 32) u96 96) u109 109),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2757,Z6448,Z2757,Z2757⟩,⟨Z3611,Z7674,Z3611,Z3611⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42190 ok42190)
