import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s41861 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260685) (lf 8781415875692177211418) (lf 90117)) (node (lf 15235063971) (lf 14227767307) (lf 15235063971) (lf 15235063971)) (node (lf 8338874188302428700867) (lf 8412670159695316156468) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332287299617) (lf 1103469879702585366) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 918820095555379338) (lf 3391797) (lf 7969786163542802956324) (lf 918820095555379338)) (node (lf 129204361715875) (lf 1144042957273284714) (lf 129204361715875) (lf 129204361715875)) (node (lf 15772246211) (lf 7822338323837052616762) (lf 15772246211) (lf 15772246211)) (node (lf 1892581) (lf 7969732104954111623176) (lf 1892581) (lf 1892581))) (node (node (lf 12013756563) (lf 3342687) (lf 8191291221909447508030) (lf 12013756563)) (node (lf 11216124826914795126800) (lf 1080949680529866780) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 123709085556881) (lf 8412670172889455689804) (lf 123709085556881) (lf 123709085556881)) (node (lf 9372026984762366017710) (lf 7674611223571009454092) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 18143888236565) (lf 117656804573195) (lf 18143888236565) (lf 18143888236565)) (node (lf 171531867439144) (lf 8412535047308448284716) (lf 171531867439144) (lf 171531867439144)) (node (lf 1777753) (lf 1053968764695822438) (lf 1777753) (lf 1777753)) (node (lf 17114783927) (lf 7305631311597431685142) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 1597579) (lf 3326231) (lf 7674755346455666966554) (lf 1597579)) (node (lf 125906229502117) (lf 16107233392) (lf 125906229502117) (lf 125906229502117)) (node (lf 15369609413) (lf 8634103146174271488052) (lf 15369609413) (lf 15369609413)) (node (lf 6913040483) (lf 792723702625468452) (lf 6913040483) (lf 6913040483))) (node (node (lf 1187979) (lf 3244351) (lf 8191327237512327004198) (lf 1187979)) (node (lf 33538124849165) (lf 8633886960198017777692) (lf 33538124849165) (lf 33538124849165)) (node (lf 112713566560397) (lf 9371999934020294885434) (lf 112713566560397) (lf 112713566560397)) (node (lf 131407411962059) (lf 7969849198544423469064) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 117110136348821) (lf 3391851) (lf 8781623065464292442182) (lf 117110136348821)) (node (lf 12148170899) (lf 1035927976698888232) (lf 12148170899) (lf 12148170899)) (node (lf 14430134419) (lf 8412679184486756958292) (lf 14430134419) (lf 14430134419)) (node (lf 16175177937) (lf 8781587004781436207116) (lf 16175177937) (lf 16175177937))) (node (node (lf 87971467575436) (lf 1080949679992307723) (lf 87971467575436) (lf 87971467575436)) (node (lf 104466155389082) (lf 139649520484396) (lf 104466155389082) (lf 104466155389082)) (node (lf 1843417) (lf 1103489669972656136) (lf 1843417) (lf 1843417)) (node (lf 2007277) (lf 7969759134248457289750) (lf 2007277) (lf 2007277)))) (node (node (node (lf 188423) (lf 3293473) (lf 8191147090228696973344) (lf 188423)) (node (lf 100617059360931) (lf 1008922873824018516) (lf 100617059360931) (lf 100617059360931)) (node (lf 127008023044291) (lf 123157516910646) (lf 127008023044291) (lf 127008023044291)) (node (lf 13134604253569890156580) (lf 1103500667370799146) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 1140957193) (lf 3195211) (lf 8781541985277836836906) (lf 1140957193)) (node (lf 1062946280693907620) (lf 116558702215196) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6375989319) (lf 131955623329876) (lf 6375989319) (lf 6375989319)) (node (lf 15906676941) (lf 8191020978444014092300) (lf 15906676941) (lf 15906676941))) (node (node (lf 7896026205551422750854) (lf 3506545) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 134152566751380) (lf 15704342568) (lf 134152566751380) (lf 134152566751380)) (node (lf 1098997070630109332) (lf 1053958869091172436) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 2023669) (lf 7010555462912068419604) (lf 2023669) (lf 2023669))) (node (node (lf 12819112095) (lf 954857684640038923) (lf 12819112095) (lf 12819112095)) (node (lf 11732696719070832476190) (lf 1053936878858616876) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 1826911) (lf 1103475376589717516) (lf 1826911) (lf 1826911)) (node (lf 140204310257855) (lf 7453367393773962166294) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 352267) (lf 3244331) (lf 8191291205416773091360) (lf 352267)) (node (lf 26940786647049) (lf 1144031961552699403) (lf 26940786647049) (lf 26940786647049)) (node (lf 1613961) (lf 8486466144289054965814) (lf 1613961) (lf 1613961)) (node (lf 15504007335) (lf 972891876976427088) (lf 15504007335) (lf 15504007335))) (node (node (lf 14026940553) (lf 3391829) (lf 8191246178216592326704) (lf 14026940553)) (node (lf 11879702695) (lf 8265096193911231774748) (lf 11879702695) (lf 11879702695)) (node (lf 62128917192781) (lf 126459138850916) (lf 62128917192781) (lf 62128917192781)) (node (lf 110621361574202983892762670) (lf 7010483400919983849484) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 118757994430600) (lf 3391869) (lf 118757994430600) (lf 118757994430600)) (node (lf 105015642742935) (lf 125352379449384) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610110881943) (lf 1144031961552978006) (lf 122610110881943) (lf 122610110881943)) (node (lf 2007269) (lf 8191291198819703324692) (lf 2007269) (lf 2007269))) (node (node (lf 10805813393) (lf 1053941277911760948) (lf 10805813393) (lf 10805813393)) (node (lf 1597507) (lf 117659824472116) (lf 1597507) (lf 1597507)) (node (lf 140202833862863) (lf 720657312494387220) (lf 140202833862863) (lf 140202833862863)) (node (lf 3260675) (lf 7305631313796454940698) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 155659) (lf 3260687) (lf 7969786158045244817434) (lf 155659)) (node (lf 12013887651) (lf 14362435670) (lf 12013887651) (lf 12013887651)) (node (lf 55530505150469) (lf 954862085102796852) (lf 55530505150469) (lf 55530505150469)) (node (lf 12986944727638820388896) (lf 1103469879971020826) (lf 12986944727638820388896) (lf 12986944727638820388896))) (node (node (lf 139275) (lf 3522869) (lf 7010555472807673069606) (lf 139275)) (node (lf 8633859947400709554314) (lf 954848888546983964) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 51132727140427) (lf 8634031091878768312378) (lf 51132727140427) (lf 51132727140427)) (node (lf 1925227) (lf 7453232278088559411208) (lf 1925227) (lf 1925227))) (node (node (lf 46732801187861) (lf 3514795) (lf 8781541999571487998020) (lf 46732801187861)) (node (lf 97318457409680) (lf 1008900880973791272) (lf 97318457409680) (lf 97318457409680)) (node (lf 16174948497) (lf 954875279242330188) (lf 16174948497) (lf 16174948497)) (node (lf 9372022478413690945710) (lf 7305703363693911605260) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 18143888187405) (lf 774704900767711243) (lf 18143888187405) (lf 18143888187405)) (node (lf 34638576115755) (lf 8412553061706957799468) (lf 34638576115755) (lf 34638576115755)) (node (lf 66526963769429) (lf 1144042956669255786) (lf 66526963769429) (lf 66526963769429)) (node (lf 1144050110474928310) (lf 8191075027137100775446) (lf 1144050110474928310) (lf 1144050110474928310)))) (node (node (node (lf 873787397950750854) (lf 3277083) (lf 8191327230915257237530) (lf 873787397950750854)) (node (lf 1026919682631049378) (lf 1106040) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1630279) (lf 1035926878395613236) (lf 1630279) (lf 1630279)) (node (lf 15772459235) (lf 1103492970386636836) (lf 15772459235) (lf 15772459235))) (node (node (lf 1695889) (lf 3547567) (lf 7305703380186586021930) (lf 1695889)) (node (lf 11068316686594672459788) (lf 100066027552796) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 936861435992506508) (lf 123158993305676) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1071986469458690250) (lf 5682263784414951669772) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 10256632915856606773254) (lf 3539307) (lf 8781623067663315697738) (lf 10256632915856606773254)) (node (lf 12550824099) (lf 954865381221548072) (lf 12550824099) (lf 12550824099)) (node (lf 48933972369477) (lf 8486511196778003169364) (lf 48933972369477) (lf 48933972369477)) (node (lf 16174948529) (lf 7674521155976508391444) (lf 16174948529) (lf 16174948529))) (node (node (lf 2214846491) (lf 98965106622504) (lf 2214846491) (lf 2214846491)) (node (lf 4094124077) (lf 7896161321232462676012) (lf 4094124077) (lf 4094124077)) (node (lf 14161633435) (lf 1103500665089097736) (lf 14161633435) (lf 14161633435)) (node (lf 14093884496544902529118) (lf 7305703369191469744150) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1237127) (lf 3260709) (lf 8191210140623480274976) (lf 1237127)) (node (lf 819750800901554310) (lf 1053958870097805396) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1630405) (lf 131953610063926) (lf 1630405) (lf 1630405)) (node (lf 15906676901) (lf 1071953476190060592) (lf 15906676901) (lf 15906676901))) (node (node (lf 2214731785) (lf 3375437) (lf 7969930282029413957674) (lf 2214731785)) (node (lf 1433647) (lf 126454307012636) (lf 1433647) (lf 1433647)) (node (lf 14027448519) (lf 125358687682646) (lf 14027448519) (lf 14027448519)) (node (lf 1957999) (lf 7453160222693544607756) (lf 1957999) (lf 1957999))) (node (node (lf 10805764233) (lf 3473779) (lf 10805764233) (lf 10805764233)) (node (lf 4228309043) (lf 954875276826345512) (lf 4228309043) (lf 4228309043)) (node (lf 1761367) (lf 8634085150467459645526) (lf 1761367) (lf 1761367)) (node (lf 2023651) (lf 7231979442191768993812) (lf 2023651) (lf 2023651))) (node (node (lf 14966579355) (lf 1080958476085461003) (lf 14966579355) (lf 14966579355)) (node (lf 105015911309471) (lf 100067638165556) (lf 105015911309471) (lf 105015911309471)) (node (lf 12913288357932668993614) (lf 1103486371706159116) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 1153061708849987774) (lf 7674737329858134196246) (lf 1153061708849987774) (lf 1153061708849987774)))) (node (node (node (lf 1400971) (lf 3375405) (lf 6494001601647080685604) (lf 1400971)) (node (lf 1400875) (lf 1080987064931844192) (lf 1400875) (lf 1400875)) (node (lf 972891882010476680) (lf 9371972910223507357750) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 16577781959) (lf 1103512765085892696) (lf 16577781959) (lf 16577781959))) (node (node (lf 7674638256168252833928) (lf 3539285) (lf 8781587024572645507120) (lf 7674638256168252833928)) (node (lf 12819226795) (lf 8855392004271011168284) (lf 12819226795) (lf 12819226795)) (node (lf 12396716465226540220432) (lf 139653278580836) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 132507192090799) (lf 7969714092754625363980) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10404224882845128286218) (lf 3506557) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 855784546461073558) (lf 1080992560946429992) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 122609976631447) (lf 9371972933313251541088) (lf 122609976631447) (lf 122609976631447)) (node (lf 8523817079) (lf 5903651740395191353366) (lf 8523817079) (lf 8523817079))) (node (node (lf 1008894837821505680) (lf 12214255623) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 5570617411) (lf 128654940913716) (lf 5570617411) (lf 5570617411)) (node (lf 14967038111) (lf 1103478675661520916) (lf 14967038111) (lf 14967038111)) (node (lf 3482023) (lf 8781370839695903424538) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 548883) (lf 3195157) (lf 8191210137324945391642) (lf 548883)) (node (lf 29140078370853) (lf 15301927012) (lf 29140078370853) (lf 29140078370853)) (node (lf 11953940565911115702276) (lf 8634040095779488186420) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 123710025113761) (lf 1103472079396962336) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 253963) (lf 3277113) (lf 7231979452087373643814) (lf 253963)) (node (lf 1417261) (lf 7822194192156302082076) (lf 1417261) (lf 1417261)) (node (lf 44535388872717) (lf 8412724206189379584058) (lf 44535388872717) (lf 44535388872717)) (node (lf 13355992209000575549482) (lf 6494019600652427411464) (lf 13355992209000575549482) (lf 13355992209000575549482))) (node (node (lf 10537312403) (lf 3457381) (lf 8781587035567761784900) (lf 10537312403)) (node (lf 131953275011216) (lf 918833285130780712) (lf 131953275011216) (lf 131953275011216)) (node (lf 5839167571) (lf 8855446073854818779212) (lf 5839167571) (lf 5839167571)) (node (lf 202317723713584) (lf 7674701295563557027852) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 85837127663780156267462668) (lf 954848891969896476) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 94905178124558541550665754) (lf 116559775957036) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14564384981) (lf 1103463281693196296) (lf 14564384981) (lf 14564384981)) (node (lf 1007723) (lf 7231871356900223533078) (lf 1007723) (lf 1007723)))) (node (node (node (lf 4630585349) (lf 3440925) (lf 7453232291282698944544) (lf 4630585349)) (node (lf 56628003282983) (lf 17046683659) (lf 56628003282983) (lf 56628003282983)) (node (lf 12027736550504854511622) (lf 1144013269855305780) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 15504007363) (lf 1103503965503078436) (lf 15504007363) (lf 15504007363))) (node (node (lf 1302663) (lf 3293509) (lf 7969849217236121141290) (lf 1302663)) (node (lf 95119232770189) (lf 8412535038512355262492) (lf 95119232770189) (lf 95119232770189)) (node (lf 1695823) (lf 131955086458956) (lf 1695823) (lf 1695823)) (node (lf 1071985919098699946) (lf 6272559594774731063308) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 84023517546408279781031942) (lf 3285391) (lf 8781650096957661364312) (lf 84023517546408279781031942)) (node (lf 3557187605) (lf 102262634922024) (lf 3557187605) (lf 3557187605)) (node (lf 51133264076821) (lf 9371954912317672259668) (lf 51133264076821) (lf 51133264076821)) (node (lf 974931) (lf 7010483405318030360596) (lf 974931) (lf 974931))) (node (node (lf 2080595991) (lf 1138728) (lf 2080595991) (lf 2080595991)) (node (lf 4094009373) (lf 954857687056285740) (lf 4094009373) (lf 4094009373)) (node (lf 14094516378) (lf 666609718516678668) (lf 14094516378) (lf 14094516378)) (node (lf 141304358953199) (lf 8781442895090918227990) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 9740061023700435124228) (lf 3227943) (lf 8191237162221244547104) (lf 9740061023700435124228)) (node (lf 8486322024707295297670) (lf 116557561659476) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14027382921) (lf 7896125297933001785398) (lf 14027382921) (lf 14027382921)) (node (lf 61029808365639) (lf 1103500669115629636) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 5436088337) (lf 3490125) (lf 7305766433879904206896) (lf 5436088337)) (node (lf 7449485359) (lf 139648446742556) (lf 7449485359) (lf 7449485359)) (node (lf 14966972619) (lf 14362280022) (lf 14966972619) (lf 14966972619)) (node (lf 69826572574799) (lf 6272586616372495335436) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 14563942549) (lf 3408249) (lf 14563942549) (lf 14563942549)) (node (lf 4228309015) (lf 1008922871206674472) (lf 4228309015) (lf 4228309015)) (node (lf 48934106488855) (lf 1026938370838528086) (lf 48934106488855) (lf 48934106488855)) (node (lf 1859763) (lf 7674728321559367811092) (lf 1859763) (lf 1859763))) (node (node (lf 1318945) (lf 837768496066019380) (lf 1318945) (lf 1318945)) (node (lf 140200551833775) (lf 819754096281436212) (lf 140200551833775) (lf 140200551833775)) (node (lf 12913288357382309134366) (lf 909804098797781004) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 17249067233) (lf 7969930271034297679894) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 80999653353768227677749252) (lf 3506477) (lf 7231889378995314442276) (lf 80999653353768227677749252)) (node (lf 90068884532267569981440010) (lf 1080989262411497483) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12175328513094792527882) (lf 117660227125306) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 131407143526567) (lf 6493929528659879837704) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1812127763) (lf 3490135) (lf 7969876249829001691198) (lf 1812127763)) (node (lf 16040583343) (lf 8412724189696705167388) (lf 16040583343) (lf 16040583343)) (node (lf 132505178595533) (lf 139653412798566) (lf 132505178595533) (lf 132505178595533)) (node (lf 140203773485287) (lf 7453223273088327909388) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 102814874558611) (lf 3408255) (lf 102814874558611) (lf 102814874558611)) (node (lf 1107989974220062870) (lf 139646433427496) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 135804653068439) (lf 9371999954911015813216) (lf 135804653068439) (lf 135804653068439)) (node (lf 8523800679) (lf 7969687076654419230742) (lf 8523800679) (lf 8523800679))) (node (node (lf 3422855203) (lf 1008906381418037302) (lf 3422855203) (lf 3422855203)) (node (lf 13624713411) (lf 7822338320538517733428) (lf 13624713411) (lf 13624713411)) (node (lf 9371954918370892693662) (lf 1103492969312894996) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3211529) (lf 7969741122048971030554) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1335431) (lf 3211543) (lf 7453376403172240179226) (lf 1335431)) (node (lf 88253503491431971867082756) (lf 15435874315) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 117111747289283) (lf 8634085131775761973300) (lf 117111747289283) (lf 117111747289283)) (node (lf 1153045214564909216) (lf 1103503965234642976) (lf 1153045214564909216) (lf 1153045214564909216))) (node (node (lf 385055) (lf 3473723) (lf 7969876236634862157862) (lf 385055)) (node (lf 33538124898341) (lf 98966515908636) (lf 33538124898341) (lf 33538124898341)) (node (lf 12249052438445024641036) (lf 8634103149472806371386) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 131407546245347) (lf 7453277314084833198088) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 117110136283283) (lf 3408231) (lf 8781560015069509140550) (lf 117110136283283)) (node (lf 3959873587) (lf 1080962874132037672) (lf 3959873587) (lf 3959873587)) (node (lf 14295916739) (lf 1035940072535146572) (lf 14295916739) (lf 14295916739)) (node (lf 16175194321) (lf 7969903243938975268876) (lf 16175194321) (lf 16175194321))) (node (node (lf 86322065875085) (lf 1026906483658555403) (lf 86322065875085) (lf 86322065875085)) (node (lf 105015911211163) (lf 126455380754476) (lf 105015911211163) (lf 105015911211163)) (node (lf 1777879) (lf 1103472077786349576) (lf 1777879) (lf 1777879)) (node (lf 761917) (lf 6494019608349008805910) (lf 761917) (lf 761917)))) (node (node (node (lf 4630683653) (lf 3178785) (lf 8191120068630932701216) (lf 4630683653)) (node (lf 88859811084653856798556166) (lf 1053954470104891403) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15503777987) (lf 837769594302578742) (lf 15503777987) (lf 15503777987)) (node (lf 8634112179769926238370) (lf 972868787232243750) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1695903) (lf 3260743) (lf 8191237167718802685994) (lf 1695903)) (node (lf 130304007577765) (lf 8412553052910864777244) (lf 130304007577765) (lf 130304007577765)) (node (lf 7449747535) (lf 123159530176596) (lf 7449747535) (lf 7449747535)) (node (lf 15906726061) (lf 7305577262904345001996) (lf 15906726061) (lf 15906726061))) (node (node (lf 14429708439) (lf 3408241) (lf 14429708439) (lf 14429708439)) (node (lf 3557072917) (lf 14362001448) (lf 3557072917) (lf 3557072917)) (node (lf 102762974726248130400632852) (lf 1026937271326900308) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 811091) (lf 6493992585651732906004) (lf 811091) (lf 811091))) (node (node (lf 6375596055) (lf 819749693805658123) (lf 6375596055) (lf 6375596055)) (node (lf 69823216705567) (lf 8634085127377715462188) (lf 69823216705567) (lf 69823216705567)) (node (lf 6510321693) (lf 1103466580496564236) (lf 6510321693) (lf 6510321693)) (node (lf 141304358887615) (lf 7674701301061115166742) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1188972292932182022) (lf 3408169) (lf 8781541979780278698016) (lf 1188972292932182022)) (node (lf 3288670247) (lf 1008923973604081750) (lf 3288670247) (lf 3288670247)) (node (lf 14564335813) (lf 8412670160794827784246) (lf 14564335813) (lf 14564335813)) (node (lf 13208400242012121219142) (lf 1103500669518282826) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 11879456909) (lf 3244369) (lf 7969876242132420296752) (lf 11879456909)) (node (lf 4228243495) (lf 8633995046589074866204) (lf 4228243495) (lf 4228243495)) (node (lf 16040845519) (lf 128657893703776) (lf 16040845519) (lf 16040845519)) (node (lf 69826438291535) (lf 7674539165976971395084) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 972865490509791368) (lf 3506553) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 34638307581975) (lf 1026938369496236072) (lf 34638307581975) (lf 34638307581975)) (node (lf 103367511432038939215151174) (lf 1053959968602800214) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 991349) (lf 8781541973183208931348) (lf 991349) (lf 991349))) (node (node (lf 1297089471455674384) (lf 954862086109429812) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 1144019321196298398) (lf 8633913994989921583156) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 15101321375) (lf 1103512759985618956) (lf 15101321375) (lf 15101321375)) (node (lf 3187075) (lf 8781623039076013375510) (lf 3187075) (lf 3187075)))) (node (node (node (lf 112710479126669) (lf 3244337) (lf 8191120070829955956772) (lf 112710479126669)) (node (lf 102815948431523) (lf 1080990363466727526) (lf 102815948431523) (lf 102815948431523)) (node (lf 129206375243971) (lf 128655343566906) (lf 129206375243971) (lf 129206375243971)) (node (lf 131407143297191) (lf 6125057697579801018376) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 14161191059) (lf 3244383) (lf 8191246185913173721150) (lf 14161191059)) (node (lf 62125695672361) (lf 8634103132980131954716) (lf 62125695672361) (lf 62125695672361)) (node (lf 15101206733) (lf 16107110512) (lf 15101206733) (lf 15101206733)) (node (lf 140203773485231) (lf 7969741114352389636108) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 12550660251) (lf 85770966892555) (lf 12550660251) (lf 12550660251)) (node (lf 8120623145) (lf 8633886968994110799916) (lf 8120623145) (lf 8120623145)) (node (lf 9076798002144061571222) (lf 1053967665184194660) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986798647) (lf 6272613643467817746454) (lf 7986798647) (lf 7986798647))) (node (node (lf 87650737709102135901454371) (lf 1080966172666970123) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 14161600707) (lf 918833288083767348) (lf 14161600707) (lf 14161600707)) (node (lf 53332690018385) (lf 1103503964429336596) (lf 53332690018385) (lf 53332690018385)) (node (lf 3326217) (lf 7453250302382673575962) (lf 3326217) (lf 3326217)))))) (node (node (node (node (node (lf 155653) (lf 3162383) (lf 7231916395095520575514) (lf 155653)) (node (lf 11476983971) (lf 14228217940) (lf 11476983971) (lf 11476983971)) (node (lf 1613893) (lf 8486457135990288580660) (lf 1613893) (lf 1613893)) (node (lf 12986944728738600517712) (lf 1103472078725873686) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 918828891648401546) (lf 3424565) (lf 7969849213937586257956) (lf 918828891648401546)) (node (lf 129205167055019) (lf 1144046255808168048) (lf 129205167055019) (lf 129205167055019)) (node (lf 8634004080183119200394) (lf 8412634134196832010298) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1974503) (lf 6272640657369000624136) (lf 1974503) (lf 1974503))) (node (node (lf 14161240211) (lf 3408225) (lf 8191327250706466537534) (lf 14161240211)) (node (lf 11216124826914795094032) (lf 11543085096) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 132505178579089) (lf 8486457149184428113996) (lf 132505178579089) (lf 132505178579089)) (node (lf 8855513644349823500462) (lf 7969759128750899150860) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 18143888236557) (lf 123154362793995) (lf 18143888236557) (lf 18143888236557)) (node (lf 1531963) (lf 8633895976193365557292) (lf 1531963) (lf 1531963)) (node (lf 53332287348821) (lf 1080990362460094566) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577781975) (lf 7453205264187376533526) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1335443) (lf 3162395) (lf 7969930273233320935450) (lf 1335443)) (node (lf 98967590576290) (lf 16107044875) (lf 98967590576290) (lf 98967590576290)) (node (lf 15369674949) (lf 8855464075059188760628) (lf 15369674949) (lf 15369674949)) (node (lf 7181475939) (lf 1103486373316771876) (lf 7181475939) (lf 7181475939))) (node (node (lf 1187975) (lf 3277119) (lf 8781623047872106397734) (lf 1187975)) (node (lf 11068316686594672508964) (lf 8855247889082935050268) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 130305886871693) (lf 1144016568390189114) (lf 130305886871693) (lf 130305886871693)) (node (lf 131407411962027) (lf 7969930263337716285448) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 954862087519248530) (lf 3441003) (lf 8781650087062056714310) (lf 954862087519248530)) (node (lf 12550856883) (lf 100063611633704) (lf 12550856883) (lf 12550856883)) (node (lf 1728707) (lf 8855401042256591503444) (lf 1728707) (lf 1728707)) (node (lf 16175177905) (lf 8191327223218675843084) (lf 16175177905) (lf 16175177905))) (node (node (lf 86321998758028) (lf 85770967646236) (lf 86321998758028) (lf 86321998758028)) (node (lf 102816283967642) (lf 7822338316140471222316) (lf 102816283967642) (lf 102816283967642)) (node (lf 14967005387) (lf 1103490769484300296) (lf 14967005387) (lf 14967005387)) (node (lf 17181868268) (lf 8781415873493153955862) (lf 17181868268) (lf 17181868268)))) (node (node (node (lf 319495) (lf 3326241) (lf 8781442900588476366880) (lf 319495)) (node (lf 127005338427555) (lf 1008922871206674443) (lf 127005338427555) (lf 127005338427555)) (node (lf 8486466157489704943750) (lf 125356540198966) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1603345245796859940) (lf 936845487771353136) (lf 1603345245796859940) (lf 1603345245796859940))) (node (node (lf 2214731789) (lf 3244363) (lf 7674755355251759988778) (lf 2214731789)) (node (lf 1062946280693907596) (lf 117658213859356) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 7449731143) (lf 14228062292) (lf 7449731143) (lf 7449731143)) (node (lf 15906676909) (lf 8781316788803793485836) (lf 15906676909) (lf 15906676909))) (node (node (lf 10805764245) (lf 3359091) (lf 10805764245) (lf 10805764245)) (node (lf 1098977826827436180) (lf 16107044904) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9002984002601856041108) (lf 9371999948313946046548) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2007267) (lf 7231916391796985692180) (lf 2007267) (lf 2007267))) (node (node (lf 14966595743) (lf 1008900880973791243) (lf 14966595743) (lf 14966595743)) (node (lf 11732696719070564040734) (lf 9371999926323713490988) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 69825498701911) (lf 765688910721662988) (lf 69825498701911) (lf 69825498701911)) (node (lf 140203773386943) (lf 7674728322658879438870) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 614411) (lf 3260715) (lf 8781587015776552484896) (lf 614411)) (node (lf 2751766537) (lf 1026943867054456843) (lf 2751766537) (lf 2751766537)) (node (lf 1777873) (lf 963870383869182006) (lf 1777873) (lf 1777873)) (node (lf 16577847527) (lf 1103503968455868496) (lf 16577847527) (lf 16577847527))) (node (node (lf 11879587985) (lf 3424597) (lf 8781541988576371720240) (lf 11879587985)) (node (lf 12819243183) (lf 8412670146501176623132) (lf 12819243183) (lf 12819243183)) (node (lf 62127843418129) (lf 128658162139236) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507192090855) (lf 7231844329804901122060) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1269787) (lf 3416479) (lf 1269787) (lf 1269787)) (node (lf 135802505322663) (lf 1144039658134208552) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804250415303) (lf 8634103170363527299168) (lf 135804250415303) (lf 135804250415303)) (node (lf 2007253) (lf 8781587009179482718228) (lf 2007253) (lf 2007253))) (node (node (lf 15100813469) (lf 1080962875676033076) (lf 15100813469) (lf 15100813469)) (node (lf 4765294659) (lf 123157382692916) (lf 4765294659) (lf 4765294659)) (node (lf 140202833862815) (lf 1103472078591655956) (lf 140202833862815) (lf 140202833862815)) (node (lf 3318163) (lf 7674566195271317061658) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 286731) (lf 3293455) (lf 7231979445490303877146) (lf 286731)) (node (lf 15235113123) (lf 15033171975) (lf 15235113123) (lf 15235113123)) (node (lf 11953868503918561476612) (lf 9371900851529957670964) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 123710025179345) (lf 1103472078994309146) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 253969) (lf 3424567) (lf 7453277330577507614758) (lf 253969)) (node (lf 8633913991695816810634) (lf 1008892084880736284) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 44535388921869) (lf 8855392020763685584954) (lf 44535388921869) (lf 44535388921869)) (node (lf 61030076604459) (lf 7674593206973476683784) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 10182836931262867980292) (lf 3375461) (lf 7969903274725300846660) (lf 10182836931262867980292)) (node (lf 131953275027628) (lf 1080958476085461032) (lf 131953275027628) (lf 131953275027628)) (node (lf 132506252353681) (lf 9371900864724097204300) (lf 132506252353681) (lf 132506252353681)) (node (lf 1974385) (lf 7453277316283856453644) (lf 1974385) (lf 1974385))) (node (node (lf 33537319477269) (lf 819740903416971292) (lf 33537319477269) (lf 33537319477269)) (node (lf 34638576050203) (lf 8633913990591875072044) (lf 34638576050203) (lf 34638576050203)) (node (lf 1549291054346977364) (lf 1144046255204139120) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 8121147481) (lf 8781370837496880168982) (lf 8121147481) (lf 8121147481)))) (node (node (node (lf 872488965) (lf 3293467) (lf 8781623041275036631066) (lf 872488965)) (node (lf 125356406571173) (lf 983051) (lf 125356406571173) (lf 125356406571173)) (node (lf 12027664488512300269574) (lf 1053941276905127988) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15369789635) (lf 909817292937314340) (lf 15369789635) (lf 15369789635))) (node (node (lf 1302667) (lf 3178821) (lf 7453277332776530870314) (lf 1302667)) (node (lf 97318390292645) (lf 7527091322972686172188) (lf 97318390292645) (lf 97318390292645)) (node (lf 1062963875027697804) (lf 125358016593996) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1071986469458690218) (lf 5903624713299868942348) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 10256777031044682629126) (lf 3162479) (lf 8191327260602071187536) (lf 10256777031044682629126)) (node (lf 12550824083) (lf 963872580610506792) (lf 12550824083) (lf 12550824083)) (node (lf 48933972369429) (lf 8634085149367948017748) (lf 48933972369429) (lf 48933972369429)) (node (lf 9445818464107209818288) (lf 8781325800401094754324) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 2214846487) (lf 327687) (lf 2214846487) (lf 2214846487)) (node (lf 4094124061) (lf 8412670155297269645356) (lf 4094124061) (lf 4094124061)) (node (lf 14899888330) (lf 972852294557827080) (lf 14899888330) (lf 14899888330)) (node (lf 14093884496544902529086) (lf 7674638250666331865110) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1368199) (lf 3309861) (lf 7453367399271520305184) (lf 1368199)) (node (lf 1035923583015338118) (lf 1053958868151468043) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13356277897) (lf 12214796342) (lf 13356277897) (lf 13356277897)) (node (lf 15369543845) (lf 1103500668712976446) (lf 15369543845) (lf 15369543845))) (node (node (lf 3288473609) (lf 3391821) (lf 8191291210914331230250) (lf 3288473609)) (node (lf 3288719403) (lf 128653330300956) (lf 3288719403) (lf 3288719403)) (node (lf 14966989007) (lf 126458199326806) (lf 14966989007) (lf 14966989007)) (node (lf 62129856929895) (lf 7674521151578461880332) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 14563942551) (lf 3506547) (lf 14563942551) (lf 14563942551)) (node (lf 3691405351) (lf 1008918473160097832) (lf 3691405351) (lf 3691405351)) (node (lf 52232775721043) (lf 8855446079352376918102) (lf 52232775721043) (lf 52232775721043)) (node (lf 2023635) (lf 7674701299961603538964) (lf 2023635) (lf 2023635))) (node (node (lf 12819095703) (lf 94566053412875) (lf 12819095703) (lf 12819095703)) (node (lf 140200551866551) (lf 7822239241346715402292) (lf 140200551866551) (lf 140200551866551)) (node (lf 12913153249393488019486) (lf 1103489670241091596) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 1153061708313116862) (lf 7969885235038023893014) (lf 1153061708313116862) (lf 1153061708313116862)))) (node (node (node (lf 1663115) (lf 3391789) (lf 7453232293481722200100) (lf 1663115)) (node (lf 58827831877675) (lf 123154631426144) (lf 58827831877675) (lf 58827831877675)) (node (lf 1663051) (lf 1035927977907241014) (lf 1663051) (lf 1663051)) (node (lf 16577781927) (lf 5460866824533992112136) (lf 16577781927) (lf 16577781927))) (node (node (lf 1204243) (lf 3359063) (lf 8191327243009885143088) (lf 1204243)) (node (lf 16040452267) (lf 954848890963263516) (lf 16040452267) (lf 16040452267)) (node (lf 12396716473473078771728) (lf 128658296356966) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 140203907735783) (lf 8781370831999322030092) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10404224882845061103626) (lf 3539325) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1107989974220161190) (lf 128650914381864) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 118211661586583) (lf 1035951067651424352) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147495) (lf 6493947550754970746902) (lf 8121147495) (lf 8121147495))) (node (node (lf 1335331) (lf 12214919222) (lf 1335331) (lf 1335331)) (node (lf 6644359235) (lf 131953475846196) (lf 6644359235) (lf 6644359235)) (node (lf 17114587343) (lf 1103486372243030036) (lf 17114587343) (lf 17114587343)) (node (lf 3514795) (lf 6272631660065350516762) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 548899) (lf 3227925) (lf 7305793443383040573466) (lf 548899)) (node (lf 55528357437477) (lf 15301640203) (lf 55528357437477) (lf 55528357437477)) (node (lf 13758931139) (lf 963869284357554228) (lf 13758931139) (lf 13758931139)) (node (lf 141302345490593) (lf 1103489671583268896) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 385035) (lf 3359035) (lf 7305766428382346068006) (lf 385035)) (node (lf 26941055131685) (lf 8412490002516081475612) (lf 26941055131685) (lf 26941055131685)) (node (lf 51132458639373) (lf 8486511182484352008250) (lf 51132458639373) (lf 51132458639373)) (node (lf 13355992209000575352874) (lf 7453250292487068925960) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 12147925139) (lf 3506533) (lf 8191327254005001420868) (lf 12147925139)) (node (lf 1466419) (lf 954862082686615592) (lf 1466419) (lf 1466419)) (node (lf 5704933395) (lf 1008918474770874444) (lf 5704933395) (lf 5704933395)) (node (lf 202317723467824) (lf 7969849200743446724620) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 85837127663781805736230924) (lf 963856091224653852) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 94905178115550791936065562) (lf 117659287601196) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 14564384981) (lf 1103464381204840456) (lf 14564384981) (lf 14564384981)) (node (lf 1007675) (lf 7305658333195195957270) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1409392645) (lf 3473693) (lf 7969741125347505913888) (lf 1409392645)) (node (lf 56628540153895) (lf 17046790270) (lf 56628540153895) (lf 56628540153895)) (node (lf 98531217821735768159698950) (lf 102266795671606) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15504007331) (lf 1103512761596231716) (lf 15504007331) (lf 15504007331))) (node (node (lf 1433735) (lf 3162439) (lf 8781505956480817807402) (lf 1433735)) (node (lf 130303739125925) (lf 102265050841116) (lf 130303739125925) (lf 130303739125925)) (node (lf 5436465227) (lf 13691191372) (lf 5436465227) (lf 5436465227)) (node (lf 16175177963) (lf 6493920523659648335884) (lf 16175177963) (lf 16175177963))) (node (node (lf 12282159251) (lf 3309935) (lf 12282159251) (lf 12282159251)) (node (lf 33538661834789) (lf 1144016568389681192) (lf 33538661834789) (lf 33538661834789)) (node (lf 48933972254741) (lf 8486529211176512684116) (lf 48933972254741) (lf 48933972254741)) (node (lf 1007715) (lf 7674566191972782178324) (lf 1007715) (lf 1007715))) (node (node (lf 4228112411) (lf 125351036780555) (lf 4228112411) (lf 4228112411)) (node (lf 1564735) (lf 9371900847131911159852) (lf 1564735) (lf 1564735)) (node (lf 122059885199514) (lf 1103463281961631756) (lf 122059885199514) (lf 122059885199514)) (node (lf 141304358953183) (lf 7231979443291280621590) (lf 141304358953183) (lf 141304358953183)))) (node (node (node (lf 1188959098322862084) (lf 3260711) (lf 8781532972581023940640) (lf 1188959098322862084)) (node (lf 26940786663461) (lf 1144030862645379156) (lf 26940786663461) (lf 26940786663461)) (node (lf 1777863) (lf 8265060179407863906358) (lf 1777863) (lf 1777863)) (node (lf 56631493189671) (lf 1103512763743715396) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 5436219409) (lf 3539277) (lf 7674701315354766327856) (lf 5436219409)) (node (lf 3154468903) (lf 7822338307344378200092) (lf 3154468903) (lf 3154468903)) (node (lf 16040714443) (lf 139652339056726) (lf 16040714443) (lf 16040714443)) (node (lf 69826438324327) (lf 7010456379322219577356) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 14563844233) (lf 3424633) (lf 14563844233) (lf 14563844233)) (node (lf 3691307031) (lf 1026937269984591912) (lf 3691307031) (lf 3691307031)) (node (lf 52232641470535) (lf 8855473100950141190230) (lf 52232641470535) (lf 52232641470535)) (node (lf 1728691) (lf 8781532965983954173972) (lf 1728691) (lf 1728691))) (node (node (lf 53328528777233) (lf 12080701492) (lf 53328528777233) (lf 53328528777233)) (node (lf 140200551833759) (lf 102266661453876) (lf 140200551833759) (lf 140200551833759)) (node (lf 15101321431) (lf 1103496267310956556) (lf 15101321431) (lf 15101321431)) (node (lf 17248952545) (lf 8191291199919214952470) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 81000833945388945089052676) (lf 3522861) (lf 7453250307880231714852) (lf 81000833945388945089052676)) (node (lf 96218878664867) (lf 1144039658738401380) (lf 96218878664867) (lf 96218878664867)) (node (lf 13893214411) (lf 123157785346106) (lf 13893214411) (lf 13893214411)) (node (lf 127008828350631) (lf 6272586614173472079880) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 10134659219) (lf 3342681) (lf 8781532989073698357310) (lf 10134659219)) (node (lf 8781505959783715651750) (lf 8486511165991677591580) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15101206735) (lf 131957099724906) (lf 15101206735) (lf 15101206735)) (node (lf 131407411994831) (lf 7969732107153134878732) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 10537361555) (lf 3441023) (lf 10537361555) (lf 10537361555)) (node (lf 9076653868811560468630) (lf 98967589650476) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804116066455) (lf 1080987063925211232) (lf 135804116066455) (lf 135804116066455)) (node (lf 8523800663) (lf 8191048005539336503318) (lf 8523800663) (lf 8523800663))) (node (node (lf 6644080675) (lf 12482723851) (lf 6644080675) (lf 6644080675)) (node (lf 14161584323) (lf 8412634130898297126964) (lf 14161584323) (lf 14161584323)) (node (lf 1843297) (lf 1103496267847827476) (lf 1843297) (lf 1843297)) (node (lf 3227913) (lf 6494019610548032061466) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1597575) (lf 3227927) (lf 7674737332057157451802) (lf 1597575)) (node (lf 99517413499043) (lf 15704580202) (lf 99517413499043) (lf 99517413499043)) (node (lf 125907840311491) (lf 1008905280631341108) (lf 125907840311491) (lf 125907840311491)) (node (lf 1153045214564843680) (lf 1103473179177041956) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 647199) (lf 3522875) (lf 7969885243834116915238) (lf 647199)) (node (lf 24741897609229) (lf 7527082315773431414812) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724082885) (lf 1026922977675739194) (lf 114912724082885) (lf 114912724082885)) (node (lf 131407546245323) (lf 7969786148149640167432) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 12147990677) (lf 3424615) (lf 7969930297422576746566) (lf 12147990677)) (node (lf 12282405043) (lf 98964099989544) (lf 12282405043) (lf 12282405043)) (node (lf 14295916691) (lf 1053954471044661324) (lf 14295916691) (lf 14295916691)) (node (lf 16175194289) (lf 8191264172823892541452) (lf 16175194289) (lf 16175194289))) (node (node (lf 88521223348365) (lf 1053928083772227612) (lf 88521223348365) (lf 88521223348365)) (node (lf 102816351084699) (lf 128654404042796) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101272277) (lf 1103473177297993736) (lf 15101272277) (lf 15101272277)) (node (lf 1711434936395464764) (lf 7010528442413815775254) (lf 1711434936395464764) (lf 1711434936395464764)))) (node (node (node (lf 4630814725) (lf 3211553) (lf 7231916398394055458848) (lf 4630814725)) (node (lf 88859811120682653817520134) (lf 1080976068271767563) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14430101703) (lf 112162400469046) (lf 14430101703) (lf 14430101703)) (node (lf 1876069) (lf 1103489672254357546) (lf 1876069) (lf 1876069))) (node (node (lf 1695919) (lf 3293511) (lf 8781532978078582079530) (lf 1695919)) (node (lf 130304007577741) (lf 8633913981795782049820) (lf 130304007577741) (lf 130304007577741)) (node (lf 5302214727) (lf 125358553464916) (lf 5302214727) (lf 5302214727)) (node (lf 16175177957) (lf 7453151215494289850380) (lf 16175177957) (lf 16175177957))) (node (node (lf 14429905047) (lf 3441009) (lf 14429905047) (lf 14429905047)) (node (lf 93091568025196665124454420) (lf 15033172008) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 102762974726246480931749908) (lf 9371972926716181774420) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 811059) (lf 7010510426915794632724) (lf 811059) (lf 811059))) (node (node (lf 6375858207) (lf 837764092583575563) (lf 6375858207) (lf 6375858207)) (node (lf 69823216672815) (lf 1008900882584829996) (lf 69823216672815) (lf 69823216672815)) (node (lf 6241820749) (lf 1103469879031496716) (lf 6241820749) (lf 6241820749)) (node (lf 141304358756543) (lf 7969849206241004863510) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1187977) (lf 3457321) (lf 7674755349754201849888) (lf 1187977)) (node (lf 26940786663433) (lf 1080981567373705302) (lf 26940786663433) (lf 26940786663433)) (node (lf 1712325) (lf 8634031089679745056822) (lf 1712325) (lf 1712325)) (node (lf 13208400242012121219110) (lf 1103503968053215306) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 14026940557) (lf 3293521) (lf 8781532981377116962864) (lf 14026940557)) (node (lf 7449468967) (lf 8855355975473992138780) (lf 7449468967) (lf 7449468967)) (node (lf 8781650092566125297862) (lf 131956428636256) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 110620845065368920025317422) (lf 7969687071156861091852) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 118757994446996) (lf 3187075) (lf 118757994446996) (lf 118757994446996)) (node (lf 93696104730988573316399126) (lf 117655797940264) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 103367511432038939215151126) (lf 9371999949413457674326) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 958565) (lf 7674755343157132083220) (lf 958565) (lf 958565))) (node (node (lf 10805829789) (lf 963869285364187188) (lf 10805829789) (lf 10805829789)) (node (lf 1144019321196232862) (lf 837768494790950964) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 123710025162959) (lf 1103464382010146836) (lf 123710025162959) (lf 123710025162959)) (node (lf 3195139) (lf 8781650060673777647638) (lf 3195139) (lf 3195139)))) (node (node (node (lf 112711552868493) (lf 3260721) (lf 7010555471708161441828) (lf 112711552868493)) (node (lf 129204227498147) (lf 1144040758250029158) (lf 129204227498147) (lf 129204227498147)) (node (lf 15772262603) (lf 131953878499386) (lf 15772262603) (lf 15772262603)) (node (lf 135805189808295) (lf 6493992579054663139336) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 10403111059) (lf 3277151) (lf 8781541996272953114686) (lf 10403111059)) (node (lf 62125695639569) (lf 1026906485001322524) (lf 62125695639569) (lf 62125695639569)) (node (lf 16174948557) (lf 139654083887216) (lf 16174948557) (lf 16174948557)) (node (lf 140203773452495) (lf 7231889365801174908940) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 12550627475) (lf 9060024331) (lf 12550627475) (lf 12550627475)) (node (lf 8120606761) (lf 810742498980167724) (lf 8120606761) (lf 8120606761)) (node (lf 9076770979996205891734) (lf 9371999957110039068772) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986667575) (lf 6493974572352735019030) (lf 7986667575) (lf 7986667575))) (node (node (lf 11208532131) (lf 13690830859) (lf 11208532131) (lf 11208532131)) (node (lf 15235342531) (lf 9371864822732938641460) (lf 15235342531) (lf 15235342531)) (node (lf 53332690018337) (lf 999880489391865876) (lf 53332690018337) (lf 53332690018337)) (node (lf 3178765) (lf 7674611231267590848538) (lf 3178765) (lf 3178765)))))) (node (node (node (node (node (lf 286725) (lf 3211535) (lf 7305703371390492999706) (lf 286725)) (node (lf 12013854883) (lf 14362402902) (lf 12013854883) (lf 12013854883)) (node (lf 55531042086981) (lf 8634031088580233429044) (lf 55531042086981) (lf 55531042086981)) (node (lf 12986944728738600517664) (lf 1103486372377247766) (lf 12986944728738600517664) (lf 12986944728738600517664))) (node (node (lf 7527046286980976582794) (lf 3473717) (lf 7969930278730879074340) (lf 7527046286980976582794)) (node (lf 129205167022243) (lf 10469310492) (lf 129205167022243) (lf 129205167022243)) (node (lf 1679437) (lf 918836586618650682) (lf 1679437) (lf 1679437)) (node (lf 1974501) (lf 6494001586253917896712) (lf 1974501) (lf 1974501))) (node (node (lf 7748434236364146507923) (lf 3440993) (lf 8781623061066245931070) (lf 7748434236364146507923)) (node (lf 132503030849709) (lf 918828887084204072) (lf 132503030849709) (lf 132503030849709)) (node (lf 16175079633) (lf 8634031101774372962380) (lf 16175079633) (lf 16175079633)) (node (lf 9372026984762365821102) (lf 8191120057635816423436) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 33537319477275) (lf 125353386082315) (lf 33537319477275) (lf 33537319477275)) (node (lf 34638710399019) (lf 819749698234925100) (lf 34638710399019) (lf 34638710399019)) (node (lf 66526426882133) (lf 1144040757646000230) (lf 66526426882133) (lf 66526426882133)) (node (lf 16577781943) (lf 7674566193072293806102) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1597587) (lf 3195163) (lf 8191291202118238208026) (lf 1597587)) (node (lf 125355869642914) (lf 16107266160) (lf 125355869642914) (lf 125355869642914)) (node (lf 125908377247941) (lf 8634112153373526245428) (lf 125908377247941) (lf 125908377247941)) (node (lf 7181492323) (lf 1103489671851704356) (lf 7181492323) (lf 7181492323))) (node (node (lf 1302673) (lf 3309887) (lf 7010555475006696325162) (lf 1302673)) (node (lf 11068316686594672508940) (lf 810733702887145500) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 130306155323533) (lf 116561923440716) (lf 130306155323533) (lf 130306155323533)) (node (lf 131407411765419) (lf 8781623031379431981064) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1237015) (lf 3457387) (lf 7969930299621600002122) (lf 1237015)) (node (lf 12282388643) (lf 12482723880) (lf 12282388643) (lf 12282388643)) (node (lf 1728659) (lf 963886876543598676) (lf 1728659) (lf 1728659)) (node (lf 17248952529) (lf 8781623033578455236620) (lf 17248952529) (lf 17248952529))) (node (node (lf 87971467526284) (lf 94560953106443) (lf 87971467526284) (lf 87971467526284)) (node (lf 855786745484361882) (lf 8633995055385167888428) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14967005339) (lf 1103492968507588616) (lf 14967005339) (lf 14967005339)) (node (lf 2089087) (lf 7010555464011580047382) (lf 2089087) (lf 2089087)))) (node (node (node (lf 581639) (lf 3457315) (lf 7674701306558673305632) (lf 581639)) (node (lf 127005875298467) (lf 1008922874092453972) (lf 127005875298467) (lf 127005875298467)) (node (lf 14027382981) (lf 126456051843126) (lf 14027382981) (lf 14027382981)) (node (lf 15369789605) (lf 1103500667773452336) (lf 15369789605) (lf 15369789605))) (node (node (lf 3288473613) (lf 3260747) (lf 7969903260431649685546) (lf 3288473613)) (node (lf 1062944631225090188) (lf 123155772080156) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7449862223) (lf 139652204838996) (lf 7449862223) (lf 7449862223)) (node (lf 15906480301) (lf 6493929530858903093260) (lf 15906480301) (lf 15906480301))) (node (node (lf 10134659209) (lf 3391859) (lf 10134659209) (lf 10134659209)) (node (lf 134152566636692) (lf 983080) (lf 134152566636692) (lf 134152566636692)) (node (lf 1098995421161226388) (lf 1080980466855444564) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2007251) (lf 7305703368091958116372) (lf 2007251) (lf 2007251))) (node (node (lf 10671579287) (lf 1026915279751708683) (lf 10671579287) (lf 10671579287)) (node (lf 96114251522628260181950494) (lf 1080958476622889004) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 53332690001951) (lf 792710508083281932) (lf 53332690001951) (lf 53332690001951)) (node (lf 1153061708850118878) (lf 7969876227838769135638) (lf 1153061708850118878) (lf 1153061708850118878)))) (node (node (node (lf 1155211) (lf 3309867) (lf 8781623044573571514400) (lf 1155211)) (node (lf 3288670217) (lf 1053965467167572064) (lf 3288670217) (lf 3288670217)) (node (lf 1712265) (lf 8412724203990356328502) (lf 1712265) (lf 1712265)) (node (lf 16040911047) (lf 1103503968992739416) (lf 16040911047) (lf 16040911047))) (node (node (lf 14027071633) (lf 3473749) (lf 7969930285327948841008) (lf 14027071633)) (node (lf 16040468655) (lf 8486457122796149047324) (lf 16040468655) (lf 16040468655)) (node (lf 12396716473473078771788) (lf 131956697071716) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 140203907735787) (lf 7453205258689818394636) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 85231410240267290920763402) (lf 3441021) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 135802505322647) (lf 1080990361923141672) (lf 135802505322647) (lf 135802505322647)) (node (lf 119311441649815) (lf 8855464099248444571744) (lf 119311441649815) (lf 119311441649815)) (node (lf 2007221) (lf 8781623037976501747732) (lf 2007221) (lf 2007221))) (node (node (lf 123705863938193) (lf 98965107179572) (lf 123705863938193) (lf 123705863938193)) (node (lf 5033730115) (lf 125356405981236) (lf 5033730115) (lf 5033730115)) (node (lf 14967038159) (lf 1103473178103300116) (lf 14967038159) (lf 14967038159)) (node (lf 3350935) (lf 7969714100451206758426) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 548875) (lf 3326223) (lf 7674701303260138422298) (lf 548875)) (node (lf 8338730055520019054755) (lf 15033491552) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 11953940561512599404548) (lf 8265105214304626065460) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 123710025179297) (lf 1103496268250480666) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 385041) (lf 3178809) (lf 7969786164642314584102) (lf 385041)) (node (lf 8633913990596238000266) (lf 1026906483658653724) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 42336231399437) (lf 954865383637680186) (lf 42336231399437) (lf 42336231399437)) (node (lf 58830516477995) (lf 7969741112153366380552) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 10182981046450943836164) (lf 3391845) (lf 7969930296323065118788) (lf 10182981046450943836164)) (node (lf 1080961229026328720) (lf 94566053412904) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 8855446076609906966672) (lf 8486511192379956658252) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 62129856716849) (lf 7969786150348663422988) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 33537050976269) (lf 10470088732) (lf 33537050976269) (lf 33537050976269)) (node (lf 32439015923739) (lf 837764096744439852) (lf 32439015923739) (lf 32439015923739)) (node (lf 1549304248956297302) (lf 134699570651148) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 1693419988264583256) (lf 6494001593950499291158) (lf 1693419988264583256) (lf 1693419988264583256)))) (node (node (node (lf 1409359877) (lf 3326235) (lf 6272631663363885400096) (lf 1409359877)) (node (lf 1368103) (lf 1138808) (lf 1368103) (lf 1368103)) (node (lf 12027736546106338197510) (lf 9371999930721760002100) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15369789603) (lf 1103496268921569316) (lf 15369789603) (lf 15369789603))) (node (node (lf 1433739) (lf 3195205) (lf 7674638261661448142890) (lf 1433739)) (node (lf 97318390292621) (lf 7822239228152575868956) (lf 97318390292621) (lf 97318390292621)) (node (lf 1062962225558880396) (lf 126457528238156) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1071986469458493610) (lf 6051198665889813790732) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 10256777044238822162438) (lf 3244399) (lf 8781623070961850581072) (lf 10256777044238822162438)) (node (lf 1482805) (lf 1008908577555300392) (lf 1482805) (lf 1482805)) (node (lf 51132995625029) (lf 8855446078252865290324) (lf 51132995625029) (lf 51132995625029)) (node (lf 1007735) (lf 7010456383720266088468) (lf 1007735) (lf 1007735))) (node (node (lf 4228128799) (lf 1105960) (lf 4228128799) (lf 4228128799)) (node (lf 4094074925) (lf 8486457131592242069548) (lf 4094074925) (lf 4094074925)) (node (lf 14899888282) (lf 1103503963624030216) (lf 14899888282) (lf 14899888282)) (node (lf 14093884496544902398014) (lf 7969786155846221561878) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1630343) (lf 3162407) (lf 7674728328156437577760) (lf 1630343)) (node (lf 1035927981061849222) (lf 1080980467862077524) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14564335815) (lf 139650191573046) (lf 14564335815) (lf 14564335815)) (node (lf 9003074083391570215076) (lf 1103492972534120516) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 5435957257) (lf 3440973) (lf 8781623050071129653290) (lf 5435957257)) (node (lf 3288719399) (lf 131951865233436) (lf 3288719399) (lf 3288719399)) (node (lf 16040730831) (lf 128657222615126) (lf 16040730831) (lf 16040730831)) (node (lf 69826572574827) (lf 8781325796003048243212) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 14563860617) (lf 3252619) (lf 14563860617) (lf 14563860617)) (node (lf 3691405335) (lf 112158239719464) (lf 3691405335) (lf 3691405335)) (node (lf 52232775721031) (lf 1008923972329013334) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023603) (lf 7969849205141493235732) (lf 2023603) (lf 2023603))) (node (node (lf 14966579351) (lf 1144008871808172043) (lf 14966579351) (lf 14966579351)) (node (lf 140200551866543) (lf 7896026217641687826484) (lf 140200551866543) (lf 140200551866543)) (node (lf 12913288357932668928030) (lf 1103490769752735756) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 1148553160883421374) (lf 8781541974282720559126) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 1155085) (lf 3440941) (lf 7674593222366639472676) (lf 1155085)) (node (lf 90067113590792198824411146) (lf 1053967664244621323) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12175202411205714526218) (lf 112162668904506) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 15503777959) (lf 7453115184498247565320) (lf 15503777959) (lf 15503777959))) (node (node (lf 1543675923) (lf 3408215) (lf 8781623053369664536624) (lf 1543675923)) (node (lf 12819226791) (lf 9371900838335818137628) (lf 12819226791) (lf 12819226791)) (node (lf 14027448525) (lf 131956831289446) (lf 14027448525) (lf 14027448525)) (node (lf 140203907735759) (lf 6272631652368769122316) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 102815008792731) (lf 3359103) (lf 102815008792731) (lf 102815008792731)) (node (lf 1107989974220161174) (lf 131949449314344) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 135804653068487) (lf 9371981940512506298464) (lf 135804653068487) (lf 135804653068487)) (node (lf 8121147479) (lf 7010456384819777716246) (lf 8121147479) (lf 8121147479))) (node (node (lf 2617548835) (lf 12214255627) (lf 2617548835) (lf 2617548835)) (node (lf 5570650179) (lf 12080578612) (lf 5570650179) (lf 5570650179)) (node (lf 140202699579599) (lf 1103489670777962516) (lf 140202699579599) (lf 140202699579599)) (node (lf 3383707) (lf 7453223280784909303834) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277077) (lf 7674728324857902694426) (lf 77978150488493595035746308)) (node (lf 55528894308389) (lf 15301959780) (lf 55528894308389) (lf 55528894308389)) (node (lf 14295802051) (lf 8412724202890844700724) (lf 14295802051) (lf 14295802051)) (node (lf 1153045214564909264) (lf 1103496268653133856) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 647179) (lf 3391803) (lf 7453340380972290916390) (lf 647179)) (node (lf 33538393350187) (lf 8633850931400998748188) (lf 33538393350187) (lf 33538393350187)) (node (lf 12249052440094493458500) (lf 8634085135074296856634) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 13355992207350703931434) (lf 7969759126551875895304) (lf 13355992207350703931434) (lf 13355992207350703931434))) (node (node (lf 14295408787) (lf 3539301) (lf 8781623064364780814404) (lf 14295408787)) (node (lf 3691421747) (lf 1008905279020367912) (lf 3691421747) (lf 3691421747)) (node (lf 14430150867) (lf 9371954907919625748556) (lf 14430150867) (lf 14430150867)) (node (lf 16175194349) (lf 7674737324360576057356) (lf 16175194349) (lf 16175194349))) (node (node (lf 88521223397525) (lf 1008892087498440732) (lf 88521223397525) (lf 88521223397525)) (node (lf 105015911276715) (lf 123156845821996) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101272279) (lf 1103466580228128776) (lf 15101272279) (lf 15101272279)) (node (lf 1007709) (lf 7674593214670058078230) (lf 1007709) (lf 1007709)))) (node (node (node (lf 4630618117) (lf 3490077) (lf 7453250305681208459296) (lf 4630618117)) (node (lf 56628540203047) (lf 1008918473160097803) (lf 56628540203047) (lf 56628540203047)) (node (lf 13893165251) (lf 8412553067204515938358) (lf 13893165251) (lf 13893165251)) (node (lf 15772442819) (lf 792724801734443046) (lf 15772442819) (lf 15772442819))) (node (node (lf 1695879) (lf 3211591) (lf 7305793452179133595690) (lf 1695879)) (node (lf 130303739125901) (lf 7822257242551085383708) (lf 130303739125901) (lf 130303739125901)) (node (lf 5436465223) (lf 139651667968076) (lf 5436465223) (lf 5436465223)) (node (lf 15906726117) (lf 7010429357724455305228) (lf 15906726117) (lf 15906726117))) (node (node (lf 14429642899) (lf 3342703) (lf 14429642899) (lf 14429642899)) (node (lf 4094074917) (lf 13690830888) (lf 4094074917) (lf 4094074917)) (node (lf 51132995510293) (lf 8634103163766457532500) (lf 51132995510293) (lf 51132995510293)) (node (lf 1007699) (lf 7969714097152671875092) (lf 1007699) (lf 1007699))) (node (node (lf 6375596059) (lf 128652189450280) (lf 6375596059) (lf 6375596059)) (node (lf 69823216705591) (lf 8634040091381441675308) (lf 69823216705591) (lf 69823216705591)) (node (lf 6510321749) (lf 666609718919331852) (lf 6510321749) (lf 6510321749)) (node (lf 141304358953151) (lf 7305766419586253045782) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 9740061023700435124228) (lf 3309863) (lf 7674737335355692335136) (lf 9740061023700435124228)) (node (lf 2751782949) (lf 1008923973335646294) (lf 2751782949) (lf 2751782949)) (node (lf 14564253833) (lf 8412634131997808754742) (lf 14564253833) (lf 14564253833)) (node (lf 61029808136231) (lf 1103500669249847366) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 9731940489) (lf 3178833) (lf 7969849220534656024624) (lf 9731940489)) (node (lf 4228243499) (lf 8265060165114212745244) (lf 4228243499) (lf 4228243499)) (node (lf 14966972615) (lf 125359358771296) (lf 14966972615) (lf 14966972615)) (node (lf 61030076833839) (lf 7305604284502109274124) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 14563942537) (lf 3449251) (lf 14563942537) (lf 14563942537)) (node (lf 7986405415) (lf 116556286296104) (lf 7986405415) (lf 7986405415)) (node (lf 65427317907527) (lf 1035945570093285462) (lf 65427317907527) (lf 65427317907527)) (node (lf 1108019663920054450) (lf 7674737328758622568468) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1297054836638056464) (lf 12080021515) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 860289795624386718) (lf 7822257255745224917044) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15101321423) (lf 1103500665357533196) (lf 15101321423) (lf 15101321423)) (node (lf 141304291786976) (lf 8781587010278994346006) (lf 141304291786976) (lf 141304291786976)))) (node (node (node (lf 81000834017446539126980612) (lf 3178801) (lf 7674611236765148987428) (lf 81000834017446539126980612)) (node (lf 102816082665643) (lf 1144039658134208523) (lf 102816082665643) (lf 102816082665643)) (node (lf 129206509478091) (lf 125356808634426) (lf 129206509478091) (lf 129206509478091)) (node (lf 135805726941383) (lf 7969687068957837836296) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 10403094675) (lf 3162463) (lf 7674737351848366751806) (lf 10403094675)) (node (lf 1450033) (lf 8634085118581622439964) (lf 1450033) (lf 1450033)) (node (lf 16174948559) (lf 15704457322) (lf 16174948559) (lf 16174948559)) (node (lf 131407411994799) (lf 6494001588452941152268) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 12550643867) (lf 3473791) (lf 12550643867) (lf 12550643867)) (node (lf 3691421737) (lf 7527082324569524437036) (lf 3691421737) (lf 3691421737)) (node (lf 9076798002144061571270) (lf 1144037459111116896) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8523800631) (lf 8781343815899115896854) (lf 8523800631) (lf 8523800631))) (node (node (lf 2886000675) (lf 1026922976333217803) (lf 2886000675) (lf 2886000675)) (node (lf 15235326147) (lf 8486421107193269551156) (lf 15235326147) (lf 15235326147)) (node (lf 53332690051161) (lf 936830094608564244) (lf 53332690051161) (lf 53332690051161)) (node (lf 3260681) (lf 7231889373497756303386) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1204363) (lf 3277079) (lf 8191246166121964421146) (lf 1204363)) (node (lf 125905692565667) (lf 15704342539) (lf 125905692565667) (lf 125905692565667)) (node (lf 125908377182403) (lf 9371954894725486215220) (lf 125908377182403) (lf 125908377182403)) (node (lf 1153045214162190496) (lf 1103475378200330276) (lf 1153045214162190496) (lf 1153045214162190496))) (node (node (lf 647215) (lf 3162431) (lf 7969903258232626429990) (lf 647215)) (node (lf 33538393350181) (lf 7822230220953321111580) (lf 33538393350181) (lf 33538393350181)) (node (lf 114912724082829) (lf 9371972912422530613306) (lf 114912724082829) (lf 114912724082829)) (node (lf 131407546245291) (lf 8781442887394336833544) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 14295474325) (lf 3457383) (lf 8191291226307494019142) (lf 14295474325)) (node (lf 12550840499) (lf 837769590141796392) (lf 12550840499) (lf 12550840499)) (node (lf 1761491) (lf 9371999943915899535436) (lf 1761491) (lf 1761491)) (node (lf 141303419363537) (lf 7969930265536739541004) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 720662262378037388) (lf 1053928081825431563) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 104466155454634) (lf 131952938975276) (lf 104466155454634) (lf 104466155454634)) (node (lf 15101272277) (lf 1103475376321282056) (lf 15101272277) (lf 15101272277)) (node (lf 2105589) (lf 7305676347593705472022) (lf 2105589) (lf 2105589)))) (node (node (node (lf 1105927) (lf 3244321) (lf 7305703374689027883040) (lf 1105927)) (node (lf 88859811120685952419553286) (lf 963886877550231636) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 15503843527) (lf 116560447045686) (lf 15503843527) (lf 15503843527)) (node (lf 1603345245797105732) (lf 1103492970789290026) (lf 1603345245797105732) (lf 1603345245797105732))) (node (node (lf 7600842271574581133446) (lf 3342663) (lf 7674737340853250474026) (lf 7600842271574581133446)) (node (lf 130303739076749) (lf 837755300651417628) (lf 130303739076749) (lf 130303739076749)) (node (lf 6375989323) (lf 126458065109076) (lf 6375989323) (lf 6375989323)) (node (lf 16175177933) (lf 7674512144379207122956) (lf 16175177933) (lf 16175177933))) (node (node (lf 100615985488019) (lf 3457393) (lf 100615985488019) (lf 100615985488019)) (node (lf 99517816152213) (lf 15301640232) (lf 99517816152213) (lf 99517816152213)) (node (lf 102762974726248130400518164) (lf 1035944470581657684) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 679987) (lf 7453232284685629177876) (lf 679987) (lf 679987))) (node (node (lf 10805829787) (lf 11543085067) (lf 10805829787) (lf 10805829787)) (node (lf 11732412989545260630046) (lf 8634103141776224976940) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 6241820701) (lf 1103472078054785036) (lf 6241820701) (lf 6241820701)) (node (lf 140204310388959) (lf 8191210135125922136086) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 106507) (lf 3162411) (lf 8781559994178788212768) (lf 106507)) (node (lf 2751782921) (lf 117656804851798) (lf 2751782921) (lf 2751782921)) (node (lf 1777861) (lf 8265105215404137693238) (lf 1777861) (lf 1777861)) (node (lf 16040911075) (lf 1103512764146368586) (lf 16040911075) (lf 16040911075))) (node (node (lf 10805715081) (lf 3342673) (lf 7674737344151785357360) (lf 10805715081)) (node (lf 7449600047) (lf 918820093944234012) (lf 7449600047) (lf 7449600047)) (node (lf 1712209) (lf 15033368672) (lf 1712209) (lf 1712209)) (node (lf 110621361578709332567638062) (lf 8781343810401557757964) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 118757323341960) (lf 3219847) (lf 118757323341960) (lf 118757323341960)) (node (lf 105015642841255) (lf 1144031961552699432) (lf 105015642841255) (lf 105015642841255)) (node (lf 119311441748167) (lf 1080981566367072342) (lf 119311441748167) (lf 119311441748167)) (node (lf 958549) (lf 8781559987581718446100) (lf 958549) (lf 958549))) (node (node (lf 123705863954589) (lf 1008905281637974068) (lf 123705863954589) (lf 123705863954589)) (node (lf 1144019320927797406) (lf 112162266251316) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 140202833862871) (lf 1103466581033435156) (lf 140202833862871) (lf 140202833862871)) (node (lf 3227907) (lf 6493974574551758274586) (lf 3227907) (lf 3227907)))) (node (node (node (lf 112711552966797) (lf 3309873) (lf 7231916400593078714404) (lf 112711552966797)) (node (lf 129205167038635) (lf 1080992562489983082) (lf 129205167038635) (lf 129205167038635)) (node (lf 13893198019) (lf 12483231802) (lf 13893198019) (lf 13893198019)) (node (lf 9076870067985174806694) (lf 7453223270889304653832) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 12013723795) (lf 3293535) (lf 7969903271426765963326) (lf 12013723795)) (node (lf 11215841098488869093392) (lf 1053928082765594652) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14027432081) (lf 17046683768) (lf 14027432081) (lf 14027432081)) (node (lf 140203773452463) (lf 7305676342096147333132) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 6862900449933387776138) (lf 98965106622475) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 171527438237736) (lf 100067101294636) (lf 171527438237736) (lf 171527438237736)) (node (lf 9076798002144061472918) (lf 1080989262948466788) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17114783975) (lf 7010483406417541988374) (lf 17114783975) (lf 17114783975))) (node (node (lf 11476967587) (lf 13691347020) (lf 11476967587) (lf 11476967587)) (node (lf 14161633475) (lf 7896161325630509187124) (lf 14161633475) (lf 14161633475)) (node (lf 53332689952801) (lf 1103512760522489876) (lf 53332689952801) (lf 53332689952801)) (node (lf 3195149) (lf 7969759136447480545306) (lf 3195149) (lf 3195149)))))) (node (node (node (node (node (lf 548869) (lf 3244303) (lf 7674638252865355120666) (lf 548869)) (node (lf 15235080355) (lf 14362001419) (lf 15235080355) (lf 15235080355)) (node (lf 46734412128261) (lf 8855392017465150701620) (lf 46734412128261) (lf 46734412128261)) (node (lf 12986944728738600452128) (lf 1103500666028621846) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 918828892453707914) (lf 3506485) (lf 6494019617145101828134) (lf 918828892453707914)) (node (lf 6862972516324592599178) (lf 918820090991149084) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535388921925) (lf 8265096210403906191418) (lf 44535388921925) (lf 44535388921925)) (node (lf 16108011748) (lf 7010510420318724866056) (lf 16108011748) (lf 16108011748))) (node (node (lf 1220629) (lf 3490145) (lf 7674737355146901635140) (lf 1220629)) (node (lf 132503030833297) (lf 963864884028997672) (lf 132503030833297) (lf 132503030833297)) (node (lf 15101206673) (lf 8855392030659290234956) (lf 15101206673) (lf 15101206673)) (node (lf 9372026984762097385646) (lf 7010555458514021908492) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 15944730714125) (lf 128651921014795) (lf 15944730714125) (lf 15944730714125)) (node (lf 33539064422427) (lf 102266124582956) (lf 33539064422427) (lf 33539064422427)) (node (lf 66526963769431) (lf 1080992561483350122) (lf 66526963769431) (lf 66526963769431)) (node (lf 16577650871) (lf 7969714098252183502870) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1597603) (lf 3244315) (lf 8781587012478017601562) (lf 1597603)) (node (lf 125356406513826) (lf 983047) (lf 125356406513826) (lf 125356406513826)) (node (lf 1026937276964839618) (lf 8855473082258443518004) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 15504023779) (lf 1103490771363348516) (lf 15504023779) (lf 15504023779))) (node (node (lf 1433745) (lf 3350935) (lf 7231916403891613597738) (lf 1433745)) (node (lf 11068316684945203691532) (lf 6863008536317934354460) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1062963875027697860) (lf 117661435084876) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 129207851638955) (lf 5534689831825006821388) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 47830836371475) (lf 3506539) (lf 8781587038866296668234) (lf 47830836371475)) (node (lf 12282388627) (lf 918836583665713192) (lf 12282388627) (lf 12282388627)) (node (lf 1744981) (lf 8412724220483030745172) (lf 1744981) (lf 1744981)) (node (lf 17248952497) (lf 6493929535256949604372) (lf 17248952497) (lf 17248952497))) (node (node (lf 1302559) (lf 94567328481320) (lf 1302559) (lf 1302559)) (node (lf 4094124085) (lf 918828890037256236) (lf 4094124085) (lf 4094124085)) (node (lf 14966939803) (lf 1103496267042521096) (lf 14966939803) (lf 14966939803)) (node (lf 69826438225983) (lf 7231916392896497319958) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 1122439) (lf 3195173) (lf 7969849211738563002400) (lf 1122439)) (node (lf 127005875364007) (lf 1026937272333533268) (lf 127005875364007) (lf 127005875364007)) (node (lf 14564253893) (lf 128655075131446) (lf 14564253893) (lf 14564253893)) (node (lf 15906676933) (lf 972874284790382640) (lf 15906676933) (lf 15906676933))) (node (node (lf 5435957261) (lf 3342667) (lf 8191264189316566958122) (lf 5435957261)) (node (lf 1062946280693858444) (lf 125354795368476) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14027448523) (lf 123159664394326) (lf 14027448523) (lf 14027448523)) (node (lf 8855504637150434525356) (lf 7231799293808627335180) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 14563860629) (lf 3424627) (lf 14563860629) (lf 14563860629)) (node (lf 1499191) (lf 17046683688) (lf 1499191) (lf 1499191)) (node (lf 1098997070629994644) (lf 8412724221582542372950) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 2007219) (lf 7969786154746709934100) (lf 2007219) (lf 2007219))) (node (node (lf 12819095707) (lf 1053936877918584843) (lf 12819095707) (lf 12819095707)) (node (lf 105015911309487) (lf 1144008871808794668) (lf 105015911309487) (lf 105015911309487)) (node (lf 69825498701903) (lf 792710508485935116) (lf 69825498701903) (lf 69825498701903)) (node (lf 1153061708850118846) (lf 8781532967083465801750) (lf 1153061708850118846) (lf 1153061708850118846)))) (node (node (node (lf 1269899) (lf 3326251) (lf 8781650066171335786528) (lf 1269899)) (node (lf 10920688686960707141640) (lf 1053965465221333003) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 1777801) (lf 8855464076158700388406) (lf 1777801) (lf 1777801)) (node (lf 16040911015) (lf 1071975466422616152) (lf 16040911015) (lf 16040911015))) (node (node (lf 14027202705) (lf 3490133) (lf 8191291214212866113584) (lf 14027202705)) (node (lf 11745452199) (lf 8634031075386093895708) (lf 11745452199) (lf 11745452199)) (node (lf 12396644407632502292496) (lf 15301804132) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 132507192090831) (lf 7674566187574735667212) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10404098780955983101962) (lf 3473789) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 135801968320663) (lf 126451891093544) (lf 135801968320663) (lf 135801968320663)) (node (lf 122609976631495) (lf 1026943868396666976) (lf 122609976631495) (lf 122609976631495)) (node (lf 2023543) (lf 8781650059574266019860) (lf 2023543) (lf 2023543))) (node (node (lf 15100813457) (lf 1144013270459334708) (lf 15100813457) (lf 15100813457)) (node (lf 5033746499) (lf 126455917625396) (lf 5033746499) (lf 5033746499)) (node (lf 17114587351) (lf 1103475377126588436) (lf 17114587351) (lf 17114587351)) (node (lf 3449251) (lf 8191075029336124031002) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 286739) (lf 3178773) (lf 7969849208440028119066) (lf 286739)) (node (lf 1351717) (lf 15033171979) (lf 1351717) (lf 1351717)) (node (lf 11953940565910645915652) (lf 8412679166894570913844) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 141302345490641) (lf 1103500666297057306) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 647185) (lf 3227961) (lf 8781442903887011250214) (lf 647185)) (node (lf 8633913991695749628042) (lf 94568469331996) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 51132727140421) (lf 9371900854828492554298) (lf 51132727140421) (lf 51132727140421)) (node (lf 13355992209000575549514) (lf 8781397851398063046664) (lf 13355992209000575549514) (lf 13355992209000575549514))) (node (node (lf 10182981059645083369476) (lf 3424613) (lf 8191291225207982391364) (lf 10182981059645083369476)) (node (lf 131953275027600) (lf 12080021544) (lf 131953275027600) (lf 131953275027600)) (node (lf 1728595) (lf 8634085144969901506636) (lf 1728595) (lf 1728595)) (node (lf 202317723713616) (lf 7231979437793722482700) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 85837127663781805736280084) (lf 10469212171) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 94905178124558541550665770) (lf 112161729380396) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 123709622509781) (lf 134701181263908) (lf 123709622509781) (lf 123709622509781)) (node (lf 1040507) (lf 7010510428015306260502) (lf 1040507) (lf 1040507)))) (node (node (node (lf 2483101701) (lf 3375389) (lf 7969732118148251156512) (lf 2483101701)) (node (lf 56627600613411) (lf 17046757502) (lf 56627600613411) (lf 56627600613411)) (node (lf 12027736550504384708614) (lf 1080962874669400116) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15772475619) (lf 1103500666968145956) (lf 15772475619) (lf 15772475619))) (node (node (lf 1695883) (lf 3227973) (lf 7969786166841337839658) (lf 1695883)) (node (lf 130304007577771) (lf 8264961085922410414108) (lf 130304007577771) (lf 130304007577771)) (node (lf 1062963875027648652) (lf 128656551526476) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1062978719843958954) (lf 6124985642184786214924) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 10256777044239291965446) (lf 3260783) (lf 8781650092559614853200) (lf 10256777044239291965446)) (node (lf 3557187621) (lf 1080966172666970152) (lf 3557187621) (lf 3557187621)) (node (lf 51133264076869) (lf 1008922872817385556) (lf 51133264076869) (lf 51133264076869)) (node (lf 974947) (lf 7969687075554907602964) (lf 974947) (lf 974947))) (node (node (lf 6375612447) (lf 327691) (lf 6375612447) (lf 6375612447)) (node (lf 4094074909) (lf 8634031084182186917932) (lf 4094074909) (lf 4094074909)) (node (lf 14899822746) (lf 1103512759717183496) (lf 14899822746) (lf 14899822746)) (node (lf 14093884496544365527102) (lf 8191147084731138834454) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1122313) (lf 3211559) (lf 7969876233336327274528) (lf 1122313)) (node (lf 1035927981531652230) (lf 1080980466318344203) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1712327) (lf 7822338321638029361206) (lf 1712327) (lf 1712327)) (node (lf 1892455) (lf 1103496271069052996) (lf 1892455) (lf 1892455))) (node (node (lf 3288604689) (lf 3457357) (lf 7231979457584931782704) (lf 3288604689)) (node (lf 4228259887) (lf 10469965852) (lf 4228259887) (lf 4228259887)) (node (lf 13893198023) (lf 131955757547606) (lf 13893198023) (lf 13893198023)) (node (lf 69826572574823) (lf 6125012663782550487052) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10805747849) (lf 3375481) (lf 10805747849) (lf 10805747849)) (node (lf 4228309031) (lf 963886874261880872) (lf 4228309031) (lf 4228309031)) (node (lf 52232775720983) (lf 8634103164865969160278) (lf 52232775720983) (lf 52232775720983)) (node (lf 1859795) (lf 8781505944386189901844) (lf 1859795) (lf 1859795))) (node (node (lf 14966841503) (lf 819754097288069172) (lf 14966841503) (lf 14966841503)) (node (lf 140200551866527) (lf 8264961099116549947444) (lf 140200551866527) (lf 140200551866527)) (node (lf 105785658228184424395685918) (lf 1103492968776024076) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 17249067249) (lf 7674755344256643710998) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 42334217805837) (lf 3457325) (lf 7969741127546529169444) (lf 42334217805837)) (node (lf 90068884478223274941366282) (lf 1080989263955099748) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 99740291179273090748661770) (lf 116560715481146) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407143526599) (lf 6124994647185017716744) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1812111379) (lf 3424599) (lf 7674728344649111994430) (lf 1812111379)) (node (lf 16040452263) (lf 8634040082585348653084) (lf 16040452263) (lf 16040452263)) (node (lf 123709085573325) (lf 15436021862) (lf 123709085573325) (lf 123709085573325)) (node (lf 140203907735727) (lf 7010501415318493364236) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10671595675) (lf 3383707) (lf 10671595675) (lf 10671595675)) (node (lf 1107986125593821334) (lf 1144046255204073512) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 122609976533143) (lf 1053965466160939104) (lf 122609976533143) (lf 122609976533143)) (node (lf 8121147447) (lf 7674539171474529533974) (lf 8121147447) (lf 8121147447))) (node (node (lf 2885984291) (lf 12214951990) (lf 2885984291) (lf 2885984291)) (node (lf 13356277955) (lf 139650057355316) (lf 13356277955) (lf 13356277955)) (node (lf 140202699579551) (lf 1103490770289606676) (lf 140202699579551) (lf 140202699579551)) (node (lf 3178761) (lf 7453232287984164061210) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1204359) (lf 3162391) (lf 8781532969282489057306) (lf 1204359)) (node (lf 55528894341157) (lf 15436144742) (lf 55528894341157) (lf 55528894341157)) (node (lf 15369543875) (lf 8486511179185817124916) (lf 15369543875) (lf 15369543875)) (node (lf 1013431976446263456) (lf 1103500666699710496) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 385031) (lf 3440955) (lf 7969849215037097885734) (lf 385031)) (node (lf 26941055131661) (lf 774704905868115996) (lf 26941055131661) (lf 26941055131661)) (node (lf 12249052440094493458444) (lf 9371954898024021098554) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 109412288176132714901618730) (lf 7010555456314998652936) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 99516339626131) (lf 3359079) (lf 7674755370644922777670) (lf 99516339626131)) (node (lf 3959857203) (lf 1026919677798285352) (lf 3959857203) (lf 3959857203)) (node (lf 1745107) (lf 8634103159368411021388) (lf 1745107) (lf 1745107)) (node (lf 17248952559) (lf 8781541968785162420236) (lf 17248952559) (lf 17248952559))) (node (node (lf 88521223397517) (lf 1026906486007955484) (lf 88521223397517) (lf 88521223397517)) (node (lf 105015911276699) (lf 125355869110316) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101272279) (lf 1103469878763061256) (lf 15101272279) (lf 15101272279)) (node (lf 1007677) (lf 7969741119849947774998) (lf 1007677) (lf 1007677)))) (node (node (node (lf 2483200005) (lf 3522845) (lf 7674611234566125731872) (lf 2483200005)) (node (lf 88858040197222780681601030) (lf 1026932871938015243) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14430036163) (lf 8633913996089433210934) (lf 14430036163) (lf 14430036163)) (node (lf 15772442787) (lf 1103500667102363686) (lf 15772442787) (lf 15772442787))) (node (node (lf 1433759) (lf 3227975) (lf 7674728333653995716650) (lf 1433759)) (node (lf 97318390243469) (lf 8264979100320919928860) (lf 97318390243469) (lf 97318390243469)) (node (lf 6376005711) (lf 117661971955796) (lf 6376005711) (lf 6376005711)) (node (lf 15906726093) (lf 7231790286609372577804) (lf 15906726093) (lf 15906726093))) (node (node (lf 12282224791) (lf 3375473) (lf 12282224791) (lf 12282224791)) (node (lf 4094074901) (lf 14227767336) (lf 4094074901) (lf 4094074901)) (node (lf 102762974726248130400632900) (lf 8855464092651374805076) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1007667) (lf 8191075026037589147668) (lf 1007667) (lf 1007667))) (node (node (lf 4228112407) (lf 131948911853579) (lf 4228112407) (lf 4228112407)) (node (lf 69823216705583) (lf 963864886311043116) (lf 69823216705583) (lf 69823216705583)) (node (lf 6510321741) (lf 1103464381473275916) (lf 6510321741) (lf 6510321741)) (node (lf 141304358887647) (lf 7453340372176197894166) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1188972292462395396) (lf 3326247) (lf 7969885240535582031904) (lf 1188972292462395396)) (node (lf 22542605918217) (lf 1008923970718318603) (lf 22542605918217) (lf 22542605918217)) (node (lf 1630345) (lf 8265096208204882935862) (lf 1630345) (lf 1630345)) (node (lf 65427854647335) (lf 1103496271471706186) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 10805715085) (lf 3211601) (lf 7453367408067613327408) (lf 10805715085)) (node (lf 7449468971) (lf 8486421093999130017820) (lf 7449468971) (lf 7449468971)) (node (lf 16040714439) (lf 126458870415456) (lf 16040714439) (lf 16040714439)) (node (lf 69826438324303) (lf 7453178237092054122508) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 87970997764232) (lf 3473785) (lf 87970997764232) (lf 87970997764232)) (node (lf 7986405399) (lf 1008923970718318632) (lf 7986405399) (lf 7986405399)) (node (lf 52232641372183) (lf 9371981935014948159574) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007157) (lf 7969885233938512265236) (lf 2007157) (lf 2007157))) (node (node (lf 10625756950164884652048) (lf 12080734260) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1144019321196298414) (lf 8264979113515059462196) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 17114603743) (lf 1103503963892465676) (lf 17114603743) (lf 17114603743)) (node (lf 3162371) (lf 8191327228716233981974) (lf 3162371) (lf 3162371)))) (node (node (node (lf 95118293082253) (lf 3211569) (lf 7969759141945038684196) (lf 95118293082253)) (node (lf 129204361732267) (lf 1053968765702455398) (lf 129204361732267) (lf 129204361732267)) (node (lf 13758980291) (lf 126456320278586) (lf 13758980291) (lf 13758980291)) (node (lf 135805726941351) (lf 7969714090555602108424) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 12013707411) (lf 3211615) (lf 7969885257028256448574) (lf 12013707411)) (node (lf 62125695688745) (lf 1008892086491807772) (lf 62125695688745) (lf 62125695688745)) (node (lf 132506252353743) (lf 139653681234026) (lf 132506252353743) (lf 132506252353743)) (node (lf 140203773485263) (lf 7453232280287582666764) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10671579283) (lf 3506559) (lf 10671579283) (lf 10671579283)) (node (lf 8120623157) (lf 7822230229749414133804) (lf 8120623157) (lf 8120623157)) (node (lf 8191327264458147414166) (lf 1035953266674679908) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986798679) (lf 6125039690877872898070) (lf 7986798679) (lf 7986798679))) (node (node (lf 3422904355) (lf 1053944576715079738) (lf 3422904355) (lf 3422904355)) (node (lf 13624729795) (lf 8633995059783214399540) (lf 13624729795) (lf 13624729795)) (node (lf 53332690051153) (lf 1103500665894404116) (lf 53332690051153) (lf 53332690051153)) (node (lf 3293449) (lf 7305676349792728727578) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1335435) (lf 3293463) (lf 8781541976481743814682) (lf 1335435)) (node (lf 125906229436579) (lf 15704612970) (lf 125906229436579) (lf 125906229436579)) (node (lf 14295867589) (lf 8486529193584326639668) (lf 14295867589) (lf 14295867589)) (node (lf 1859683) (lf 1103478676735262756) (lf 1859683) (lf 1859683))) (node (node (lf 81605370723245044590002182) (lf 3211583) (lf 7969930279830390702118) (lf 81605370723245044590002182)) (node (lf 26941055082509) (lf 8264952078723155656732) (lf 26941055082509) (lf 26941055082509)) (node (lf 130305886871749) (lf 1053944575440011322) (lf 130305886871749) (lf 130305886871749)) (node (lf 130307900137643) (lf 7231979435594699227144) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 14295670933) (lf 3359083) (lf 8781587036667273412678) (lf 14295670933)) (node (lf 12148170915) (lf 12214255656) (lf 12148170915) (lf 12148170915)) (node (lf 14430134467) (lf 1080976068808933452) (lf 14430134467) (lf 14430134467)) (node (lf 132507191877809) (lf 8191291194421656813580) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 87971467575444) (lf 1080949681536499740) (lf 87971467575444) (lf 87971467575444)) (node (lf 104466155454618) (lf 11543707692) (lf 104466155454618) (lf 104466155454618)) (node (lf 1777877) (lf 1103486371437723656) (lf 1777877) (lf 1777877)) (node (lf 2105581) (lf 7674611229068567592982) (lf 2105581) (lf 2105581)))) (node (node (node (lf 73735) (lf 3277089) (lf 7969786161343779700768) (lf 73735)) (node (lf 88859811120685952352403462) (lf 963886877818667092) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15503909063) (lf 117659958689846) (lf 15503909063) (lf 15503909063)) (node (lf 1603345245797105700) (lf 1103496269324222506) (lf 1603345245797105700) (lf 1603345245797105700))) (node (node (lf 1187857) (lf 3162443) (lf 7969885246033140170794) (lf 1187857)) (node (lf 792728653582860428) (lf 112160655638556) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7449731147) (lf 128657088397396) (lf 7449731147) (lf 7449731147)) (node (lf 16175177901) (lf 7969660049559096819724) (lf 16175177901) (lf 16175177901))) (node (node (lf 118209782145171) (lf 3482023) (lf 118209782145171) (lf 118209782145171)) (node (lf 134152566751396) (lf 15435874344) (lf 134152566751396) (lf 134152566751396)) (node (lf 1098997070630109380) (lf 9371981933915436531796) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 111830139851395718072385586) (lf 7453250299084138692628) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10805829783) (lf 918828887084204043) (lf 10805829783) (lf 10805829783)) (node (lf 11732696719070832541742) (lf 1035922480349102124) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 6241755165) (lf 1103473177566429196) (lf 6241755165) (lf 6241755165)) (node (lf 140204310388927) (lf 8781505945485701529622) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 221195) (lf 3195179) (lf 7969930276531855818784) (lf 221195)) (node (lf 3288670245) (lf 117657073287254) (lf 3288670245) (lf 3288670245)) (node (lf 14564237449) (lf 8412679167994082541622) (lf 14564237449) (lf 14564237449)) (node (lf 15504007367) (lf 1103500669920936016) (lf 15504007367) (lf 15504007367))) (node (node (lf 11879456905) (lf 3375445) (lf 7969885249331675054128) (lf 11879456905)) (node (lf 11879702699) (lf 9371864809538799108124) (lf 11879702699) (lf 11879702699)) (node (lf 62128917192783) (lf 139653010145376) (lf 62128917192783) (lf 62128917192783)) (node (lf 110621361578709332299202606) (lf 6272613637970259607564) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 118757994446984) (lf 3375485) (lf 118757994446984) (lf 118757994446984)) (node (lf 100617327796375) (lf 123153356161064) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610110881991) (lf 9372026971011221946454) (lf 122610110881991) (lf 122610110881991)) (node (lf 958517) (lf 7969930269934786052116) (lf 958517) (lf 958517))) (node (node (lf 15100813471) (lf 1026919680147488820) (lf 15100813471) (lf 15100813471)) (node (lf 9371806279240076607646) (lf 116560312827956) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 123710025162911) (lf 1103469879568367636) (lf 123710025162911) (lf 123710025162911)) (node (lf 3252619) (lf 7010483408616565243930) (lf 3252619) (lf 3252619)))) (node (node (node (lf 774704907479523466) (lf 3326257) (lf 7453277329477995986980) (lf 774704907479523466)) (node (lf 102816082649251) (lf 1080992560946429963) (lf 102816082649251) (lf 102816082649251)) (node (lf 15772278987) (lf 139650460008506) (lf 15772278987) (lf 15772278987)) (node (lf 16175128805) (lf 7674584199774221926408) (lf 16175128805) (lf 16175128805))) (node (node (lf 14161207443) (lf 3318163) (lf 7969930293024530235454) (lf 14161207443)) (node (lf 91882494582086001678942224) (lf 9371999917527620468764) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 132506252353741) (lf 8265096220299510841420) (lf 132506252353741) (lf 132506252353741)) (node (lf 9372026984762366017742) (lf 7453250294686092181516) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1286173) (lf 116557292929035) (lf 1286173) (lf 1286173)) (node (lf 171531867439156) (lf 7527091331768779194412) (lf 171531867439156) (lf 171531867439156)) (node (lf 9076798001593970114710) (lf 1144039658134372452) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17114783959) (lf 7231844335302459260950) (lf 17114783959) (lf 17114783959))) (node (node (lf 12013838499) (lf 14228185172) (lf 12013838499) (lf 12013838499)) (node (lf 15235375299) (lf 8265096207105371308084) (lf 15235375299) (lf 15235375299)) (node (lf 53332555735073) (lf 1103466581167652886) (lf 53332555735073) (lf 53332555735073)) (node (lf 3244301) (lf 8191120065332397817882) (lf 3244301) (lf 3244301)))))))
set_option maxRecDepth 524288 in
private def p41861 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a7626580bc8ff71fec03a529b8a0a187294cc2e5249920564988814a52f1c34274529591661fba949c03f00c61f8c9015291a4760762947c3e724d94a3601f825d00a2001411b51e5a3ca027a945c2d3236d4a262df9150a50f039c8ac51ef916a23064ae88c0a2b301a416f80bc96df0d3c11f480384ba015601f809f1006256c3f78055000a46e245bc307017917463d385d0900f027c8f7812a80a7027c401880712b625343f788b700a6001c2154b69a2b213aa5b2cb6516d21b4c5b7528580960b8405e527f8366017c93f52838be613aa940c35910a949fe078927d86b2486293dc4fd017949e60158074a40712cc01f9202a4ef00fc2165275813e200c4ad88d509d149ce01f800700a52036406809ea4e300fc095526f8d060c3a936c68b08e1455e2fe9156a4d71fcc46c47df807e1f7a934c7e30861499e401809e80b300fc02c51b9a37208e24a2c963128a1cfa932c729061d498e01f8257005e0142930c38b0779497e3f98878a35f46bc02c525d8192096c1668854a4b700fc0295259807e00c402952578bfa13aa92ac0a5016e1e9c36f91cb8e160c3a42ac03f23fa23fc42a8237001e00148e551fd807e1fdc40f91fca3cb479411e52538f4e0f0a451c93111454946394830ca39f027c8e781d8a49f47cc413486591fe2192457c94d115d22f645388bca49b1c6c187524b914a23fc41547fb8ff6027a402c805013d455e04f84eb22ae200a924c0d90611491e90d81d4a48b07ec1115243807e0304038805324831fcc3ff426d871609b28d5c04b235548fe030826ca47b25c444ac963112948ee8f9883ca473180466c523781b20adc1845235821232fa03fc06501b20adc03f523385c20922918c79b12a2258c4b0485b927e216a917c6c90cf91fae3f588e6a3570b848d5495392aa254a405c80b013d46d6478890912ed23864b188e090bb46d442e47ad8ee6170c3d6522d85e20f6a915c319076a0e428f1c0d723c525b64b7896d232d48a626680bca44f03543f252258e121a0c38251d5813e475442f522392b62172910c1cf0179487e0fa8655047d48764a68850a43720f43f9c94d0fe54866020809f23de04c2449c96f1125485e42f887705fd1ff64ae87fca36346c417f51518e7e1e6c8a88942a42b48443d652138eb2465c908c79b22a225b2907cd4b1215481631f91c58e7e471448551ed92ba217a8f2d1ed10a1213602192048ff7200c4ad87fa8fcb019403f47e3917a027c3f2880c8fb3213442a87d90fc61fbc45d91e4a41b201c04f47df813e200c40387d90fbe1fbc45b91e5a3ca0152905c09f085a201c904c94d116d481e42a88ff117548160fa8238a4070f9c216520187ce155c21951ff81e247aa40dc0410196099404f8803100e1f643ef87ef103647f60288003025147a68f4809e90ef257443b51fb83820f6a8fcc06b23ef131c05e51f5a3de027a8f5d1eb013d47ce4a6881aa3e333ec67986d319d947be40d91ed929a201a8f5c8090cd204a28f4c80b23cf0c0443ec7e310f94796003842ca3c701940cd807e902f256c40b51e1808200bc06491df80a246be04f91af0fdd20a64988828a3bb071c1ed51db85d20f6a8e3d1c7109947660d88128a3af256c426482592ba20928d2c0a5234922ce4ad88b2a3ab257440251d380c20b2c06791d183aa027c8e7d1af1071473617683da903b20744988852a39704a402891c9902e471e4ad87ee907720ec408c95d102147164b78942a38707bc8e0c339006e08628dfc7e310a946f6176836ea37725c4490c963124146e642a809f0fc6202a8dbc1f5046d46d63ec887505f946ce17e91b1813e21d48d7c95b100546b602582ed235707ec12451a980960bb40fd824aa34f25d449ec7110fd31fa449e51a5814e0f6a8d1c7690f5644fe89f878c8fdb009c11147e792da25cc3f687e7126e246c38882590cb50f662c28b9287af0f6405b83d6a3431f3c37587c6a33f1d8c20f853ea33b081410387548fd71fac4ac519b82760dba8ccc079095d465e3b491869103258c44051958236464e3b2831b068146460ae918f88ae15ea8c6d1630051462e3ba87aca3131d8c28a8593023a15028c3c78f0f5946163b1831d023e0d024a3c9470e7d20c641888e392aa238a8c1c0e3061123ae4b788eaa3030e7c1d083290511220e4aa8882a2ff01e40f281a0a2fb0ba4143517b85ce0a228bcc6b708f6129a8bbc96d12de24da8bac603120b254c4aa8904a2e707fc0fe83a2a2e30e7c1d1806903fa0ba4144516f8ade159c08243c1859e0c041e08875113b256c44e516d917219a6498881c8cbf197c3348754a2d70c7419f5169815e02d401451678eb6190c8b2c79b121e25544b2516383fe08043aa516189b202f28afc02507e60fd4091833d0ea923d64ad88f4a2bb028c05881e8a2b70c3c05b81e8a2b322cc8abc95b11a915f6089821b005115de2be874b0aed183e30787a2a2ab087c01451538e8a1e8a8a8c96f12bd453e1018286a29b2544486c9631219452e15191498f3621bc49f8966a28f1d148a2c6c50f45450e33c9136a28313cc28380bca27f253c6a5c96f12d9348e6918d2d0b0a352a691c5870b12348a89ecacd075631ea89dc3b1173944e628c851b005144de10182e704a144d62db8494a26744cc1bc8c3f0b0e3102899cb390b0e2cea3c6c7590f19) (q (ReplayFast.packedGroup 6 0x8da99fc31b067d4cf60779308a4cb039c932527f85a649fa99dc4d508854ce602481cb01794cde12e8058a66b1dfc3e885dd0f9101ce015849124b6490403953338ff2237427553318d6e1aba997c6b3265b1b94356532b87b64c6c1ee5329897249d2993c34f25154ae602492b8a64b075441e93238fe6496a990c02b24b5184630881e8a63f1af43d1531d839e0f520b2c38b0366059298dc3230745200635f82c480e301c4400883f03a94c6617181cf253d45860e79160a62f1c1c382862f0d5d4c562c88515233d4c4e30084e6a6230f8c215530f8dce02f2986c8a710ad4c2e0798140a5b7072c02492daa61300dc19c810aa60f004c21652ff89b24bfa8b0c2f122c14c1631486ae902701c408588130ffd4c0e35986aea60349ac273521ba436075a97fc7c325e14bf61a991d8a5f70c5c1c752f9892201ca392c60103ad0056095866900291c8639287210f454bde15e87a2a5eb458c112523b8bf6153c0eb923b02554bce2ab8130a5e30bc4383410d8a660432977c34707a94b8e97183d4a5db0fbc221527f83ea475c911823724fe09c2975c5490c9e110a974d16304514b9e8df87f700b14b961eb83d50efe4b8e17887c4a5c30f8c21652178596485c13752c185e21ee41ed52a3a43a2362949c6b70f454a3e3e182f107b94a3640b91d8a4ff0d1c93cc38307a949de3f9805890bb1ae416143f580c20a4c0f7885c87e70fd41f98754a4e301448e491d8a4db0bc43dc83dca4cf1f443bf85dd0f8949764b089070c05431623390c486e308dc8df87f700a10da61b4874d06e1481e903842ca4af218c45183bca4ab1fcc0285243898a495242ec2cb10b91fee02e87faa373010c8dc51e58086479290ac78f242948ae064928ca43f12ec94947d9808a1f628f0c1ab23c109b6030826ca42703342735201896e495a8d1c2cf0605462e031926ca2b7018c94745d1898a174289dc2d924fd44d6022921e92df12f4900496b8f1e484a4b4c05d2485259e071915a92cb06ac9604963809a4a8a4afc1ab24e125760d5925c92b712d493b495580ba49e24a6c7932455251e3c791a2927f1e3c8c54051807e014202bc03f00ad1a5e3c886968d271e4434946958f221a52348c7910d211a3e3c8868e8c831d6c320416580be059211bc043046d01d602e807484df0184137416780be059a0b5c05f02d510be022842e885b0114216407180ba01c2237c06308dd10ae022842a886701142194431808a10c20b4c05f02d108ee021823a847f010c11f4239808608e211ec043047904c6020813082570104095412d808204b2097c041025d04a6020812888db018c236407380ba01ca49ac4e122690cee3af833a8a7b1d7429e453b8eba14ea29cc75d0a7109c6030827088e3018c23847a98f1e1ea21c7c793071d0e4e3c9839287231e4c1c845378eba14da3d5c78f0f551ebe3c787ae926744ec56646438eb6190a31ec75b0c7918fe3ad863e926325544a3491b92aa246a477c95511dd222e4aa888a921f2554487492b92c6257a465c963119521ae4b1886a8fbb25343ee488f929a223a409c94d102524264ad92668faf256c3eb48bf92b624aa454c95b117d226e454889a911322a44444873915221ca41bc8a9106d241e484890691e3242447848e79212239a468c90911a120d6484883483f324fc0fc4925927e249248ec93f1239233e49f88ce922324fc48847e192de1f8248fc96f123d245e4b78916914f229c49a4901914e2402479c8a711e5237645388dc91ff23fc499484b91fe212a47dc93111f522464988890907f24c441f47db92ba1f6a456c95d1159211e4ae88468f3725ac3cd496192d21e6a4afc9610f35252e4af879a9293259c3cd494392ca1e6a39fc94b0e7d21164a4873e8fc3250c39f41f9908a07e200ac7e100291f763ee80148fb71f6c00a47d78fae0052923c0c9007e491a96fc38b03660b541de528b80864a2a8ecc0f100824762919c04b24651eb63c787aca2f701a48bd517d80d245f2043c065010d020e032808286871d941a151438096450a124c04b0491120e035848284a3012c128424d80960932125c04b0495093e025824e851f01a4147428780d20a1a144c06905110a2e034828aa29f01a48a7428d80d20a322a0c7630a810506024814081030194040408580ca0212326c7610c99151e3b185468a871d8c2a1453f8ec614fa2a2c7630a890d063b28340868b1d941a2433f8eca0cfa0bec06702f945ae3b2916aa26f012c89b52dd8fa21e8a96dc2f12451217642e826ea48f491c02852d98c6a00a296bc7d50f4521be49f886ea5ab1b141604877859e033c17e485f90ee217a221c04d088546de12d91b6a5a747cc45052d18be24b3e28e85b0a4c31b943e787ca914b23fc45251b781962152428c2d9008606cc9308851236d4b2612c92c8a59b06c4965c35310a92146428894d11414b2612e8e98918f229c46352c789f6129a411c95b10454b161a98259163d4b0e233815aa58303b409452bf80ce072494f52bd81ea00a295dc04b05de199c12752b9837e02f295bc027084d4ad60998104a56707ec11252b1887e15ea957c0df255b0b8418751d5a3aa09c2955c4d50cf94aa612991b296df010c5b7480984a6034c8d9409f9012027a953c37918f94a962d0861ca547039c26480bca54314448a8529f81ce) (ReplayFast.packedGroup 6 0x19403486c304420b12a7dc4030a8553e6345908ea9ef23ac2ad54f58ef218948a851a18efa4682a79c2130c8553c6310875b22a153be03580670b5d3b1ea778ecb090e3b1aa77c48b091a3f0aa76c4e124b953aea2d8604a9d3500ca1754e79a961eaa798c6b31e611cfe39f94e591ce14daa71c8e70e7d53862e0896aa9bf1abc35886b30e0d53762cf8540a9b71b243d554d18d7a5342442c9111109536608381a2a9af163c9ec54d58f3620dc0c854d385360a4c7834eef9dde0a5c83d54d180d6019427f84aaa99f188c31f54cd80d6019c2eb85aea99701ac03394c6a9931e4ca0148e9911223a2a63c5170b61181e4bb89070c0d197632e8754a98b25243f4870ea9871afc16154c1924a226249ec93d129152fe4a489110c794de625d9378a42348443d554978f260ea4a4b532d80d6019c28e85e70b653cc6035806926593cb67988f2ca94302ac00e924102813cc6a508f31030e3b82796cf2d1fbd52f64738538a977177430c54b9a01e411c0c18f12a48301ac03392ce92ab00ac92d924112a952de3b287a2a96b019403394b383c60682a58c7eb0a7152be4988972a95b1fa44a454aba776250aa54d4030a6d529e372872aa94b1d643c689512947243449587330c7d3cb679681891da552860c081831d69527e0c38ee8a93b0b9c101824aa9374724094549985c2522aa4bc26b1296224c1c754958f3a524e104820b0ea952463ce8329291f1d5410583a2a91b0184165880aa91707ec12551ef89760f9c21991ef08e1522630685f0a90f12fc1f386550865521632a8430a907018c25e89088433095c0f68218a22717e42e75051a22617e43009050a227444c2fe904ea903071c1cc817ca8ff1dc43d5547d81c651ee0e080bca8f3038c0e180bca8ef0b7c155947583fa0a1a4b6c96d129d51ce21b8028a8c70124a3154718a3a4ef2a37c6230c8151b6a2c80bd00ce0e8aa35c48b090e3adaa34c71128cf1fa44ab546591c6248a825d04b0855518e0268576a8c3039406b8ebca8bf19e4128545d8d1611baa2dc90712c1043601c810ca8b301a417480bca8af1adc355545581da03c475448078082201aa29c7d10f895146318944f8f0a1d52a26c0a9014e1f0c382544b80f60b0a42fc2cb05fa217c91f5449859607bc149826ea88f1c341815445838a03ec0a051f5835647d40975443838e0e6417483d4a8830e648be543f8d2250f61d9943b84d20e72188c2bb01b2020a185c311014e0c2aa1cc26b0d9a42caa1bc07d0349237e3cc942f0b86237c6a587a8a86b1afc3d1543386a23e5aa18c6210c7d50be28885830a7150b632d8917121550962889424a40b1884902542b8f32160c2e187ad28531814a13c90712ed50962c187ad0a72238c4b9542382360d02a10c51d0b59507e07a817ca83b1b343d5541b8a2e467aa0cc925278d505e17483dca82b175424154138a2e14faa08c6b30f45503e06d850ca81b18f4a05c90f124550264a487e90e25501e06d8082a80b1d44326540391ce2582a00c5170a814ffe23d9350a7fb0c741d153fb91c2243431e87390a6d4f4e20193d2a7f3145c2a253f784420d0a9fac31d06814fce1108344a7e301f40ba81a2a7df252c48f8692a7db04ec9f5c7870afd4fa618d93cca7cf1e1c1b653e58a2a150a9f1c4230a8d4f86471853ca7bf1f4c3d1529b8fa64a6a9eec8e30a6d4f6e4a489250d294f6628a8540a7af0c6c1a153d5923e21a29e9c4f922f14f462cd853ea79f109432653cd8f0e04ec1b653cb844245aa9e4c27d07454f1e3668692a78b18a435453c388f616aa9e0c787027616642bc53bf880614fa9dec1750b594eee4718538a77318b43158028a76f247c4a553b58b1214e429b81070806069425781d109ba18229d9c5170b5522de18288b6a7631bbc05e41e583ca077405e53af82420d0a9d6c11d0a814eae4378898a7530bc438153a7821206429d2c873054d1116222853ea7470e4c449882ea74309f4355539f92960c5c4498392a46348c43c6539d84fa0e729cdc31707254e66175939783fa0a229cac06300ba4e2a9c9c06300c24e129c8c12106894e3e34a878d271b254c491538b89c2125a9c4c7c1073d4e1e265850b01794e163118694a7071dfc3e65381808622ec90491bf241a002c11c537f80c612fc484537d80ca035c05e50118cb6247442243c587160f127b9cf7303624df27b9cf731eda06e48084f73836e06cc0dd8f728c230394308537d836a06cc7de537b8ffa22d29bcc3e726ef10b494ad29500a14dd60e180e5253925be020855712de45b40985373859e0ef29b8c7650ec2089a9b7c62f0d514db6167880b114a0ef23fdc0c5091a00d43fd536b806210b4825d29524b53b96772849120954da6172871f26cf133438153658bca4d8e28e85aaa6c3071407d817ca6bf1b14256535d86a204a29adc5a10c2d4d66080831d02f94d5e0d69246a6ab06dc1ac8128a6a7192c213845d0a814d4628e85d30b554d3e0a0856102c14d3607a81bd032a05f29a5c22b044a0c7c1a04075818e00d42488074a60b1ad4982534582fa040c2d55217852607bc90b52d98fa24d1233ac63725b119be33786750ea918e631c8754a6930d6496f53478f021f129a2c5950bba18521fdc3fb07f21d528eac06105aa0e2c8ea534384ba4a2a9a0c6ed0f89471e0f69263238e))) (q (ReplayFast.packedGroup 6 0x145c08e85448d3b29fc35f89c68d37275434e869a93731384301469d93961a74436875f143a1ae435a89b910e221bc468939514ce175c518878f12911a76b0c86b914391a6e4ea869b2c361a741d389f28d3b1a6cb0d89cb00be018450e89f30d721ad418b89b927560e4a34dc86d0f3e018c02e869b0d3a125c26e89cd8b42185234ec69d0d6a1ae44e5961311a621cc4dcc05d00c2585c4de469b8d3a1ad435c89cb2c261c2c43684850f3e01740308a6709c24e5446988cf10e6273434d87c52c2e26e2b0dc9cb02ea16b42d7875307461a7c50e5619875a26f234ec9cb14391a6e34e806300ba018434d86f72186503c77f5617854e284e10b8a12939b1d7c4a4878f139926ee1d383ad137529d63a6839c939b017403089cd2c1a29d24fac05d00c227d4b0689baac270ebc1d6899d0d722622b08c3af075a2622b06c217054d299e436806300ba018453386b90d6a270c53183ad042e0a9c43888d10932100c2028a43140f145c4fdc59f0a7d272e436806300ba27ec4e589bd0d86583449388d1272a126424b84dd2c2621b44e589fb137a1b0cb06892711a24e5449289750b8228c436687a9141e1dcc2e98a06ac1b018c0309393278e29d24e5c86d13f6583436189bc93731e044e5837713715836436806300ba0184b068695124e23449ca8499092e1374b0896139426584c507561582ea5702b09c4050f3e18542cd8a00ac23175c507560d8c46284ab05c75f276d27ee3c8875f00c601841d693ef00c601740309149054a1c344a488cf092d21b643686c113f521b64368a1294774e4c10b83ad14734e9449449bfac1601740308a3b137e1acc10b83ad14724f5615393d52725582e35f86c5147521b6436960d0d8a27ea436c75f00ba018410b83ad054e21ccb05806100ba085c1d682a72c1221b2b06c75f137e1adc4e387912726188c4918925121e5832b07c32306d558364a483350c7d582e399879aac13243c31f56078b2214fab02c59b2825580e2cc8576ac03084ca1855ff85c2093aafec023044d014e0298001001a412aafdc1fb049957e69bb823aabef032caa855f587c600c412e835300ae1fbc45991d7085a027411e55f3a392496aaf8c75306dd57be0169356abdb0c741cf55eb87c610baaf4d30b02c1579e06d808490ef0a4c43b55e589a60bac3528702aaa34ddcaa855e383da095411b553383ea54caaf0c77f0a3a179c2ba55df8bce5082aeec7d10f91576e63783ab158157661d58ac2abaf1014a37549f875e0ec45bd4edb9db6527c7f255d58eee1db43b98d84aba7037c18755d187460aac8b855cf8212509268ccd3d080a3462ae6c64329fe1c42ae5c60109d557260f682d9046d571e06a8080ab8b0aac32595c383fa0892ae0c5170b5956fe0e4941eab7b18cc014513f8ed244fc3d455bb8b6a1624a5255b987ca121c236517b840645eaadbc2d9069e4792adad4930eaa1a9c14755b381920142ad8c667049d4d1e1ed934707a956be35b863508f21aa2ad6c7d3286956ae035804906ce0d7c8ce875507fe00a2ad4d5a91972161466e55a98b06161c66155a783960f72380c1fb04a11bfe37f80bb0e01569613e82c0a85b1884a1886cf2859568e3a487430e9e4674ad0c2e104951f8e02f80450a9a06d43f1931094ab29545208587147929562c4858514a9567e2868468aa931954aa4559d832e0202aa6c1ed2a99516ea2d8608a91b48fc432948cab370d1ca214071818601c277bc05d00c63bda76dc18903023b6aaccc7cf0f45565e0dc95958aae04aaac9c04d00324dc4713559180c207d43ed558f8e9e1512ac6c0170b3a048aac5c35912b956263678658ab0f0134024874f0e9215fa3f5c7eb0f1956163a6857eab071954aa5558183ea46e2426c2d31099471e12b91c6aaa70044219554d84a6554a931c1752a99486e90d9262aaff1f844a7557d91724824334920d001204aaabdc74f0e9215eaabcc8c1109d55de310863caaeb0b649405573801a10caab8c817025155be3b487a8aadb11ec354556b8d8a01f42575569842e190a9bbc013000a4ddaab3c485084d559636187a2aac7144429b536b87c64daaab0c25304ae3a6aaafc23f103a04c2aaec175033d556e1558308a80b1b0c1109405067d5566025804906360dbaaabd371058955563fa88b924e610aa9b9c1ad26e5554e16691b8aaa31f6411c554f851e5536191839eaa9707b4aa4c2db0471551e2739255a4aa2362205c4b3090e11b420588af1185551631786b0aa8719b4a4553418f9e4d02aa0c2e704060abc8bd86b30619183607181e90c1a05728e8c1ad23a154fe3c087c6aa7b4674124553b836203c4098553981ae065c3f25537836e03b49ae553587fe1d52a99c2d3047d54c607f856b02814d962399364a8c7165430a9463228154be26986a107fe120a222c5dd0fa2163c30a8515088a15d2a96c46b0b5d54ae28081e50c3554a64a489250d1d549e122836aaa4b012c125801f0179548e4a8890d0c791bae37595218efa1f12a8fc76b0f19547628a951b8f0e1d52a8cc6230c79545e0e09458aa2b1da43c654258b6a5092a89c0830341544623d84acaa1f2344489550d8c5209dc355550b8f0e15d2a06c6cd0c4650343475509864204641a155078d96189434755058d8a01f41615503882e00a2a80c59d280153fe487893aa9fb) (q (ReplayFast.packedGroup 6 0x267606791a2933312fc8c549898976456a2e8c1bb0ba125a616b913492cb00ac4b44899896656e243fc6b92a1911163bf844490e30bbca2f486d839e4a3a375c5b5285d18460e186108d3f01044b2469d874e270234dc31d073917fe35a93c48bef1984ad1448f8f9e1baa188c2e7229d025604a879913aa1e7c02f805d00c21afc35986bd0d7617dc2df85ff0d360c44768848f0906131c11585a713863bb2247c3110d7e1acc35e89d5012a1e6435d85f70b7e17fc34d87a100ba01841f88efb091e1c8478043118d7e1acc35e89d5012a1e6435d85f70b7e17fc34d805f00c20c4426884830b4e0fc47fa9407091e3fea34dc2b51472134424185a7004e0ffc1fb8a668bff0174030899d131226944cc45f78d761af438589bf146d0c4635f86bd062202a404143118f3e275404a86bf0d661af435d89bd056a01842418523004e0fc418885ad0452501ca9c907120ea186c24785f714690c46030805f1ffe0fc4a0395392172432c30d9039091e17fc51a42af8d7e1acc35e82af056b26cc041409593aa1d7c031805d00c21a6c04a86b30d721ad44e48a71075a085c1538873056a0c446e8879a86230ad404a86b30d361ad453889d510da017403180610d7227241d68217054e21a444989c113f2121402f83111ff205d40434311856a0254359869b0d6a29c44ea805d00c6018435c89c9075a085c1538869112627044fc88730ebe0a141148e2b0f350ad604a86b30d361ad453889d500ba018435c89c9075a085c15388730ebe1a7c15a8dc30f350ad604a869f0d661a6c35a8a7113aa017403086b913920eb410b82a710d2224c4e089f900be0ad42d38feb22e608a215ac05d10da01844e483ad054e21a444989c113f21214157ca31010d025634d89d50ebe018c02e83110d3a1e4415a88711e3622644d0805d00c2018c77f886d0112000404a809305221b0c15982af14e23bc47859393042a0bfc493887910fe23443f988dd092e01442758e6d0bf2119c78c4899856a21c402e80630d761afc4ea889904563bc244cc6bb0d7e26f2438c9d50d361a743c8875f10e222644d049c58906145c1f8854491331aec4ea869b062221c415a886d090a1e7c02e8061113228e44e584c7138a270e02e80611e02017c7688f0506723ac40ca8edf0c3617f44e1821714c5272e15a806100ba2754436848506221a6c438889914721aec2418027139528e602f805d22f6287405d84d3099e0a24145820b02ea16b47678edd1daa1d2c5274a1d8906009c1fe93bd051922664ea869b10e2584444c49cb845226f477649c584563bb24ddc2890176120a44cc9d50d361a743c8806300c21a0c50c960b113126de3cf87c50f961d2c1cc85ac9133189434a43938caa554215ac9d50d360c4434e87910ebe0e4c15a8899134327241d68a1c9133226406d879f01ae186c06c869d056a018c02e80610d76268486390c3206a17f44e18a3b14c526969c9821714712686053869d22f60a2414581fd2c32269244cc69d056a39ca15dc1750b5d0ad643687a10f3e022400080950126018c02e806105221b0c35f92f705760ad453890c720e642ac9c98215124e0bfc468887910fe125c3f988dd00a213ac74985f921890e4e4ea869b06221a74436848500be018444c80a901b6120c01383f107fa16b44d089b3010e28c40cc89bb0a8a0e4c4ea886d090a021c51889bb0d7608a44e249a18ebe1afc03b89a1075e272a44cc86d090a21c40414393939227e44db831711320e4a518c17513eb16b43a983a2938b21b43cf805f00c21aec4e289bd1fd641e483a81970c3640b42fe8a63080a290a4e2c05f00c6017403084991fea23244698175112621cc4e089f490e31afc511469d90da018c02e806114fe1a7435d83ad10e1270602f8061273526ce05380a90512009c24143118d362754436806300ba01844e2831114fe1a7435d887194da085c153887111a212642018405140e292a188c9d50d36271443684850ebe018c02e80610f22272c18889b31dfe28c410780870f364e944e04a3180c2018c839805d1dfe1d7c43689cb090a021c031806100be3fe402e8eff03320ce479f49b38622275434d8a310ebe27144e5917b1cfa029c144828b03fa1c8c4d2c6bb00c601744d289bd1de1269635d886d090a017c03180d5010e26cc0cc8399134939f64ea875f0d3627144e5917b062228c435d8e730e4608ac02e80631de23bdc35d8f0b04a63a62509c4d905d602f24deca13137939ce4368485010526ce7f78fed1cfa3a624d2c17f00c6017403081971ce639f44d989a527aa3a664d98217134939f674c8e7d04b641fa74cc25304ae3a62739d06b212a3cf484590311d120984af7431193aa1a6c51886bb0ebe21b44e289cb0f221214044800d0002025402f806300ba01842688483004e0ffc1fb85a70452299c7688feb1fee020c18880d51fe639cc13080510fde22cc216862527b5299e02f805d22f60a3414480a705d20bac041839f1dba3b54767874d149f195433e8a1894631d7c4e289cb0f22272450ec949136f0174030886f054e08444db49cb8f221b0c35f8a71276e4e4a4e2c3af075a1a744e089a10d7e26224e0c86d00c601744e589c90d7627149c9892711a212642018405138e27024e5c86d00c6017436186bf14e24e4c49388d10932100c2028a4f138f) (ReplayFast.packedGroup 6 0x29be02587430e82013433e87610ebe29bc4cb8a7d150229dc08486cf1bf90d26239826900d611ac1a48ab517b23fac1cd89cf1c0b277c5f44d698eb21d7460449df97be1d7478049d98d9e51fa4e7cab509fe186c0de817d0046005c147915905d61caa1cdc47300d61f2c5e782eb09fe0a3c30d8019069b06f405e43498b5211dc134806b08d605ec1cd839904f21e8c3a087c900523bb43b087410eae0124025804d13be27844f289d913ce0dcc2bf86230ed2273c4ed86950a22248c498834d069238126b2c7911e6e25246b294191ad1425684a90b9875e2b12855c4210c99425666a875f1e6d32563af8df51929266e02091f482ef05dc4cd507f8d9e44fa83cc79127b5266e5418833156a4d844cd8efb08ca118c0ac50758f1e24ac4a89514a0e709e40bd8028950705e44cd847300d613f45328833150541c69c6951ea0d7502c31f5051959e40e61bd8a849d9f33d41bd8b4099cb3cdc3c88ce91d9e3392539c3af159529be3c88f37129229cca0c8a6e9fdb1b2c896499b93363fb425750358e4e192c163503192a21e327f6c833156a4d8477d8feca05b37d455c4ff99bea2aea7facbd307562a627f9cf3717c93fbe6fa8c9e9fdb056c22f8156948f16040ad499b895e11dc134817b04f2291c25784210eba09e40bd847704d201ac23580291bd237824cbc9971e6e266a79fcbdf075e2b0278dcc01180a3c663ad8f36948f01ac2358421005226464ec8a491322291c3af83af1e6d37a64e983af131937865088f371435325e6738c9386ee310a62dc7410f4530663b087a297ab080c173828e979f1f2c3e4877d2bc92ade2278eee956b029c052828f004605f24cacd4106ee316a419c0f502452026575837715591a5e9ee892282ef16a40b1847308ee09a4035846b00da0ac415684a1093a01ec7f5817710121e744ca8a6526c22ad4326861f0ea21d2431395b505d60b9c3e68373179e2f544198697197120ce3af8ab68d2f0ebc9d38833105e249444986972736324c3698c9697ab37846954bcf97ae2a7c60c8c17183a2f3c1d586d3129a530434b4ab597aa1d7c55a875f1bc22f2c55bcf3d156d2f565eb8c15153e2f6479f8c18901301ac0b1826908d60a443d187570ec226545328bd510122ad655a8df5190d20260b189950eae09a47998809021237d455b48099fd63c6405b82c905d60b9ca0f8dfd1bca378c6fc8df31bd637a426280430376202278ccfeb051e02f40118203034e06f40918de51bbe378c6fc8df31bd637a402182d901a212dc9544de195ea32541d78f1a97ab2f5c60a8a9f17b23c6460c4a6584ea05e405e499594ca27744ca8a4117971e44785417780d63fac15885a902c609a423581771bc24d847f687610c9a1d443a486272b6a0bac17387cd06e62f2c55a8cbf0d0a322a5e5ca9d17aa30146018c0b17960eac3b886d3076a253491e87aa9fdb09a42358f610ebe2ad470cccbf1bf71e446fd8cba956b0e9c1d78ab499171e443af894b1bea247c64793c7191530ae61585f90c0238627f5c2e92902071c00b80bc9ecf1d7c79e8c889ec3300454e8bd5180a2f6479fc75b1e33188c1d593da9bc301ac0bd8279154b27fc0144177856216a40bb87610c9a1e8c3a88749154a56d417482eb0f9a1a143ea4aa58c9a082c035817b02f2048c0148a8383d229e60248a5b808e055a4cfc99f14f22a0c52d81090da6170c7b341778eba01b40b1826908d62a9478c817b01ea05dc0f48de0954f2af41bb8aa69e7b0e9c6fa4f198eba058c134846b02463c640be81bd1bc33ccc6f08df515762ae479bc7911bf7188c9ed4df58f264e7a6f0c1091e1637ec6fa85fd1bc13c660b1806b04ea05e405e8f1914353cce1d383af15653c6e08483172746064278cc791131a3c2e3ae83af02125352782ccf51dff0ddc6234eef8cfa1a1a749c2eb0e092a963ae82ad0b5209a42358eef0046005c0bd80fb01ea05dca2c828f17b20bac5528eff1d262fa4780ca9917de2f4c5f583ab1d9d39f62c08e7d0bf2180482885331e6d39f673e910f0bf64132749d3830f9a1df43c08e929dff1f3c0f48f00954b1cac3e58aa49ddf01aca4081231dde3bfc134806b08d6274c014827304f202f49b081bd1e033a642c08e6502b2115cb014effa7061f343be878113a600a413c8e9297b31e4c3c88bd89ccb16242c18c12954b2a9474c4c2b9c2e17f47324aa58eba16245528c2a9df706f40f44eef85d652047778efb0e2e1c1277dc06b0f62525477bc9d300513bc63c893ee9ddf1e8c3a087c924492a9655283ab17b53bb63c78791185930ae6188c2f18563b7e3c78ecfa76e4f1a74ccbed17d22f945f795150c464e3434a4e938eba2fa454c8bd317c22f9c5e4879107560c6428894f49cfb14cc7b085fb1e6539ce06695469cdb07349a74e2b835e48ea6e8c1b323a9370e12e92cc94ff0334ae547e389821f8a3d0c7a12aad29c63b8958894db0334aaa4a6784ba4b2a205c3e50815298ea698eee949f14749e04a4b81a6511a46fc77311bd290e25b911292df06e44b743c585aa0f1251dc2cd236d28e6066921e946f1ae4ad24a35808656424fcc1b502d5272e3b1951c843300bc10c49c9898652124e1c0c725f12706171947c937f070ca4449bd8fa252ea4d9c0e724a126960db935c80e7031c039426d85aa09b24d0c0d12401)))) (q (q (ReplayFast.packedGroup 6 0x29a60699274949b0de45a049e39e7e3c6a4efc7d30c351a4e3e78c5b0f9100f6035847708e600f403e81e593be308c0b9816f03ca1a4a4f0c2e92a5651620f2c9e100fa01ac5ec81e48d2701ac23b847300fa277c61181730d2632724c8cb25112f0de4619469393c601ac23b847300fa277c611816f0b5227844c882df22b20a3c07180df01ce50dc25781070d2629e23f5c43f2bc11a4e201875f02c609a423587eb0faa1e8c3b08693074e29a46b28a4d112e4e6a349cc6f0d2631fc3668c7a8fd7100c3af816304d22f3ca4a87670f021dfca22815f0b023cf46378c7d0fd614f25e7c75f04d211ac5e793470d92325479e8c6e992b1d7c79e869398fa1a4c639892311c62bba53cc40302c609a453c8c79074e325476f939a912f16249f088969dbf225c4718f6715df162429e49e380d611dc239807d13be308c0b7817313c62bbc4f0807d00d6079616382df22b20794280935a984706842d685251846327657782c69847278407181db22b1278e4c889df13c201f4239847704d211ac0b985a902de32744f182e928865164147878103fa524ca4a82c70ec21f1417a80e70d9212bc2018be90d26248c490890f127254643888c22993b01f464e8bd9058d327674989e117aa01f416f9159051e039c10584af0faa1e8c3a0876108923bba4f1c07d08d62f3c5f48bd913c60b1a5ecc06b15df07f464e49e393c201f413482df22b20a3c07180df01ce525425787810efe51140af85810842278a53cc75f193e0e9c7f749e1803202cc14749df932201f423b806b08d605d413c93f128e206842d6810701f2050c3a5874f0ea6451c1cf81c10052012c02681e306de49b433e89ff1436283450289df28ca1baa4efca212a0e285a4c8c47308ee01ac4ef839b00fa068c0d085ad01f232740ed899093bf01ac23b8473073601f40b9816f193a264600c81fd116e0b1a1cdc07d04ea05d413c93f1034216b407c81430e961d4c8a38997073e1f3ca8b81c1009629da01ec03d073616b43a7852506e611dc134806b08d6576c4c88cbf13c22f624c8c47704d201ac23589e11ec10e6e01e83730b5a14943a78745284211dc035846b14f22bbc1cd89df13c209a479989909bf71b3489f4df58d963bc24efc47700d6277c64e81fd0c9a128481a87a293bf3ccc3ae826908d61e8c3e98f371e661e443ae8cc9158e335408494e887371e44134846b0736277a64dc1fd0c990e6e23b87a31fea1f4c134846b1bea0e6c0fe864d094240d2577c3730b5a14943a7874b0a1e11dc134806b08d637ec70287d113c23ccc3ae8f370f224254778879b0d92226c3e683b325f6326c5778ab89c0b454c2d64dfb86e63fd423584770b5a1d3c1b9852504d201ac4f08df58eba3fca53cc03d06e616b4287942117d229e45658ccd19ee33d40848d7f8b0a14e469bc8e712b254524f0c9e11939339622484ae993b0a3c552c0b3005129ee092855a94f32fa453c87d1228d29e6799875d18f2333467a95a90f261db49184a4988ba12ba4f0c1fd2155267e4ac878c86e716b429287530e9e1d2c3a2850f284209a413c839f0f4627844cf87d30fa211dc035846b14920dcc0144a538d9a251a526cf371afe3b7c6be43738ebe37a41b98a2e9493286c014499f84f209d4239826914f22a94749899f075e2b2c2358ac507662b445668ac30f5a46ec9e3499f94f22a943af847700d611ac4cf8a490052293476f8a5294d33cdc69b8edf1a7529265248028933f29e4552875f08ee01ac2358c9d024600a4025804d0cfa29ec4cf8a6894f73b7c83c862514f5327666c83b315963334ae78cf6954b0f2c5528c8b875e30b65678ab586ee2aa2552c47700d62ad45524bd98ebe37ea55ac3cb08ee01ac78280291452295455a898c95df162455ac7910ebe2a9e08494aa94f31f3c239806b08ee265c99c8a7900512a06a128cc894fb33dc66c8acb021250946664a79809602c453bc36f07b927862d682790a4a11dc4f04a6f92ea1eb252dcc2d0f5a30424f3c12314b600a24f1cbe517da2f84311876d271d27860358ef683172f8c54c8be1284a062ca15439b80d6048c0148177a2ba29e201ec47304d201ac235816302ee00f43e987d106924d8455a8feb07361d7c79989e113c63b7c6fa8c7e93c711cc9b08ab500d63fac5ea8cf906ee0da462449e197aa33d41bb8369188d0e6e776846b04d238121a4c47700d60d246f4907286930d2413c817b007a1f443e9847700d611ac1cd8028939f160429e8537021214442cb8aee87371d7c1348a2f14360dce76f8a20869309e40bd803d0fa21f4c23b806b069237a4014434984f205ec23b826900d611ac01489e113ca279c4f187591dbd00f61a4803d106611ac134816326c22f5423989cf00d62ad47f5839b1d260dcc3d149918ebe33921b9c7470e820dcc4c883a7075e2a9a4c8c7610ebe264479b902d14ee29bc0848c8a94ef1d7c6fa8c9c93231d7c7fc899114de04246fa8c8894df37e46f587a71bf926463af8df5194100f61a4847308ee09a4035846b07321e8c3a087c9007a3a4c83987611bd226444198a6e807b1e8c13c817b069211cc23b806b09fe185401e8997814600a201ec76107321d7c134806b08d6299401e80470092012c0268de92b1a26444cb81091bf237ac6ed8de51bde36446f981bb05b213042ab80cd00a5) (q (ReplayFast.packedGroup 6 0x2fce3118405179718f48a6951495fb10145774697880a1a5a553c8e70a792a0e1bb8c4c9503575c24c820f00da0b1253ecbf317ea29e6369834894030ddc61d49f397920de4587418b8d0a062a4f3c37b1669279626384d30e55278e33f8be693bb14940bd85ac892b131c241418d92c2234424c806d058e083c8b3418b84d200f40bb846b03161f3c2478333031a322c247818d092a3c644ee8cf4910f221c44488e70f361cd429d49dd9e323bfa24ac48f031a2774671418d93c606345398be5270a248c4879519080a2f720c6c75d031a3c645f4433387961e043e4418d98423cf460f418b84d200f40bb846b031a1d7c53c818d04d200f40bb846b031629cc1d78ac7157e4e14491890f2bae0854542418b831614740c6875f04ea09a401e898502ee11ac1998f1913ca16042ba85772a161d343a095a7073e058c3d187d319ee1e3c4f384050f36258441b88d1092a27cc57e858915e927ce0849239031d279e68d85891a1d279678c8caf080a456c3af853d11ce25843c78cf68667062c28e818d04d200f44c2817708d60ccc2c085750e821e0c3d187d313ba35e42c48d6293bb1d7c79e8ce08f2f1e44816433399c61d7c3c8907912c21ce4473853902123fe20c5c18d0ebe09a401e817708d629e40c6875f04d200f40bb846b03161e5c53983af1aca2b1c5618abf0ee6188c9c28511124624c448783332bad062e0c6875f04d200f40bb846b03163c644ee89e51b122bf468d8d590f1e042420285111fd527962c089810fa6141430a49dd9e321d7c6668acb19ee1444084878f29551a5ea01853c83170634134803d02ee01ac23586970fa6062c4ee85810c32185407284c713ca29924eecce30f221d7c6648ac70a222a9a34bc69719c5260e6b385831aa11a5e3af82690f223fe40848cc929d233520c5c18b13050636235803d02ee09a44f18275130a01ac5f6818d0fa61e8c0c587450e82260c0bc946313ba29cc5ee8be517c210149c285110b0a1a5a4eec75d1dda27746108c1117ee41442888405295127763ae8f3720f224ac607872f13ab25442c2878c831b11ac01e817704d22fb44f1875d17ba2f945f18a9917d210149c285891e6e248c49388e311a214f40c68498931f0c8ca28498797ba2f945f08be9080a4e1428895a90d2d26161fb84cf0905260e2d68753073d062e134803d02ee11ac1d983990b5a50843a287a30fa6062c3af8a7914fa42545408c95158d26062c485851a923cdc6a3418b8fa609a41d989e317ca2fbc5f4818b1e3105de0ba85ad13ea14941fe827922d2120a01ec03d146205da0f2c06b09a60bc40f2497f94ea1f22417c82f038e072cac283a2905f0e741d0874d038a15fa1b9c773242905de342817683ff22dc014821d058105de01e89f502f211cc0358373106220bc0bb8f3f197e27fc3af806b116e0b04107897d197505de035803d08e627d40bc8373106205dc0ff48338032089c1624177906605da0ffc06b007a11cc4fa817906e620c4417817b02c611dc45b81e500520b0416181ff00da0e741e38ecf179630b24bec7910c4625e68b2863e906313fc3e987a30e8e1d041ce88310092012c0598a76906322dc0f282f10e5520be5ef806b007a11dc23989f506e62fa40bc817b105e37a45f788b700520b040ff839d07662f8c5f68589128e1b4c3418be6905f01ac01e847313ea0dcc5f48d691dda05e44178c1513ba188c45b894905822444107863e905f00f44fa817b08ee01ac4178019009245744f3482f807a01ac23989f502f605e41b98d69116e079416180a70246128424e8efb1cfa1a765f7907517d90dce239803d00d611ac5e787cf0d260f343d187570e821f1436481e51bd2286c50883498f22188ca9441e5916e512c05e403d807a01f4035847708e6079201ec03d069227545008f33131e017c02e93a7105e224c34e89f2869320c41a48372906309e401e805f00ba01ac23b837302f626144c382b109421934014958712fa260c4bf8979130204241d7819110621baa4c3ca8306e526161b9817b08ee09e401e826900d611ac0148985130e37a478c449b8936504a9cfc1430aed4e6e3bf8754a72b118cab55393a0e2541a9c7c2b10c994e0ea138602a56b045495a535d81720f72482c605120a1e3295ec06b0a7e15041f892bc94e729cc5f44de18a2e4d3a4f2cde10eb21d7c4f2534f8b3e467a97cc3a718f94b361bd8b46a5970ddc61e52a9884255aa947c76f188d49b628f8028a4a304ecb01523b83b602f2912c95112b2238448393b4a43f22dc3954ff59e663fd2900c7830ae947d612a865aa38b471432051d591ce244a8dbc77d0cf9430e8618beca3471484014518b8b2e15d28adc1091595453e3a787490ae944d63678946a2271cf429c50c786ee3122862c4030c99430e1d78acea15733342bb83770276311a816d079205a250a828c5810b0a15d4608503591c60cdc29c502d8e724eea7fcc75f1e6e2b1a7f9cf0517d13fbe31094be9fd7500c29d4f6792423d8649c870e9e7b189483c4f018ee21b3c3d44ef781ce0c3a777c3c906d93b7e67986cf19d538661d78acc9acb0ebc5684c9d85b2299a613c6cd0da6309a64ac75f1e6e0ebc8284c7f8a421d5263dd3410f9e316a611d3fb12a12a063af83af02123cdc5408ce897b31c842574bcf879e1a4a53ccf3f1c31) (ReplayFast.packedGroup 6 0x30065c08cba976b1d645bb8c0b18020ec41a486d30d06300a349c49314621a4c5da8aca97f710145fac78f22cd2ed601e849314621a4c54c8bb50cfe1e443ae846b151e0eb44a4892515a22bbc5644bb5807a124c5188693153211ac5188bb517871e441d68abf11a62b1a5daca31151d234e202875d12c2250c79b88d1121e126414d95d68d27124c01e88d30d2633dc3c78b9b13ea32bc0b1806f1e15221e3ae8217080a221c24c833b119e1cdc4a44ba587fa54d25c1c109075e1d745d28bbd178610143c7896106ee239c5c1853d0a7616042c2850f2a162ed2349c46b1dda2de41d886850d25234e34288d296ff2f1c5778bbe94ef25244928aee91a729dc249803d16fd20de08483af0932233446988e3106e14ec9d3850f175f058c2d64b758eba2dd25bfcb7f175d2fce2c285891a8d2f3e3ae8b81842e25f25bfc75d0f220ebc4a4892508d627d40b18f0b00de32d4577868319592dd65c08b7516fd2ebe1d7875d171e2e5c5bac40515a529de3428a7683cb009c0f24ae1817602a45704aef8c4a1b4c3474ad38c461e44a5f4a7d880a18f253bc03d143529963ae8b7517f60ec43418a7c94372f945ee8831130f0ec45b94831880a188c3c8875d297d1e5e487863c892700f423582690d0a1e5c4c38a1b14ca08242498ae6841320c415a917b00d60822249c79915222b4c5718217270a248c494890f10e651bc24982a6943705fc2df8a1b17462fc46808623270a085c8354987807a1e5c15a883122f601ac4e78209943a05d40d080bb017211f48b485ad03464604104874b028629da3cbc03d0d0a1e5c4c38a65197e09a42358cbb1e322a9e1d68b9094cb00f434282b5130a2a7450e8175034211f426381a3084e053c0a88468930f1e5c01e868504d2261c3af83af14ca1d7c134846b154d261e235803d04d21a143cb898694cb2ebc6a18d0514ca34d2553c3af1e323cf43418d32930f2ddc1d88f1a93032de41d886928f2f1d7401e8685056a45ec134898508d61e5c4c08cf515de2fb24c0c797007a1d7434282b522f609a44c2846b130e2f3c5cd8cf7195e2b2c67183ad0f1e05d40d1840512c226040838aa6979f1d74577caef075a2e3c5cb8bcf151d2bbe79b90791de22b1c30f86250d9205d45778ce0930f2a640ba94710342078c4c34bcf880a4e140ba81a3124616b408388e30a1e14ea577c67d0e9616b23cbc03d0d0a09a42358797196633d45f68ce7173e188c2029385042e502c3204ae1861227924cbc83703251e5e01e868504d211ac3ae8997075e1e5c5cd8cf7195e338c532c2170f1e01bc4ddd149054d1e5e08483af0eba11ac3c88f37172e32ac037879715de26024cbcb7317d22f941d88f36930316043ae846b0b5a50841fe898109061f4c41946938eba1a4a418c023004a26ea349cb7918422fdc202839b80de2584468849883cb0ffc1f881778446193201ec03d02ee0e6c3e78693179e1e8c3a287410b5a1f141cc817503ca27fc2de898c873705dc239803d00d60e6c4fa817902ea20c44cb8a41948232e24cbc5b50b7a01ac4188ac4873705dc2398477007a01ac1cd8ae1132e29062dc8ac0932f2b840bb806b13ba11dc13c899708e629043e991470b5a27fc5324a4184f211dc4ee806b148200a2570c03d0b7a16d40bb806b13ba11dc13c899708e60e6c56287d3228e16b44c68a6495ab2b545f98ad30b6e2b825f9c5b90b7e33fa56ac5bb0b6a16f456a417782ee00f45e5c9cf15012bf657585bf1a112a0665285bf1581286e68285bf15cd273e2dd85bd157d063661683dc807b063401e87cf0666062e66192cb17bd00f60c68cbf007a05dc0c6818b1e7e2f7c661875f02ee30b460a898508d633144e793df0ec232ec1a486d30d0632f24e7ccc50ebe41d42c095a9105e32da4bfc21516891a5e10a8b46831b06343e783331fe600f40c58177185a06343e7897f079e273c1998697159e2ad454c49cf80d631ec241801b017a22dc28582c326fa277a34bc18d03161f3c199848f007a26142358c190d2e2fd43c8875d075e258447381091502303c57e8a008d2f2fb45f18be517ba2f9c2c484051846547a0c6cc8b0d2e00f40bb818b14e61d74035846b17d233dc50d8caf19b21e3c3e993df13ea1d840bc8ce3080a25840c688e7116e273c419c4c70c291a5e645803d02ee062c60a89850d2e2b445678abf158a4f7c3a08761158e188c2028bcb0b0216142ba8ac2905f542c41746978f2200f40bb818b0eba30b460a898500d61a5c3e993df13ea1d1c3b0816302f20e741ee8bf302120ebc4194bf397da2fcc2c085851a93542c5f04a7586f62cea419c79b1e1620dc036818f058620cc0e8861b098e22da417c82f0aea0f7453a4c959d9e2fa2645c5f30d2d30b60538305183f02041614c158ea616a41d146978d0a1a5a608c6d317cd1a5e0c5803d02ee11ac34b8cd9158a2a063c8875d17c633545408ca895df058c7854697807a05dc34b8cf514e62b2c3ae8be919c633dc65781090f1e10144b088e715dd1a5e0c5803d02ee11ac34b8acf17eb1e443ae8ce719662fb4540c405075e25844a488d112222a0234bc03d02ee16245fa85890eba2fcc08483af20ea1a5a607c5890f221d744b08c9311ce14e4375850f27da332234bc7910eba32d434b8ce897e72fbc5f28bf317b92fd65638ad1157e))) (q (ReplayFast.packedGroup 6 0x125c35e86bb055e025435f846b10620ebc4438c97179e32aa443c333152120c62de87910d7a1aec60083b117ca234c5ee4497807a1af44c286bb0d7e11ac2498831092e2bfc57c8aa1152a2b6410b83ad0b762fea24bc6bd0d761afc24b48378b7a20da24bc5bd0eba125c4938109075e260410b88871a3a1e3c5c1c949128624444418a6586761cec31f4887875e04242de8886930316f45c18bc0924f16f47768980892f16f43ae8d171af630845de806f0f1e04241d78f0b129225840b188cf106a239ca1084970326353c26e81d10dd6277c6b14831807a1aec35f86bd092633fc49385bb14ca20c42358bc299ff249c5328831007a1afc35e8493055e025464bc06f021216ec1d687910eba2774235894912c23c2c43788cf106a058c24b81930b5a27d40d480d107fa09a48bd84831e7a0a941538123096255347574927807a1afc35e8493124e1af455f492794ca20c401e86bd0d76249c6554c318a221f82493c2170b7a0eb43ae897c906300f435f86bd092620c401e86bf151d20c64938c3114ca0ebc4184c31807a1afc35e8b8e924f00f435f86bb172d0a8620285bb1246249c48788d12bae0a8424c4a6598621e4401e86bf0d7a124c2358c9714ca16ec54c83b111a5299635e86bb0d7e11ac54d85bd14c9325e35d8be499170f24a2c4c31807a300635f8b7294df170c3d44493841228c21ecc5bb11a500f634283d91802124c53786c9007a11ac65d8cbf18622e4262dc179079e16b43a587c89863188c10b868f2816533a600cbdf09271a142494a91973e27361bb8b7c8a5b16d4557449387b21f3c608803d09262b2c53786c90f9e3044199846b15321e443ae848f158e188c3478923121e2a3c5648aa9075a085c3bc8315069251bc296893089270f64249803d139a11ac5488bad8f9e0ccc7824a9194de1b243e78333075e16f43ae8349192d29be3e78c5b0f8927365f487cf091e27343c889870b7a1d745f68be317ce162449589512a3d0f66249803d07b22eb45378c19158129be5d683d9092600f453784ff0fa61854608858115da2a445738a9d15c6085ca67891112ae54545754a6f88d60f645d68cbf158205d4a388a310b5a09a43a98cbb1972331465b9385073e24941d98a6e975b1a141ec8493007a30043e984ff0c2a16046628bdf172232ec10b8cbf299e24444ab9515198529e65d58a791759300601e83d918620ebc60085b9197130065c88cbf0ebe3002618cbdf07b31a141ec4c1d8b86485260cc47302ea28c42d6874f0ea645c41cf864d05d2128414481a116f20064a8b4a498f0a0dba494c75d29d230fa349c51d2a1516a62d4875487b31a4c249803d07b224a427f87d30c2a30446738a99151e0eb410b8acb0fa613fc2358623299e242c48a891f10e61a3c364872b05ea0aa40368a4893c31d74a54492987b21a4c01e8cf519ce1d742358acf146209a466e8b9f17da16d41d68f3687b31a4c01e89e107b224a43e98c11159524a6565817528e216b43a98b9b19ee333460c8cd887b327843498493007a0f6427f87d30c2a30442c08ac7151e085ca67891112ae545456843d993c21a4c2498473007a11ac60e8c3102ea51c451885ad04d2143c3a99385073e248c17488e3051200645bc95170342067c036810712521e641d683d90a7124a69c2892910e63c642da960d172930c660e8c3118f70eb45474c318eba2a3c10b897d184b16d45624c239222533a60ecac702ea51c42d6875319d22e5c66a8cc918330e7c1d685b50b860ecc4b549e18d26124c239806b183213fc3e989df153227843a387a2983311ac54c8be3146216241348e9893c305d451881dd073e274c4f04c1182ea38125bcc07903c20682349c493007a1a4c5bc8cf519c604241d785bd183230444e6c4ff139930465cd82170eba33dc66c878f0b12304260cc75d0fa633645cd8cf70b12085c3c78c119286220c471911306752dfe3c3813b0af12de601e84930d262de45bf4bb589fe186a5bfc46b19ce1e441d7875d0b7a25244928b810d062dfa5bcc46b007a124c34983af0b7a1d745bc8349179e2e84369868317312de601e84930d261a761bd8b3c8d272fa4776869317ca16f43ae846b0d3a527c5bc83488d3b16f44c3875d08d60d244a189530d062ed42c085890d3a2fde27f8614976b547c5f34b798d062dd661886d318512a063c1843f0ae9273e6088bee919b45ecb07469d983a1b4c60b46938b7a1d743e9898717da2f8c2c4869c892700f424987cf15c21a4c46687cf066630f41ba8b36919b00f424987cf15c22f7c349c03d0926233434989cf159623345638a8f157e0eb4418c5bb1061273e54c88cd946231ec50e4693892600f434988cd139d190624c950f0c81273e08483af0b7a11ac6578b9b19c6221e0378886906f10140378836919b00f424986930f9e0ccc46689ce94372444a8c49cf875e16f46738831196523361d785bd06ee2dd45e78c928d27123c23586930f2f16f45fb8b7918423094202806f0c4212643cb88cc8d2716f450d44938d26124c4e78a3115012b860f28ae10905273e51889ce8d27124c518869315821a4c65f8693007a11ac3c88bb50cfe33145bb875f075e25244928aef19792dde3c88b77180635a41d88a76976b1a4c01e846b176a30243af83af18022ec25dacbb5182b2e44607c759075e) (q (ReplayFast.packedGroup 6 0x6444c289fb0b02161c85549fb88d600f40c685172c2a16b40b1849714e61d7c0c889fb07e2021c24180a9098e3bec5658caf173601bc2cf8f1d1e4617f477441919ae2343c57a8bb90f1e064257fc3ad17312bee1d68b9495c30eb454b48cd919a0e7255ac3ad173d2a0e3c28a778c661d5250dc0d90fc9248e3a7874b1245278e1d1839f05d20a224e7c0bb26b9268e8a6878c9247091433e48d18eb248c20ffc751073906462df88d0831b00f428b85ad2c2a06340c881ff14362fb456786bb0ec61e8c3e7867f0ebe11ac1d789a319dd07fe0c88bed007a145c2d6847308ee06440c689dd00d6248c51481fe9247248c23586bb2c2a249c3af867f0ec633bcacc89a38f2229dc67e49238a2e58542d6847308ee1aec4ee876300d6248c9ef81ff141a16e44d149238a2e10942a286bb2c2a248c443c88719b9064601e81911bc200f428b85ad2c2a273a0ffc6bb02f241cc0ff4191807a37840c849b786f626b2491c4ff13be478c2574191831a064401e96150a2e16b400d8ac51532261435d876308d61e8c33f87cf15922b444db85c315861644a858ab4832300f428b89dd0b5a1d640c686bb02c61e442358923075e278c57087cf12c2252c33f8835123e167ca00810703222a0c5778cad00de2e62541ccb500de2e824f1c3af0eb21aec28b879112c220d42cf853f28020fc40838483032245a4036821d04f20b12491c03d0a2e58542d6801b130a1d640c686bb0ec611ac4e98be3124626043d187cf17de19fc5f389b715f2170c1d98be10b2215d43a6839d04f24af2491c6bb0f221d8c235894b123e1e8c3e78bef15de278a0c6c03d0a2e16b4b0a8923031a4d3c50dc01b1061063601e8517269e00f4b0a8923159e00f428b8a830c4606344918bed08d632cc5cf806f042e286c3204a8399ce248e01e85172c2a248c9a78a8295231e0c3aa4a838a2e16b44e7c01b0d2d248e01e8517269e00f4b0a818d139e249c3ac85170f22248c4a1890f158e2a3c10b946f1437167c9df4923831a273c235803d0f22145c2d681632c2a249c49187591286243c2cf853f08065462491c75919562e5c468c96100de20d44688922939f273c01e96151531273e0c6803d2c2a145c2d6934f13021d640b1879108d6258441a88d117ba273c5b9401b9436120c013801b0b3a4af250dc7d3098e167430a49cf80de248e24c81910806041c2a248878b722b3a0c6c18d092f378401e418f86460f1c1ce418d8d7e00f43b187a30f9e4f7c28b89dd2c2a1e4423589230ebe06344188cfd19ce2b3c1d789430692220c48786d312fe33bca37818f0806312c2a28315092d20c64188add0b6e2bda418c5bf0b72344a0c7c3230a2e1d8c3c2898f0eaa120c3199168831b248c01e87630d7e4f7cb0a818f0d2e00f4b0a8c930a2e16b40bc8ab508d61afc3b187a30f9e2a0c3af8985075e0d2478c86c90da609a4616818d073a1d343a883291062221a0c7c7630d7e4f7cb0a818f0d2f1a5c654898d8b7e2b1234bc5b70b722afa0c7c46b2c2a1afc3b187a30f9e1a5c191875f27be277428b806b139e063c50690b906921b4c57d8cd6831f58544ee86bf08d61d8c3d187cf130a1a5c191851700d6063c4c68a9114362bec5644a918b02161ca858ac2831f58544ee89cf06461d7c28b85ad02c61e4423583af12c23c6441a8269073a0ecc4b590750b0217eca008107031d273e191875f0ec6145c3c8806b08d6284456383af1296247c5778afb19c11a5e3af8cb51aca2b4467485bf0d2e25f2491cbed007a58543b186bf27be1e8c3e78bef130a145c2d6817908d62bfc4e98be517c62f243118923139e30b40c6839d0e9a1d4419488310d922a442e18be10b264af24e7c9d304f2167c95e49238c461da45f389cf15de2be41a789231236196a57fc323007a1d8c35f93df0f461f3c5f7898513ba145c035846b13a62f8c57f8a1b15f62f9a57fc5810b0e352257dc785131e56f43aa41e58d76079257cc6d315de46eca3f480990120a22550d1752a292a4634791bb2add29e619183a4943741c457749b795de46ec2474995a9ca244a4c3c217042a2c0a4c0c9871531249e1d78c7a910f0ddc6224837875a085c8b34831849219f2404c62d19351e5e20289e0892f041c19d4493a59a33f2247c6d30ee21ea21ecc40527f50cce1d68b8086631014150ca1b11ca14da04ac33122a100f601e879f0d7e1aec35e809505420ccc469848f07b2202454e448f932a30121eccbdf198632942df8c148543025465f803d0d7e1af4249809515820f6415083af0ebe00f404a86bb1a72123c10b84970d7a3292247c6bf17610f661508095007a0ebc3af86bd0d761afc1ec848f042e329424bc5bf12f9123e35f86bb0d7a0ebc3af846b17662e8c2df868314f10f666808bab0b7e303a150c03d0d7e1af4249809508d6301454e8c0b17e216fc3418b76812b00f435e86bb0d7e1e7c2358497091e0ccc469809505422b2c77f8d1b1af220dc5e042a18f2e2a8204ac03d0d7e1af424b88d3012a0a8441883ad0d7a1aec235888715f60f6456e4887875a1af42358887157e0f663c883d891a728c450e84d3136d221e3cf83330d76324a418c6bf173e1e7c19986bf13990a8635e86bb0d7e11ac5b9879117ca2f742dd88d305422a649c2826914610abe1349384812b16f40bf803d0f3e) (ReplayFast.packedGroup 6 0x45ec1d991710eb62de40c683c91ac611cc9b285b1057617048b084d52376248c3698b751aaa0eb41b9418d9a3a05d44dc927b175a16bc608818d0fa90c5628f863115210a7618a8177053a40b45f28377119a310a18ac29d02ee339a14ece0506290a663ad82991256252c4be8939123e1c44149934e85330a7449c890d1242533c14c934e979b0b2ca464315a1560c5466e8b9519b2331c9df8be2862b4f049da90ab02ea29c42c485b50eb62f349478b9317362df43b685110f22188c18a957f0f194a3e2da875b042e0eb4add8333251d2f360ba8a710eb62fa45e68be10f22188c288878d066225445ee894506264f129dad3c10b6a42ac3ad8cd119ea2e7c5f695a90a221e4431183ad13c2250c20293b51966312c19193c4a78342ac9e053c582ea478c68e917107460e7c4f1917b079e082c5bc8d62a783330c65b8bdf172232fc9dfd5a90eda085c8a6c78d229a533a9d2c90d11c2533c9d28538a7771f3c98f53b7a57a16c249bd4e7126d2bee57d8be2a76b0c543bd8930a75750a48c353a78d9a1ea4907d20f299d2ddea158b77284946ee9a791bb0f5d4e9608393a3841e0d0a9aec4e128b541ae107833e853b188c3888295053a41ac9a74bfb97f62fba441c21711054d3e3118690922b0eb45cb42a7842e0a9c48a94cea59b050c2bd52cba91e278a104c175041216ba6bdc175277a16c473e8d7a983b34ec6908773183924564398914a57b11dc670527b82ea34744dc81db175a16bc25181a09a2305d468852398c4a1de436592318466196a8ffc41f138d478e2f584730b5d46062f6843b0aed13b6276927aa2eb14ec8ea9518a2cb05d4a63515d99762f7c5c8875b0665456e1fd8442a2271d6c4be5101a3aa190a863d40726ea06820bbc177215705d418e8d10a12b147c8aa50799816180a839c77d0f8d41c617c8b36a0a3147c9cd502d863a508a7fcc6cd1e170be43884eff8a1e2a42778c51f0ea93bb62358403094d34468b8916a9817241c4a04bb38a722ddca7549b98746505c1cf486b8b763442303c6cf0e210ca621084a682ef0ca45f6832902ee05d453889f2856b16dc2da8bf082ef26e468b817502ee1a14194886b0b8235a415a81d117661e645f78be917ba2fac270860718292ece7768bb30b6a1624a7542b59cfa0684a898065014e02a48c0932b056a4b425d9ceed17e230146058c070b6e3c2a4dcc32917c524a649589710f510ca63af8d1702ee1a140ba8929156a26e419495df198616d467c8cf5196633443c884e10b0624ac481817528b6180c0e885c1034227d415a85ae865305dc68b868510d6170466185b5139a24ac4b88cfd19ea33e436687af07660ca2500c3dd230127363c787911b1126e64948cdc92ef1344241492982ea05dc68b89772bbe308453889b9259627342c485b50ebe431c50084e106ee3bfc3c8945b03a2067c0838928937325dc0ba8ef092ef1d7c0bb8d1710d617043428bb306520ecc7fc85b50b1225dc5fd8cf7196a33ec3c894ec92ef25ac8cb83ad12ee2e3c5ce890713713fe65538ff312d63312194c1750d0a39f41d0839f00d21d4c194832b230216c405980a701762614a81850d2a2617c42cc8ecf1fd7053c2344bb39fd632a42dd8cdf15f605d44b583b3073e0c8c5d9486b82ea21ac2d74ff38b6e32927f5cd1719713cf65de94672a3d3cce4ab891d0cb53c8e26e8f1b8b82180a785c6cd1296352cab74f0583fa31ea4e6c3ad13993bc65388bb29d9f067c0d180d701053a6639889e0954b1d84313944e82ef2a940bb8e058bce51c260cc41b0c992f6655a8bec97570be4151417797561f54210817690130794390cc4b06ea2d120f2c37b06ee2c7a0bbc6c10ec205d45ec872100ca129c0f2880907461d441948176954b2eac0ba8c191c0a1eec1cf83a10ea60cac0348aa50b6138160ba8c191cfa1b042f884211c0939f60558bac9c0b132c23984a698331b0460c82ba9bd30dec59b4d7b89a217c26bccce10739358e00c820d04fe02f268ec067003e278a404c809016609fc68e4d518c4a1b2c3484bcd8ede1db45e64d4f82420d026a4c0d90619351e1cf83a100d2338269ac06700d20e82699c51527353476670802902e2278a68bc423138d340668091010c024122680c5fb0bf2411267fd04721fe17f48814ce186520cac0144caf80ce01940d14cab83c2069406a8158993718b41064c978ede1db461f4c7b85be0a22552c175175611dc3d987bb29222a948c04c2d8f3e1f1a610c7610d7656620bbc6bb02ed3056366956e981f1d84194862d0ea9300628a960697f70eb45d04bcf808247fa5e1c6250da650fca3f4bbd8d9e1c3a5dcccdd17670ddc6204bad816e073c8c04bab8ec21b043d14ba38b86161c89f4b818346067c15a847326f9220e3af89431292220c437833b054e01b4a6c4b77820e07440cf4a7186460f2c1cf4a3186460f2c1ce48cd86460f2c3c088cc90d728c410486c1183120be3109431121624446a5891712ae3c04538854d2a3d125e435895083230eb45cd401b807a1d8c0c887d30a2e16b498f801a832306345f4818d175a063401e961514e6125c0c88cf5130a145c4ee961519b22ddc2c085870a7e0fc424180bb22d209e44178ccc96ef2b2c66c875f0b7227ee83a8cf68323063467a846b007a063428b96150b5a058c24b8a730ebe))))) (q (q (q (ReplayFast.packedGroup 6 0x9fa1d0c6290d7209f4355817513ea0e8417887c3039e4caa13fc72117d907960f289f283bb148c241416d82da1604469832302ee05d40ee917f0746278c1cf84ef0032322a0eec1750746278c0ee827f1229234e0b6817711a6160427c8a0091a705dc3e888d2940305d40ee89b90ea606340358a01016634ea0eec1771cfa077430b4b9d84d22e720c6c1750b6105b65d98323031a05b40bb851702ea278c0138bf882db06345d9832302ee05d4b0a839f13c60e8c8bf816d0baa0064a2c4bb3831a2ecc8c48c1119c6511408e815a99c704740cf4c1183c605da0c8c19117d12fee3b88d5497f35854a0a85b0976706342cd8176973b11ac34a4b0d814e02941ee4a1d842e085458649fb83c61872153c4f70a1651b2104c6230d1d06360c68ce31a420636153818d02ee1f4c0ba8bb304120e8c50e89b8892f0f2c8d042a79a222fe40ba818d073e0e8c60883b304d201b46b189fb0b760a9c0ba83a313c609fc1cf8beb196224541bb83c918910a9e5fc8d1102ea06341cf83b3074609a4608806d13f61e641538be919ee2e6cb0684972a2927ee4fd875b17d633ec5ce83ad2c1a1e3c8a449fb8eb60a9c5f4819113f50a9e5298bfb17de0a9c5d04d639ac61e645ef8cbf054e2e426a1c78f0f22350a6b1d15d197d353e36694692a292fe65fc8ce31a9d34762d0929a99c705dc3a387d3263e1d4c68e8ce29a9f2fe4690c7471a421b1c3d181770fa20c8c3a98175277a16c42ec861300d6068450080a7010534ee3a98175276d34863a98d1d06461d4c0bb8175277a16c42ec806b140202cc95e4d1d992605da671c3230ea605dc0ba93bd0b6217640358a01014e078ca894c938bae4ef262dc5d328e130c61099166983b24347b04c11a96605da5fcc18d17f205dc0ba83a3143a26e460887d3041305dc0ba89e31d9e0e7c1d182e922f6009c00c8d1d0412078c2ea90c70c3a120c0a385b10e960dba608ccf502ea0e8c13489e3004e0e7c1d98cc302ee08242e085d5090616c42878cfd23761b3468f83318b760cc250ec1770172176450e82ba82db05b473e4c058ee62ddc3d44bb38d7a05dc3e98175176600644f14bf982ee05d41cf83a305d224542ec81dd0576068424e935a97e71dcc3ba8c62976705d4608839f074645fc2ea85d928b12e064b887aa922b34740bb817513c645fc00c80bd08e6175415d48ef879a1bbc3e348d383c6179627c92a48a031dec95042998d960a6214ec50109de02f20c6c1770fa234740ba85d7073e278c62d82bb18220f3400c88d322fe478c05e4177831a05dc66a829d031a05dc671429d97f206340bb8c3111de0a742f248ef853a2fe46028915176616d40c6817717e634ec69081751af61da42e1839f0746143c3a583b322f6461c4b988ef0ab604941b74915976605d44f18019180a0e7c1e483c707660a746bd850f074605dc0c68bf917e61d643c88d1117ca24544b08c1d11ce14e4083819f170207446b182ba980b05dc0c68bf91a2230125f9cbf30b0e348214ec29d02ee06345fc8c3186460c74602cc9317c90a76466829d17f205dc0c68c92853b06340bb8be51a9e0a725fcc177031a339a1b9c11d29b906360c68bf923120dca5fcc18d0ea605d41b98d7b277a16c42f5811d0a8a068c25089c4831b2ecc0c64b798f061d54251c6312b790ad635e841f258d063615a8cd9053a06345bc82b502ea17941cf83a3076609a4251837b16a216145ab44a399be128ca8a4bad950600a25d4c175073d2de615a942317c517962f28bac883310642a24b77a36a156a5bac10718612a4646e88429107084c8a644a392a2253c4908d4b270a465c23585c10b5d0ad615a84a30bcb05d428e9471073e278c2d885e90bca0f1c00c802709062de4a3642b596ea3cdc15a8bf90f4a05d46bd839f0746143c1d9826911062ddc5c885b515212dde2c3858917512a465c88b930b861eb44b5903512e5220e3b48217110616d45488587196d2a468a68cbe91070eb410b81750f1e1d6c44189430e76582215acb750569296ea7b894e856b3cdc25187a517f234440ba8d7b073e1d2c3a783c7079205d41d1917b04d2278c00c839f07662a4452d85b5056a30145fe8b790b8651b48dd84730d921b4c2d792ab1805296e3d2878f0eb624ac4a4896b12e224942e08a5b2a5a4e12548cbe116ee2f7a251ca910f4a2eb45ba84a2975b05d45d6947089472a443d28d1102ea35ec1cf83a313721d1473e81c10b5e08240d0803d09464b5a548ca911e6e58540ba8e0517593cde5ba8a909ac71704a754c318806151a5fcc18d176746245bac17516e92eb62f489b896eb0e7c3b185172c2a35ec3e092ca956b100c4e34a91853a33dc0c6829d198a16242da8175074609a43ac87911a222fec4a18f3711c611ac2d882bb0a1e17045d9418d82ee0634673497d9862242a0c6ccdd053a330c2da90ab0eb627340ba8373073e0e8c0c683b304d22f1c5bd8bc1156a3cdc495846b12e216c43d6851d176d0dce0ba829d0ea61d341918d7b277a16c492085e9140202cc05392bd130a3b3c04181a102a24b320c6c18d19e90cce3c3919a831b05d41d1839f07661d6c14e89cd198616d48558bd91286238c67e818d04123b3c2e081070666101490a87310a750cce3ad833317f1063614e90ab1a3a05d41cf83a304d2278c00c8cfd0416) (q (ReplayFast.packedGroup 6 0xbaca3e55a988ee1002671c74b19c533c66788c77076a3112ad2c1fb06c20bb4124439389860e4aad1c1ad01a22032accc6ff0e0613643e4559185d60a3aac6c75d0b7a24aa79acebf1e5e060c79a55899d6e3abc75c84c303da0f8c5365587817a007c124554d805e5532ac2c02f24b555fe178870485031bd414086aaaafb524c143556f838e0e649a255578cce092aaaad25f05f9473e16791ce9edb06b47b6554d84c20142aa3c3e7097610b2a9cc319072154d60e4817c9da3018402f8ed0aa5b12e42618f1487eb3acc75683f51d6154ae0d59291025146ce03082cb052646ca849c353212534061ba8be28e4b03443924cff9a0233faa94c20305ce0922a8ec4cf07ee110aa8dd381085a545e00680132371539e2fb94990c9952be26284b90c05529635a94e6a4af1314370522188f616c2852c5d70b5941de177824e9067175441985aa9e6730ec1bb8bdc9aff1e0c21f867c9a9f04ec0af4c1d823e0d125dec4b309d127968dd802902260d0247ec5111afd23e618d90a5278d23de3ad94a50e5e1cb44bc47e7823e15121ffc74f0b5a16c41ff89768dcf52bc8c346918eca41da2fac6cd183a533a2a5c9e50dce1aa2244c50324410fb648e8974870b12042d542f78b42322a117c3ab125507de31286cd0ed21e443ac83790fce353ca0e8c15037607dc38889391276248448d95070d22196432d82d50a9a08bc1c2826b077a0bdc450438585aa06ec1f6892b070a3cca1f6c54d097a17d42e588f905ef4824a7441f78ed21b3431287e7283a30540dd8d4f06f21e443ac82f905ee096432d89191236248449d95070d222ef425e85f903ee40442a583ed0b9623dc47e88a511820ef42368385091224aa0fbc38903ee3cce92b923e9a9f189436687691a9e1e3412c8f329ecf3d9c347540f893a503a9b1c5e726c5544e16695f685070a0c13a8176a3ef06f403380e523ed4a5e0699296aa2300fc8ef49a780d2019415f89a6aa1f088c9fa917ca87f07ec1244181805a03bc0c080c902ce50fc92d534386a64d0aa86c4c1262153de25a94f58aa24c4294ec0e1008e073c94e54ed80d20b9c05e54e989760f9c215420b85160a1c10586a8a5e706e49794e938d4a3a4aa73c6290d55539637286aa936f274c4db8a28a9bb032c02854d98fea496aa6ac62f27414ef645c8669025529562c093ad14a94e263a6874b02ea4e249de54d3898607b453654c78b3e50022acc5110ab1424e1a89092a64b032499254c18b3e5242a5fc04b00921d443a4836ea9770c4c3f054b1a9621e32a59c55712bd52a63e7953ea94725444709562a92b1e14aac53a18d724e82a48c423282550b633c915c9acb464c1134bef9aca2fba9afc7712859292e1688a4a878b06cc1e24a3b86a628ea477c7cf11dd260603e935e924f249c4c053cf8d824f3a9b6c6b72a2132863c78ca0a4870b74921460d838218328f5c04123d5486e0d6936ca40f032490d504b808255f2536c655240e55224afca6d0cd2257c00880032095523e3019427230d52363ad94a2a8d31f44a3454898efa1bf43e354858b2e26f2a3ec0e5245151c62ce8540a763141439546ed8dda4ec2a37c2e528f151a62eb861a92db25b4a8a54678d560c4433e546580ca01ac256545f80ce01ac2d8545ba2fe31faa27c13306dd512e09d8b7f0ea64f9a06ac74b0e9a0412041c0d501052ee65dc8be2a88f1d443a4836ca87f20943f84bfb8ed22feaa17c6770ea950ae0e783daa85300a40b88d46a833147c2004ef18f0e3bc2277d5d509dd279e4f38bdca7bb088c852c1fb066541de18d94509e1b09ac1514f038ba6508273ec11d2a0132863c98791194134c620e85190a8934266988d2f0b6e3422698c5b50b76344a531ca632149345673e8d310b763452779c06b27b90a7e0e7839e85370a7c8578f0d0536420214fcef305260a7c7814ef39de60a5c83b5417972216d45ca5415899617c27f9c5b51fe5502e08b817303451c860b98720a8071474a8d53efa5a216ba9f0c0bb27c14fb616f82e50d554f860548308938700d44e153dd87e200a297dc3a725f54f6e345826ea7ab1d4c1a050958ec24efc3b08c7f212935a63af8d6897f757545fd53c782760ccc9f393c585da092a9e0c2f10e11492e077816524960f129dfc31b2a354ede23b84a6a76b12042ff532b8a4a05cc99589770b614cae2d585ad090605cc8b4531f82de16b28f1d1552376478a96bc78522fe1d52966c91f0d214b2e1f791baa58f45ec58f52bd9cda055a955cbe125430dec59c528f9bd22f7a93dd0d521060a4c858523ba2fe0daa8f1c117068131fe3c38c7ea39b045c01451bb863e0c8401450ab883a42aa8dac1cf239945fe192917e91a7012c05988d2a34304cc0ac5197814e02a4384517f864e00a28bdc3b516494576177824aa18f065c0cc8160a157048479b503598fa0ed46254f618b8216aa79bd50906860c7c01449f393e62f8a73ec5b50b6e342a702c13306d135ee0b781db033d124e2498bee9ac71e1c29083270ea934ee03e84aa9a4304ec1b44d1182360d12671c75306d5322e0f1861680a701140294c1198de0ed461e4bf9911625ca5f9c0f701f21d525d9c76917e529d60f0923a94030de44f549f586f62d0a4f9ca7519b924560fa8dd091a7012405883db06d11c8629285ac89df1dac6ab427f83ca) (ReplayFast.packedGroup 6 0x48de3b287a7092538b615b8e1385ea58ea411c2b705ea0334b1d4181860a060406480c11c2248dc6dd418190461ca43b08763060a0a440c08e2d1c9e48dc1558dd30f4229feab389548303208cb1c87630eca0a4453f93230302384c6e5896502fe06240918dec83030aac3d087610ec60a442138485030225546dd41818ec21d9411381fb00321d8c15587a1084e1214b1c82910e1659fc09189551b6600b492d87f911ba13a4b3b809b030236e2b3fc7610ec61e842138485052205fc0d089651b7e59dc46c87f3266d59de38589a109d2375c25881c92ce94c8e3b187651c2236f44b2817f0312048c6f14a7f90461d843b182b71c4a29fc250c3f1094129fe41182b71c4a3844b1c87630eca1d143858e2914fe496c0168de3024606642d84a7f89661fe446e8a7f08ba38ba411c729060a0a443858031264659dc15b8e2d24b61fcc3fc88d910462ef47144823856e38b4b1c870b11ba26844118e30acfb1c6c35548238b4e382c0d487630eca496c0c087ef0fea378c411883f024605fc39281671c5e03c40a38e02acef0a441828729264600c4b1c87630eca1c2cb3b8dd324b61fe446e89a11bae2ef46e785a71b7206840d481812cf7048c6d94bbd890e2ef2b3cc7431bb21aac25c897709d2121c6e75677ac720a4401887630eca496c4b287f102fe06243fe812300ea37ca991c0311c22385491b8dbb00ea4c8c3ff52b78ec21d8c95b56758ec21d9418386bf116e4564032964b058959c633487f500ad59ae099815ca4d70334275926b24b558e63b28023060a1a0c12596712cc558be3b187652c7258bc2c18587181158beb1c87652cd658bab1cc7612c7258bc2c28d67042a2d7ab1cc7610ec6160c2c39638acc71d043a387652cc5398eb398e6313e559ce3b28e5f185627cab38c13304fd59be4e0836cacdb0db413f566b8b0a306ab34d49d29320b123d0c0270f41599e1a3827eaccb0534b31c36f04fd59860bc95ecacbf201c8258011085559760ef8616acb7077c30c56598b6a16e45445657a7de02f2b2ac10102f9594e5878987167959462de85bf1a05593e0f18d1cac9b0484657535d823632ba52cc5b726b927de3c9879113ed291652285850b122962522ca3f0b0e2912304c4e10c11519628885850a713cd636094649db73b6c79a5465884a51929f1c59b27c5200603280691001592e00f822690bb0194034885ca7df02bc055806b00ce4fbaaa2c2d523d50d263ad8348a59b01ac034954490d33c3413592cd10d1530e032806929854c5e98b86acac931b042109464a63701a4033931aa9bf01a403383cb14f13a3e05780ad00d601a4a6f4e839d061a2c74756478306075ab22d20908594ff6034806727f9563e212958f279d590e3c885bf125529de3be8a76ac83009429195358b6254d42d549a39346546257bc2ad05c60e8c0e380bc95d72bac2da8af695c716e42da8ae29af3590413c8d78ac8300a40bd8d46ac6b11cc2ea85aa865709f4195817b074558b6034806b260958a613e8a372c4f0b1406c8080ac4b587c8b5546da93a17dc35552a1876216e449551918b0e58d252ed1910eca2f8452e81071c8b1d9413f813b1c89463e20295189c8b16640ad4a5da32229744c9876517c21664722918f161d464608387651a4a09fc09d85992321497e2ca85d30c29466e92f8a4aa3231d043a29190a31f1d043a282651b5205248c74b7f880a2c4252eca5d16fe34969508cd096ff1d945f04a5d81c6041c2cc8a558e821d943a3827f2336012c9e6946d14b9264e08385812c6a58944c98a5514bb2974b13876504fe07a409d80dd02b929763a087470eca1d1465781e104fe04ec9e6919b16fe15ec17684d52c512956b128a3d8eca3494b1689f2932758942c08745147a264c52a8a5cac7f10ec2bd563d81da04b2b1dce2d0e52387a11dc1ed04ae08eab12d6252c6958e669c821516a958de3b2827eac6b160408381610b02041c3b2815b2c6a349409d827e9a4b1d8c3b28b4f1a4a0dec5fe56358a661194b1b85810f3a18743b29634ac6f1184709563588c2393cb19c60113e558c63008e2cac5f1d843b187651a4e2d4410a8bfea8c71e74a3180bc9cc716046158e150bf6180473144a18942109ab16c58919a15896b1681e30ba65892b16c5810f3a18540f187410e8a113c2ba9624a8db58b43a087470e8a28f45bf919b0bba176c176946d07b558b63ce81df039e18622f6c5ed268158ae28589daac5329d405e81c9033d589e3a08745038606fc2bc54638bb6518a51ec7410e8a0124026857a93b7079c30e49938ec61d9451e89930212276ab12c7630eca32dc5f081091585588e3ba878f076a0eac908520fa41e5072b10c6b90c5e1aaab0fc27d050a0892918c7792461587631786f10d55586e03b82c6ac2b19f4b0a835d0ea9586617691ad22d60f52b0bc213299d5856176953cac272fcc01455bf8b6256fc2d54f0d87523c329fdd3fb2061584618f833eac1b109429f545ba8b600a2a37c4d928dd0aee23d82ba8bdf1dfc2f787c8ac171364268936e853f072414f5609836206a40da8f88ac0f12d425c90e2abef55341309554a56b145c191817b256957be28a95d78f0e04ec2bd55d58ec61e8a5bbc77316ee461aae7c5110ee61eb42e1858316ed56f61da8319071d56e62d483a2ab6b1c6caf2547d80d2))) (q (ReplayFast.packedGroup 6 0x1d843a187410ec61d9427b95cf09261bb49a08e690996134426a8461094e39548db8e510caa34646bb44f78ec6330a250c763132646441bec583198507ce024879d0c3a186427b81cd2ce907c60d581818aa204ba087c4b52b9500f60309544805b17849a0402b8eca1d8cb1c802d021e066c156806500560c1c182829104fe098c01e814b257206fc09d818102fe065c0f180c11c8237dc70781ef23824cf440a8848830312c4131802f03d217cc27b8081090a015c73987f1108e060201ec76504fe1d8c0cd8065009e1d043a3874506da0dbc0e0928503e218340f485ab08fe58d423e803c83e31d9413f834704c600bc0cb86830496015c0f587ef0fe2205c42391c11bb647646ee419b8336048a087cd1d005a0ab4015802f009e58e43b087430ec61d9435f82910e1609fc13189f3021e048cb2c81571c8a012409b9675096213d402b87f10ff2211c46e8181019a13a438d86ab167a2c3c59b8b3916820ce40cac4050a2245d2087c76504fe0d1c0158263005a0ab4017804f052205fc087819502ae06640f88e091c0259c48ec41f184c600bc0f88dff0352491a0f8c1ab248d0656131802f028e015c3f787f123ae204442381951bce47040079308832b0d1c131802f03de4a2c8e08de51bbe0d849ab8dea830338fc8e18df2821f05fc3b289f30056098c13f802d055a0194017804f0e8e1e7418290c702be0e8c0248137027659d40608e17021e4d5c72f8e4b0e3e4a7c9a3410f8e8a30ac26885b0818358bc51e402d805600bc107879d0eca0c1c35f82c5005a1374066925b0fde205c060810f04c607c46ea8a85030236ec30e96328303078c3b2827f068e27ccb1785f914ba375c6d981c3028607a46db8195030107c613180cd005e496c3fc88dd0fe220443b289b703e236ec0a8814b1b6636dc076930883e3033438589a126ae375c6e481cf28b212c4268845d09d2373c2438dca830347646dc410f82fe030401680cd005600bc92d87f1108e204426e86bf2c721d8c3b2829104c6060420184af2cf61d843b291c10672003c58b8b7f021d06060bf8d8d0ec61d5c3b281231b66470419c8a5d001e07cc0f8810f163616f4288876d0b0a1cfa060c02d019a00ac017925b0fea22443b2829112ca05fc13f8263068e0604060833906f906063b296390ec6048a060c29112ca05fc01680cd12aa122c242802b005e496c3f887fd00ea1fbc8eb86bf041e0b14b1c87630eca1d146f68df107e200f43528dfd08921a0c6f796691bca095cac1402dac721d8c3b28291005a048c0bf89651b7900b635f802b041e0b1401f96390e821d1c3ce8307060a0a440168df31b661c7c02e80c112ca4c846fe817f0fde06046ef86110f8a37e426284a11bba06d448482dd05b637ac6f281c123f6012c15381e88943141477d418182fe01740c18ddd290237ac0d682dd12124dfc2628df10b4e37e2016c6bf0056083c16283070522060401641898aa2264a0c0c069009e1d043a3876504fe0ce413184f51352456409b966f02ad00b63b187651ba625940bf8189030e38547068efb067229741318b1b162616842c28e5e805700ac066802d09420aac3d087610eca592c0c083050d7e1c2c4118a351b7e372c92c87f911ba13a425884b7096a375cac994789b7f1afc01684a105561e840158823146a03343b087650e16089c0fd8dbf0e36376425c844909d2373446c865524121fcc53fd27312b528d63b08763090a109c24280cd007e1c2c6e5848724b2373c3f787f911ba1c6c4598dc100c21d0c3558dd92cf2261425c82d71bae3734275890907c6171421548238056137401684a105561e843b296390e861d8c3a286bf0522208c2578a3509161244726896502fe59f401e4a35819a2552411c0cd0ec21d8c53f402b805a128415587a10ec21d8c148802b084e121427d8dd301822552015c7610eca1284b25802d03020c1401588231ba61c7c6ec84c50986375cac99374904700ac04796390302128401682ab0f420a44411895512ca12140bf8a351c161c7c3088e131cba131472d4e13897e12347294e0b9c9e123472b402b805a36f414880c112aa00b40158dbd8e52374a015c485005a128415587a1030258e41838291104628d46de848d1c9e38ec38f8e530d160b5c015925b0fde488c454826f002626626dec02b00ba00fc72b8e3d0e3e397416b925b12ca1fbc0bf8909034e14140f44a358ec61d943a2803d02fe2592411c2ab0e861afcb3e403d890625dc05c803d02fa16b2250ce13005a36f4060829112aa12143b08763091612447148e2507e2109a016c02d1c5a208c15b82ad0d7e1c2c250807d0e3611247128e1d0e861aac7198985097238a41f29236894300b40268e2d09ba208c15b82ad1c3a01840c0803f060e0c1435f870b0102121438d84491c66129c25c82d7099e49d40d3937c805b1c6c71682b71c4e12d441182ad1c3a060418383050e1638cc71184a11c521a2c1f3802d090a38c4274402da56e020434181970336092c7058de31c3600b4077925b146a1fc2250c7610ec61282711c2b7055a387471986bf0e861aac7168e27096a1374411806503020c143858e2507c648dc7148e230096386c32a936a9c47388c2689478a46f121c5de868b1c63235c460846e9c4738cc3a0879d0eca1f1471892371c4627048fd801b09b5) (q (ReplayFast.packedGroup 6 0x554c0964c119626130c2308eb7262222e445d92090cd246fc46c8c111d5e0b6c32a8353047e003c0964c1188c23adc608834706a23ad40e0961904fd304606e953b025e3aa40d3808b0372019c9428ec109a2132c9578ebb1d7a1c2c5de4b7f8d1251247584b1396262c5e0a48ea69627154452d4a5d8a9a296e2338ebe94ab03340284a4b83f635921f5c7cf2869094e261895b240610c41f58ebb0b8a094c760444b87ce0f9475c844b1d6d28f60309580946b096c73589a990f2267e2328ebc90f309644c988791495264e32a84c32412487421680132a91255606982db04b60e4a496c4bb096a3aec75e806b2539233e16680432372202c8d881eb03ea23fc1488eb10db651048be8689072a278a464ca3b1d4d22fe02c8e6a90930504a9880fd0cdd211e9408ea684a712d4423892d117e482446a842d252e0f8400983e3090a094c75b484785a21c3425a86df0f4a069c2d38ea9036606c475a8ea705da0d841ee46dd8f4a17c2129c4d100d60b4438684b512ee169c2d186891d524d4c0d981a903623ab475a8eab1d4e1b74757865504a61b6c98682388dbb01240d3870d01a60bb41b080bd01ba39ac132921708bf54a475843eb87ce3aec1f18eb7000e00341f082d10e1a034c25a8045101a202c93a88dd114e219424284eb07d61b6c36e864f0caa3abc22f8ec10b464d4c756944909335274758445f81a61c3427582d10bf21e9c75f8eb508be0bb4735948b2a22098475643eb8b6e0f9c1f183eb001a034c25a80451b6236d424c88c9119e247c4a48695052a47a2419c8d501a2053475f810f0e16574a411c4571d72018416d86550986052475584611d6e0f8c021846508ce3af475f842d01a2482446c920d262606bc0d4810b102b3b04408c5a71d51203e25c80cd04ca1c3499980588cc74b048b086148cbb198c32e47d780ee06920c4c1890fae2dca3f8ccd50b1232ea3ebc18907522f4a2b1cc43076a31d22aec5630aba1d523d0cb7d170e0ed45d045678ace15b48ce479d9f0a17e47c446eda06a33f2306d0350bdf30442c48c41076a31ca27bccc519be162467e41d581920752250ccc3159e04245f642ada2fe4f9a0f9c081057d075e3c3857883371f3c2f74189875a0e9c5c3410b81823d6c2468ebc818312442438eba806f033492a8bbc805700ac0c49637068e075c6cb87410e8e00dc060836f1b3601240df9675096213d438d8daf05b6042c26a84d11b46369432a83e7085a22ec8df95e32a6636641558d9c8217369c6d4879d0eca18546d685f913e5030601b81d7005606246cb9639060e0c1435f86831b521e743b187650e8a59a4a4c8065033636640ae8a55018220cc95c4037831200ac0eb8d972c6e1d043a3830502a2052c6c8836f06da012c0e0967514ba114c6d180371b321a0ca4c40379b220ce401b8d9301da01042ab8dad0c1a13440bf8da50d06042c03183e70496203c0f587d683131d9413f82ad03ae1d942338189029207cc6ef84a11c2d06262338457055a1d043a3874502b60dbc1b6857b0eae062402381c12cea0d1c15683070d7e13d423086832cd213dc37641899c5e380c71381891bc513de0f180c11bee13dc70346ed8f3a571c0f48bf709a2129a27bc0ed067200dc0bf819703c6042c060880f251a383a156c04703ae1d043a387650e8a053c0a281531a3a385c13f836f06da1d5c70880c10af215ec21d81cf2ce9075e3b2966703a21fc44088157005620443f88d930e52369cb1b86ed09ee012cb1c87410e8e0c1c18286bf06da0ab433696690496075c01384b10b32110a156c7410e8e1fc401588112c6e0db46c987291b4e13dc0259639060e368c25a81d70f4213da0ebc1ab01a21d8c3b28065055a048c0cc8d9d02fe365403080f123b247ac8f982d7107a36bc0eb91610bfa36b2408c4670dd91fc637684f70056053409285812c6e051c1b08d9114ba1fc43ab8d988fe3367c3a0879d0ec61d9419c8bdf17da14443b6871b1b5e1f1c24987a714b65452376c7290f3a074430e84f700961fc4408963706c21bb2408c7650eae09fc09d88108ddb1e740e8861d0dda1c2cb1b8e4b1cbe59cc09b81ad01a259d425884d509b2134472a84611cd239640228e5105ba018c24392748fe3074437684f72c721d043a387630eca0c1c18286bf02b6048c3ab88010f420ab403e966d03a21d5c3ce861d0e861d043a2870b0d06092c01392b70e361aac22b857b0fe2073c4bb92850962204472f8e551c8239447348e5901a20f8c91b48118eca27cc06096308fe31e740e8861d0eca398a3d0c6bf0d0659a2376c1d10dda057a39fc4d70e7d1d5e3b0876503f6089a39fd42d0cf2009c22144f783a213dc0158d9b0e7e38dc3a087470eca09fc1b7814503e63794250c4a113e51cfe3a087470eca599227bc1d100561d043a383070d7e598c02484f72c6e04dcb3a86ed06d63474057876513e613d42298da71b4617f46d684d122c21a0c22e84a71b4a36bc6d084870caa32b2376c049005658dc09b967503a21d946d481f309ea58cc6d344f7acc601240e88765028a05340f984f71bee09fc4f981370c0259d427a8df289ef0744b3186bf060e05340f98049024a1d043a3876504fe27cc09b836b2cea0ecc2508a5d0e821d8c3b284f7251e1db428895cf09264d042e086118ab623c44cf44f7815e) (ReplayFast.packedGroup 6 0x1c2c94185f0840f02fc06f8e6b01ce3af40718eab1b9a3abc1028207004e06ac01f80a91b66110c2ae85490ace3afcac28ec10c021fbc3f9881711ea204409785cf1d6a0d1c3d28b0c9b9f36cc25984b5096e3aec75c8ec10ace54726e6c1ab05a6299a6e5c2cb052649e491f4b078a92155c5834c11837206bc7538eab029230447354dc985da36cc01181011b921d5463f878304a1372601182ed0ce2092a6e0c4671cd536fe45988171b7a0d1c1b0812f1d4d36f68a191371d7236ee32784309b7315bc7604db7896e455a6d7c6a50b6136b65338eae9b531a241474da780d63aec2328ebd1b4b115c36a8eb89b47193c38d87069497011c06f80bc88b33b0422c854d1d7e052c75581af23ae11341a3803f017e292c75a83611d5e097402c87f5107e368c484800b046d368e0d780bf015202940518d9b1b3a3af2525c1af113a11340998347007e02fc0528da107ea242475982d905ba039c7578ec31d7a0fac2fe8ebb03b216a441e8a4b24ed368602f809300023aa41de93251b330e0c0bf817c88b33b0409d844d11663664755804f02c202fc215800707c6496c75b87f5107e368422c8ebc9b4306bc6cec5fd03b13666a3081e702963afc2fc8d978a9a331a525c26314963ab26cac0bf01460164ac2825d1d5a3abc0fd8ef2888f013c071816101ce3af405f85a9088e3ae490188bd0ff20164ac2825d1d5a3abc525c64b149516a60738ebd017e3adc92c87ef115222621fac1ad059e24221f5c3611d6a0bbc1af8367089a04cc09b8049068e36cc03584d3017a02fc1fa8ebf02963aac6ca8eb104061a941f5954f0ce216a26cac1ad00c20b5404f91d1114605fc96f83bd1d520e0c0be43eb85de080c35295e505120fac8cb481180c20b5490643f5817e134c035804f05de16040b080e31d660b3c1328d190fee21f4181870b0cce5794381948b0d120fd2226c13700920d1c25884511cd611346cc88111d7212ec2618d951d763b0c757806b05de02f2408c13b1b2e182e2278ebc889b1144735808f013a04ec1a3844d1d7a12d425984b91d723aec76184472a3a3adc327867924b23abc3f7825d23ae08f2226c4511cd612c409d8137009236cc2268eb91022130425d84c31d823aec761860b1b3a01ac2f88eaf0f021edc2d1835f05de1d5405e952f0d4219c4281959888a305342284d9f889e3ae26cec04f0136027425884dd027604dc1a388111d6a367475581610c1617c43d283c311421fcc90e922a9b3b0124a308d949b370b341698eb3250e3ac26c9c4cd0f86182c2f84811827604dc02484b1097613042618ebb1d823b0c03587c322c217c43058d9888a305246c98ebd10223ad42288eb9098624b41788ec29b2704ec02484b5096612e475c8ebb1d8601ac1fb951d1b261e1433c923a9b3304ec6cc805b02c13666a308d97896a12cc25c8eb91d763b0c332951c902320440708160902320440b04d95811e027425884bb09863aec761806b017a0bac1728eb11d6607d412d8851a5ce08da408c13700920d1c25884511d7212ec26084c31d763b04761806b017a0bbc17582e51d5e3ac4759825910a220426c9c06b096e12e47608ec300b645826bbc3f3005134660258db32a9a014475681fb006200a41f98eb68dab03441f380450966018c02386d51d66363468c88c311b248340d681af035606a475a8ec11d4e3aa46bb810f1b23053475f4d7780ce12cc385870d1d864584a268a5d8d1211c236ac0d107ce12cc02380df08c251ac52e8ec10daa06b40d581a91d6a3a9c754814d00ce3afc8b093131d86236490494e9085a152432a944506c23aba36ac4611d6e037c06883e7008a12cc03186d5085a482446c920d177a0b248e546d588c251ac06f8a5b01a20f9c02284b300c64c4c46b88d51182242423782c90daa49347614a5d88c251ac06884b30bfa139c46c920914ba53a268cc4b301a201140318d8d1a323b040d785fd121223546bb4d1989660f9c904842d29d2152490e80471a3206b40d581a91d6a3a9c7548067288a0d1c1b08eaf0caa09649458ec31d621f0c8b08399234934666c6804500c612cc068890911aa119c06884b31d7e34649894d8d85920b2c16682d11d623abc76182032aad35de25a84e71a331184a354c11808a3acc0698261005e01443f788b323ae304475782cd03da255411b8ec3068e13642698ec11d76520ca7481b9036a152475394451d51304675980d304c200bc02887f911ba1fdc43e87ef116630443278c2b1d8613642698ec11d7653a42ab854d1d4e33560a58ebe98573acc13080d305a21c34a4e82ff05263ac2608c4b101a6480c75d84d31d861c34129c25309d52c1e0a08ea6925b13044968ec082ab0554757846708c23afc75b82cd04b20d4c2328ebd29ee22e445d8669237e04b4007823682ab0bd40608ec301ba011c21482ef0cce5274125824f2916119c758801f064a3ab415f8ebf02920a4c753825f0aa22c1c2bb91612799030658981491d4e30447598c2b1d5e055416884c301ba011c2308eb7262222d445c920923da19a446c80c1068e0d44a948eb51d62070417691ad2b0e092475682bf03d6097c1498b07247e46041c183de8183011c096812f28aa069c0db81b900ce3ad476082ed253a02f475e84d101824a5a615c2d1098628d432a8353047a214c42b8669117a)))) (q (q (ReplayFast.packedGroup 6 0x12d40588eaf034e06f475580d10e3e155c76081cf03923ad4754945505b20d64700471f840a3af40de8eab096a03444af8e6b0e3e296a0dec2051d7a12d40588eaf018206f40e181c11cd63aa47608eb5019a155c89d471f840a3af425a80b11d5e154438f8eab018206f40e08e6b1d523ad4066913a8e3f081475e81a701a2180494880b11d5e07c438f8e0e840b08142328e6a840b081475a81cf1d82072c75381c728aa070475580c908b6113c75b8eb9006257ccacb420581623abc0d382d9040a3a9c0e281cd037e3aa47608eab00be032471188391c35388e0588eaf0086069c48484c11b3d386e0ec85fb08c63afa102c0b11d5e0d6416c81a71c36081475580c914cd386e0588eaf103e46fc12e80b11d5e0d640d380b72aea572494580cb1d5a3ac475989b3855626ca709c0b11d5e010c0d391df00be3aa40e281c71c25385ea49828e9c27211c75a4e0f86b23ad26ffc28f1bfb0e0c0b54b2b819e032c43bceab018239aa38fc1a70396071c0e78ea728aa56547604205837e06f4102426d8396071c102cdfd1d4d04f606582cf2bee0ef414882931d620e0c18840b1840a02c47358137165502c60588205037e3aac064803f039a3b040e28ea903963ad46ff81a7014a02dc02887ef0fee1fcc911887d027a0924a9481eb03f63ac47568877102209b475984c5096e0a441868ec30e3e3af209ec137040902c610280b7016202ac6d9802f00623ab475b81fb049609243c2813c9c1319b412547db8cd21fd402c42059d4e081470b8b2a840b3a9c735820514723a9a102ceab03823ad40e18ec1037a3aa405b820504960924709864f068e3b0c8ec84c505ba207c3ed88ff01963822102ceab03823ad40de8ea91bfe08141018eb1074a0e2c5924e07805e3ab2595cdff016e0924a94820508ae3ae459580c125852cae75881cb038a073409c814d1d6a3aa41d28ec11d7e0e2c2a68b2a9bff069c05b8dff1d4e072c0e681bf1d6a3b047558e071c36093c0a68ebf1c1e17ec76184c50f4e11843368eb71c1a3ae270dcdff026e3a9a6ffce1b1bfe381a70ec821117a10c270dce0708ae02dc12786671d72381ca948eb100c2069c76184c305ae0304755846708ca3afc75e855101a2597a6ffce1b0c9e199c3368ec31d72118475b834701823aac4cf84c307c603446ff842d1d6a22e40e381cf0cd251549798ec09c3702dc1278e17868e0304755846708c2115c2328ebf1d6e3ae475e81f122da53da703c0b71cd6381ca458dec9c0f39ac01f81a7014a02dc32786670cda19ac7618eb90986381c75381cb038a07340df8eb51d523b0475582dd0f4e017c064936b100a202c75b91ed11fe1b7c3858e17049254a40f58eb104da0a4417c830d1d65385e05880ab1b66091409ec35f027a35da703c6671d8619b475c84c31c2e381c76081c31c29385e73580b7049207ec6f64e1594723aaa703ceb90aae193c0d383471c0d384e05b95569c2345b40974e07825e208445e8e069c1f02dc09b95b09c1b1534a8685cf1c1723ec45c4e09a4863aca703c5570861380e1e28eb09bff069c16e84c31bfe155c76081c91d525154700c05f23d537fe825899b00c2003475884330c9e52726fed1d91d5137e645283c294ef0aac1864a3983a204940ab47db81e2017c0d3835123d5049e1018eb100c207ec7568ea71bf20bb42ab8ec1039e07ac3278db3009e37f476184c30fb628e475d81271d7a51840738eab1d6609848f04a39848a081417681cf0b4629dc1ee47db9d5a3a9c2a88ebf0aae3b040f5801f003202f426584d11d7a3aec6e0812787ce01140179203147222d409387da9bfb199c1018eb103f63ab42a48027003e00646fb8eb90aae15447608ebf09b245843e181cf040e26fc6c980e89bf3080c75881fb1d5a1524013801f00320b5c7618df322c23b042ab8eb90cf237de26b84429be70b5c76182cb1d66199c1034df191ba20826f7d4991bdb098c7564deb81c64ae26f3c0c11d560344214846708c23afc75b95890076043c385870d255e3aca01dc03b07c6034425a804511b2237490494f7262210b475385490a9a193c760949d039a3ac403081ef05ae1f7440680eb1ba60502184c4611d6e0f8c1a382ed125a037c0608eab1b4e06ac02386d51d7610b445c8669025e04a42ab9455255e0c2476081c909a222da58bc3e708592c4e36a8eba88ab0d44753415588aa3ae2060c0dd08ae3ae40608ec302aa4a6475941559626055458b4de588c23ada6f1c4551d7d377e0ec8eaa9bbb0b9c758806105c23acc1778ec300820b2406984b90e1a203440288a7104a1b6c36f868b0f4e3aec76085a71d5251546edc38b02d537660db804106b2375c9069219243a003c11f4dd78012002caaf4dd59baa034c03082c90a92193c21f8eb9008a49a2534c70d14d1375676184c3087e3ae26e9c1ab035a3736753884986c23ad22aec1ef05a6095c11c437181be39ac01780e71d7a02fc0528db3013a12cc25a84b709723aec75c8ec11d8615bca8e88490cf20d1c13183711d5d081e06f8e6b01c63aac0738ebd017e029c6e68eaf040e373c1254207817e037c73580e31d56373475780a70aba3ae4103824a8abb038c75580df1cd606ac030803f01ce3af405f80a9014a257c2ab95850a923b043f787f90fe6242446e881105ae3ad476192ff0f86) (q (ReplayFast.packedGroup 6 0x12dc066925924d61fbc385870d11ea3b0c97887a50b91386e2218665101e3b0a521c03f096e03345214e139d6e160406684dd1d7211a4022854d01824c447559209035e483246bc8d71b66159c7608ec304063ac416b80610972033422484571d6e39ac01f851d233a15cc75381b91485235e01384432a3a37dc25884d51d763b0c76088d71d5e080c758868b08a6115c2248ebf1cd63adca3585f907ca38c490948d789aa3b0425888d69c1f06bc6db48d788a6115c2248ebf1cd63adca3585f907ca00c49098e7311ae095c4608ead08de07f4701c68b1d61248e1928923150537be25c84c3097e3af475c8ebb00d6258a39fc1b70fe6010406688111d621fbc004890905b23abc333949c893306dc02080cd1ba2378c3f787f31166205c09781290a9200240088d9d1d861cfc75c84b512b6204432784989bc7033492d4dd1836e01040668001000e000c01781291d5a20848f99499117a193c4ad8eb90cf23b0c6cec4b905ba483264ec0cd266d2e067588eb50fde475c12e932693670b7c4d94b6984b6537253fc64f0caa5274757403b8bfa06bc75c84b514fe193c32a8eaf08ce526475f8ead1c1a00ec36789a094ff17f40d78eb907c612d421688b911f6119c75f854d0b9506fe75b8eb907c612d4022806b019a003c26881bf1d8629fc7558b69008e037c525928522b20b8c7578eb11d6a19540d6964510212da603584d1037e3b0c75c8eb7001e36cc7358b690c9e1954757949905c24a14756949d2bfe092c7588023040e168cad58ea696d312d4066936a94ff3ae425a80cd001e03040718e6b250a3abc32a82db0e3d06fe2688eb91d6e003c1728a4b1cd61c6c53f8eab01c637ac94281bf1d4e57d47574a7f8e36003c26882e5149639ac25a80cd14fe193c9b54a7f896a011406695e525fe3ac475a8061035a0b54521d20d11e71fcc92c4877819a137475d810b0966139a430c2e524511f6e4088eb08b1b032492d430d89860c340dd81b9035e3ad47538eab05c6163432787da8b1b0b8c261858d0fb7038c066830f02961c2c75f854d0bf22da4218458d8caa3abc1b095fe861b0334261804505ae018448487ef061a163432a8eaf29323ab40178def00a1163603082d709860114066880d117a24243f78a7e861b0114066880d117a24243f7864f14fd09be170830d09a206fc75d9203116a2304137858b93123ac2137c4d11d76480c45e87f9019a0aac118d5851d590816a4e824b1d6207ac16b93da837f0334007864f037e39ac1028eaf05c25264a4e952504960c347568eb109b213440f58291005e3b0c75d82d70d1609bc43087f304c60142102c1bf1cd6193c25a80cd008a003c32a8ec309b20b9438192ff0d123ad41029159017a3ac403381f51ba23aa2102c2d900923a9c0db8a66837f003c0608eab1b4e1b5475d84d1250a292c75782e50caa3b0a0dec0a70e2a1a948cb85a30f7a524c1638288830b412c21540b18aa2597a007c2051d7a03340de8eb901623abc00784b71d8207340e781c91d4e3ad47548359030a39ac8ec81a78cd21fd42e74185837a3ae46f180b11d5e081475e800f096e3b040e78eb5039a3a9c1ac81c31d560724a2a80cd02ab1804a95400f840a3af406680b11d5e069c6da8231037e3aac3ed8e6b10ee003c75a81cb038e073c7538ea928aa3b042fe81551d7e153c71588070256061416d882111e624042c6858b148656343b48b8082ab1f6c73581bd02a9003e1028ebd019a08c43ed8e6b10ee06fc75580b11d5e010c0d382d9013e20fc0078ea7039a3674760400f81623abc02182051d7a033443b81a705b2483490e8359047e003c8f54877840a3af406681bd1d7202c4757805f01263aa40e281c703923a9c75a8ec11bb2153c6f147db840a3af406680b11d5e1f6c02f800100123aa40e281c71d4e3ad4af99354900701643f7881725f91f6e0df8eab040a3af406681bd1d7202c475787db1d8619942248eb710060b6416982cd1d6a3ac475981cf2b6a3b0492c810b0bfa4c02401c2051d7a033411880b11d5e069c40147db840a3af406681bd1d7202c47578043034e0b6c90687f30b9f496470041bf840a3af406680b11d5e069c06081bf038239ac7538c9d1d69033606680d110ed09b60608eaa846306f475c8231046b115c73542318b9e02c475782d9046a08c475a87db04d9173e0de8eb90b9e38062248eb68b9f02c47578043034e00c492c8e130fde08cc40b890900be00247548129038a3a9a0dec2051d7a02c47578043034e02e405b84b5037a3a9c0e581c5039a06fc75a8ea91d823aac16c805f0bfa0344906809f1212482445188d51c0239ac6db84e70e16173c2a68ebf1c1e3b0c70d864f0e0e1e9422e8eb70062042ca8895e50466380a70dc42d07c6117475b4e0f840a3af47008e6b01623abc02181bd1d4e06fc75580d1096a0714754805f034e072c75a82d9241a1fcc904865524b6001c216471f84ba55422e7c0b11d5e06f475381cb1d6a0b640d381c51d52017c1028ebd037e3aac06881cd1d82010c6db870b096a027c47d920d241217f405c80b70e3e173a700c2051d7a12d40de8ea7038a3aa402f81a701623abc02181bf1d5603440e58eb505b2027c47d920d2412073476080b9016e36dc38584671d7e1534521871f886227243d2864f0e0e3b0a0dec2051d7a) (ReplayFast.packedGroup 6 0x3ae47608ebb13f20f9c04b41d3820a3abc02180fb1d52017c07e809301d6008c1d981b303a608fc2fb8829061212c426b84d909a6203475c8ec11d76231c4fc83e7071609c4238430983a603fc07e8db30cba007400b800f017a17dc41481d3047e03ec75481b30766041475780ff01fa03ac01280230a1619cc75d85d1061119ce01281d30cf619cc75c823f01f63aa402f809303660414757804301fa03fc00e8017001e02f4285880d118e17dc41483b301d6008c1f38a5d06130c246ed8eb08cf703ec07f85ac8ba3010c34486a5122a3ac2285c50b1d82130475c94211bed142e0078db30ce63ae425a8ebd0a1612ec75d450b8ba2140c28589772a5e1b943aa85710be119ce2b78df68bef074c11f80fb1d5206cc0828eaf0086017c07f80fd012636cc04f85cd1d8217dc25a84b31d723aec2b7866f2a3917de07e80ff03a603ec75481b300be024c0828eaf008608fc04f801d002e003c25880bd0b9a3b0443d88530766008c6d98ebd253e03847598e6b04b60c0c385860b1d7212ec75d85d10c9e213475886a50611174638187070d421ef43aa45cd896e1304136c60b1d7108fe00b801d001e02fc06680bd099a3af20e9c0fb1d5206cc1d981051d5e03f404980eb002e0074011800f1d8608fc05f80cd017a3af426484cb098e3ae47608ebb0caa1e9c136854d1d7e074c49788c524ae2624138c68906123ac20e9c0cd1d7a132c760808f105223ec0b385cd03a6052c755426da90e382c2e8423f9d8603ec75481b3020a3abc021805f012609c41cf880b013e48348df88fb241208fc2a4826d1d721954219801316dd09b62a4856f0ba23b0211fc0fb1d52017c04981b3020a3abc021839f101a231c40588ff237e08fc760826d0caa3ae4a8e844f1d76112475e88991d6d09b63d383b3020a3abc07e80fb0126008c92b868906123ac4a99834704d908fe0828eaf008603ec754805f012606cc1cf920d2412202c8df802526763ae432a834f260e08fa1cfc0fd01f6131426184bf1d823ae475d916f2a3909c676181051d5e010c07d8017003a003c32782710e921e0c3be878504da0e7c25884c509723b0475e91410be10e7e344864f1d863aa40d983b300be024c01280170046202c04f88ff107e1b843d38ec1073e1344b0586b10d72351c143439f8366005c00e800f017a17c42f981e71bbd09b607d8ea90766041475780fd0126008c1848eb1069e09b2138cec301f63aa40d983b3020a3abc021805f01fe03f404980eb004636cc3aa862f06123ac40fa838b0bee09c43458ebb0ce60e7c04f4673804a005c00e800f096212e424184ed1d7917de0758863073f20a40b54309873e0a3a136c1b30766010c02f8269071654cc1d28c3710a64874451920d0dae0f12082c133020908c675e84c7099616ca114c6730cf61d52082c0230491025e23883831b51024e16481051d86008c04980970cce094204bc1051d86024c6d983270452149404b422981260b24011824a820b024c164802304920b5c75882d11d660b7475a81051d72024c04e8099011a0b240758023068e0d84753824b0c9e08a4735846506123af2114d36b02523adc33495c50fea08c2082c26d012636cc0828ebb0bee3b0c16e82291d6917de012802310e219e43508327120108a616480930046209c0828ebb04da0b5c75886a7012636cc19383630a4a1d52082c26d0126008c235882d064e31fc75a83610452041476182d705a23ac4759917d0d7217dc3544105804a19e46fb85211b92041263fc32704da024c0128db305ba0b547618eb10cf21a8c480cc7f1bed08a611a860b013220b404983611d4e0d1c07581290cd21fd49fa846b004608a4a168ec2845309b401186c905ae17fc758827d1bc608a4703482d81260b2401188278cda0942136c0930592008c124809304da3b0c16b8eb117aa0b7475a8399004a007400b8ce106c21f7629281048ce304c48b694e884db024c16480232aad025e338942e81270b240128017003a008c0078eaf05b60b6416682d31d863ad47598eb11b363af404989c1017a292c7558e6b012e33841cc826d0512574445b8ead289a1c14381802f04ae3b043df85fd0a4a193c04e808d1b661d543378eb926f239cc75d84852a5d09b675782d31d620b6475a809707320b6c76185251b5d025e75782cd1d66003c00e82c90126292c73582d91d6a005c4e08eab1b363af41698eb105b63b0c04e808d004a008c6d9828f0d460f548ed832718fe1f0c71186f11d8203fc6fb8ea729663ae2049ceaf05b23ad4164800f04da0f6c16d8ec309a63aec26b8eb907ce136476080171b363af41698eb1059a3acc16c8eb5013a025c04980eb004a00741c18ce107323aa44fc8827105a231c23888990d123adcae88ead03da1f7401784611cd509b616d8ec309a63aec26b8eb907ce136476080171b363af41698eb1059a3acc16c8eb5013a026404b8093059203ac01187a50dee0a2414782ab07060e647568ea903da27e4413882d0fba240401785cd1cd617f41364d9b85b63b0c00784cd1b35388e3df86a30ea9172e2fc84b71202112475b85c90b9523d673585f9096e03342248eb724b217243f788f50b95386eaf28eb08b9301342fc80cd036a06bc0dd8ea91d563ad403392590ff2237443b83f7099e27047598e1b0a9210fc26780310bf2))) (q (ReplayFast.packedGroup 6 0x6c75380eb0a9204b21cfc09f1d66024c012800f1b66110c327866f047a3b0c42b870d11ba229c27586df0be61b72136c2ed04d90e1e00d8ea701d604a2118c01b1d4e03ac0db8128813f006c7538041012603ac012838705c20b8c16f8eaf1d6a3ac40db8061013e08c4906438d903a54ca1c3c01b1d4e024c0758017003a003c05e8a4b017e038c7358eab035604a48f583098cd20004a6c426d80363a9c0118db3037206c47608ea90b4a0404114824a83a73b0c33c824a81f7006c22a409fa3e6487409892eb2a65015641588a52691006e00d80551d860b9475982ef1d5e09641788eb505d63ac4993801b00aa3b0c07d8ea905e23ad41758eb10716027c0758097812e213a02ac01b00aa3acc17182df05c23ad47588eaf03a6213c136864f069e54ca136c1d3109e006c02a8eb305c23abc1718eb505be3ac41368eb9069e25a2136c01b00aa3acc1708eaf0086027c07d8ea900be024c0e9839f100a08c6066860a83a703ec754801b00aa3acc1718eb505be3ac41c5809f01d6025e412816a80ab03ec754801b00aa3abc1768eb505ce3ac41c580971cd603f413283a51649025e07d8ea90036015475782ed1d6a0b9c758838b01fa0e94595805f01823aac59284571d72011426192a72435015602a825b146a041473540559656015476084c5012e39ac4d4810588ae3ae204bc09f008603ec754805f0126202c8df80971d72552400291de812f027c07d8ea900be024ca8880311c01015602a84b9098609b202ac0431656027c00d80fb1d52017c07f80fd01260094405887d237e025c75a80551cd60304755899d0e1a267a02ac09f01f63aa402f8093003602ec01280551d721954adb40558ade110c3278054812f02ec1748eb103ea552404b8eb8813f006c05d80a701f63aa407f80fd0126009400b801d011606d40d481b31d823aac75a9161018227041768ec31cd63acc757825b012e0e4c75c40979b66027a00dc0fb1d5203fc07e80251b66006c1c38eb9012e06d4760809f8ade197c2214097803a005c007801b017a027c7559461012e3b0c6f58eb30e1a12e411880bf03a63ad40828eaf01f63aa402f8309119d027e1c38eb9012e3b0c04f84b90c15027e07d8ea903520c2404b8ec30462007400b800f003602f405f81051d5e010c02f809301d6008c04f880b105223fc1c68a3d0dc23ac43448dfe86130e1c75c83091d7603ec754805f01fa024c327951d22de112422784571d823adc75e8a431cd50e3607d8ea90352017c049801d002e003c00d80bd017e04147578043101a23741c38eb906123aec04b8ec301fa1e941c6864f0d9e54748b7844f1d82268475e438d820a3abc02180fb1d52017c049801d002e003c00d80bd017e027c414823103a63ad407591e5068e37f41ef4387812e3b0c118801d002e003c00d80bd017e041475780fb1d52024c32a84c3070e3aac0d4951a870f02fc1b2c0c1072639aa184c46b01f603fc2d840978462007400b800f003602f40e98eb5020a3abc07d80ff01fa00946d98309071a112c75d8387012e142c3aa86a307ba3ac41a3813f2516213c4608364812f003c0e980971d690e1e6d9800f01fa03fc0e98eb5071a112c75d864f0cde0e1c75c444b8d42025c3aa438d861208c400e8017001e006c05e80bf03a63ad40828eaf01fe03f407d8093004a36cc9e087050c9e19bc3858eb9070e3aec2d68483090a140c4368ebd068e12d427492a304790e1e118801d002e003c00d80bd017e041475780fb1d52024c25d951b03523aac06095511cd50c260e98eb501f603fc18443658d1218bc2388df707ce3ae2118c1051d5e08c475c845704e108c600e800f0036041475782311d8628d47598a4b04e108c607d80fd01fe006c6d981051d5e19740e98eb504620c263e185ac84631c1c38d82591d65025e3df836507b9006e0828eaf008603ec754805f012603ac6d88db50962025c00d8eb10462112c75c85f71d8613642698ec11d7606d41f3809f241a20344149209118e27e40b385d129d211b41c3838d0ca6195c18445f79d62208c138444b84620414757809700363ac4258804301f63aa402f809309aa133c26b8ec11d763b0c0da880d118e2664225827184ba39aa118c1051d5e025c00d8eb10962010c07d8ea900be024c1188eb909aa133c26b8ec11d763b0c0da868b101a231c1384231820a3abc04b801b1d6207d4258804301f63aa402f809301d636c46da82311d8613642698ec11d7606d41f3809f241a20348dc88292412231c329865713f2059ca74846d070e0e34184c553251108c60fa84b101f63aa404995490caa215c51e88bd036a174476083e709a23aea04bc0fb01fe0334118401b8962041475780fb1d52024c00d81b503523b0475584d909aa03047618eb91cd6195438f401b896202a40828eaf008603ec754805f01fa024c04f880b241a203441491bf11fe482446380971d860c2426784d11d7219542e880132a9228d4759801b0d12472c36d401b80460a3c14482ab0686006c18745d1896210b2184c0fb1d52017c04984b1020a3abc021809f1052203446380971d86483490480eb00463aec2e8828f070627e418445d19d7612c402f809300862034463868904e10c2676084d51d72195458b4271896211c41f383e51c023ae204bc4b101d6008c26b84d909a6) (q (ReplayFast.packedGroup 6 0x3ae400d8ea7012603ac00b801d001e08d475992bf1d7a025c75581ab12be39ac52584d11d76018c4034097812e04c406a8ec1002e08d4759810102063abc049808f1d72195400e80c128f2038c73584d127c20c3c4e482571d761c2c45d8ead11fe0aac70186da812f04c406a8ec1011e3ae40818eaf0caa03ec080801b1d4e024c04b81ab06ca3aaa11ac08f1d72040c757865501aa3b0409880fb0202006c7538093002e007451a809703563aac06093751cd6255475e41318202040c75780d51d820154754801b1d4e024c07585a71d76018c09882351d860bc475a81b724f908d609880551d52035476085a71d7604040818eaf011e3ae400d8ea7012619546ec91ef1d6a1a2c1748eb0826302ec08080d51d82006c75380eb011603345958ebd1d6608d417282df02623b0c7588819118210ca080c1031d5e0354760808f1d7204040668b2b01f63af475980bb046a0b9416f8ec31d621954a999579086504060478eb900363a9c2a88ebf0a92040c75780d51d82024c08081ab036e3aac75a80c1047e39ac761825d0725040600d8ea702063abc1a98100846308c46e0410181aa3b0402a8ea90202006c22a8ea682070354760810305ce3ac41778ec300c2024c1708eb31656006c753804105da3ad40db880d118e10ce02a8ea9011e3ae42d389891d75040e02a8ea90206009400b801d004636cc124824b0cc24b5a11fc4d90f8626fa080c063061103ee00b801d001e02fc06680bd09963af206ac02301aa3abc07d82ed02020d1c124410181aa3abc07d82ed00363a9c0dc808f1d72155c02a8ea90206040404980eb004636cc9798821117a08fc90c806100c600347588ebb08660e643278bd504a21a9c1b18754847f008c23640fb81aa3abc0118eb501f608fc5958eb305c211b6285838d8c9e092a11fceb5011e3ae4075801b1d4e03ec9798821117a47cc06a8eaf0372155c02a8ea9020201040498023243220440068eb108660b9c327844b04a23b0c1b693e70f021e9c530412d8c9e55ca06ac12d01aa3acc0478eb9047e3b0c32a838d00363a9c0dc8557012603ac2858dd724310e360478eb900363a9c07582df05c63ac475a8359071a4bca11fc0d51d66006c75381b9011e3ae42ab809301d60b9411f880708970154754802300c2018c758844b1d75035600d8ea70372023c75c8557012603ac59580d51cd6030475584c91d86201c011806100c63ac475d846d0d4a5642264cb2b00363a9c0dc808f1d72155c0498655146a025a236c0551d52023c75c801b1d4e03ac1c183991d6a0d6497992d326e5035659580d488971a940bd828e81ab006c75380930372299a04bd3812a2e10ca02ac055012e3b0c06a8eaf00363a9c0d88093003a003c172823f0896292c5338e6a8897025c761801b1d4e06c402f808f1d72010404984b109a613644068ebb1d8222f41f385570855015600d8ea701aa3abc1a98eb300aa0354757808f1d72006c7538017003a003c2258eb508da12c425a892d017a5184735895d1d5511b6759844b1d6a2cac04b8ec300363a9c0d8805f011e3ae404980eb002e007400792190a92155c2a88ec11d7e13648b087c31b2626fc23380e88897015459580d51d5e11b40478eb900363a9c00b801d001e12c425a80bd1d7a0384a308e6b2b163aaa02ac0971d860354757801b1d4e06c407582f105d63ad4758838b00aa05aa04bc0d51d5e006c75381b1011e3ae404986550986173c04b8eb3165626a42648e6b06b2112c75a40978b9e023c75c80d51d5e006c75381b101d60b7c1718eb11d6a0e2c1ac809712d1173e0478eb901aa3abc32a801b1d4e173c1a9850a8b9f006c75380d51d5e0d4c264450b811e3ae400d8ea701d6005c00e800f017e033405e8ebd0996131c760896f1d75035601180d50a162cacad08eb28a17058c06a85cf00363a9c28582ed1d6a0d44236450b8036058c06a80230a15173e0478eb90036008c2618ec305de142e285825081ab058c00d802301aa0bb4124850b864e1f7206ac01b02c60354011850b16563acc919832706d9142e75a86671d8603ec264c08f1d72130c236c01b1d4e017c0d8845581d6024c8f541a789923af2096c01b06a63a9a047c08f00363a9c0d3812c88970b8c1748eb31d622cac12d8a3c834f19b40d3438784ba3aba11ac01b1d4e005c00e800f0469069e0d3860a846b4c640738eb5250a0d6475741a7870e006c7538017003a137406682351d82115c73581a7013606ac0db81b11d563ad475489c11d66112475b92590ff223741ef84e90b4e042a1efc70b0e1a4bfc76143a5806200dc184c5a71d75069e01283870886006c22b8e6b019a152475380eb034e04aa11ac0cd00363a9c0dc84b7046a00941c384430a92006c753809301d604ac1848806873f0e647584387811e0d1c00d8ea7004602ec128812d86a63aba047c01b1d4e024c075808f0962135426784c91d823aec75e81b900c6033490c854f013f114c75f408f825a19a43fa84571cd6023c757809f1d66074e59585ce813f008c007809f05c237bc0e9408f88ae39ac09686690fea207c8df809304da173c759808f013d08c6118805084db096c5b48231800a08da096c01b1d4e08c475a83870116026c0dc81ab0362027c7608eab1d523acc0608101020639ac1368eaf04b604b41cf860a825b) (ReplayFast.packedGroup 6 0x9be01d8270840b08149f0803b1cd609bc15c8dec84df02ec6d9846e840b4a642588eb9007639ac06a82051d7a03343ec9377017636cc76195491d5e09bc75d84d11d820c34758954108df1e8c393830e84df12c475c80d5007639ac1028ebd019a4ddc3ec8ec32a923abc6d9846b09b609bc39387230f45081605d926482171374085803707ca295436587ef115211ba06ac0d51d5e4a647618655040a3ae22aac5f926662952102c0d51d5e4a6476182db089e112475e8eb7040a003c02691591d6200ec73580311d7a033406a8eaf0aaa01ac05e82e31702496a2aacebd0972033401d8e6b1d76042c1f2868b08de23cc461420589aa133c7608ebb00c6112475b84531d7e00ec73585c91485069e42587f681ab0b8406a864f293a3ac400785551d860b84a9281a71d7200ec735830d1d82134475d93e10522081443388c713111556170924c834f0b8401d8e6b0886069a228d19d04950b966dc8ea6818300a41f783f701823ada0a6c29305fd0416168920c81832ef475d403b820a00ec7598d8d029a3a9c2328ebd01823aac0668a5b037f12d40d585510aaa0034b2f403b81823aac6d381bf00763b0a0dfc4651d7a0304755800f08ae0b945898eb88077118475b84651d7a030475584571d7200ec36a8ec1037e3aea0a6c14d133d08c659581d8829b05340608eab046206bc0d48ec11d5215bc75c86d5061108c60a682311d6611842e584511d8215bc0df45cb81823aac6d28eba88a308c475980c11d56369c00782e51d86115c1188eb308c23adc060803b1d550b9626982e5149505360608eab002e003c0a08451029a3afc22b84651d723af42e586d51d76173c1188eb308c23adc1f185d11d82185c2a68a57085622cc70982c9106517462328ebd0182115c75c8eab0daa3aec2e782311d6611840df45cf9d5606bc0d48814846308c408245cb81823aac3008d908463379423380c11d561b5475d84b5008a36340668ebf0c0208c40ec8eaf107a210441c8259132621f4484951b06063b0c030864f0e16386a2b3c17d1d5108c66c680c11d563afc36a8ebb07c612d402280cd0aaa3a9c1188ead04be379c761866720ee52746e991b31d6115560d585538aa20612118c017008e01ac0fd802907fa0304755800f1b665694ad58eb52bf650fca948141035a199c6ea8eb0820712d497041019d723abc1668045019a12c400b800f10f23b0c26984d91d763b0403183e70202202c484920d237e1fbc904842b160e15341a382311d7d04060d781b91d563a9c06081011cd6040ca74438985ea3b0c2698ebb09b23b041f3806303d6011406684b1002e003c6d88db5045a07ec1018ead1d620b2c1498c11101648345e6886524125124215842d0d1a2c1c2aa85530aae404475383891091110e22184d711ae3822221c207001e54920e9c00f09aa074c17082072a49074e26a8db31d66172c22185490ade159c75381d30fde205c126824b068e0bb409781b71d69172e066802707c20fbc1fb8eb71d7612cca4e915d1d623b0c38692368b1b098c75686672931162ea458eac840f081caff450b9cda3b02103d4991d5a00bc0718eab01ce3af401f80bf014e374c13180510fe6092ca4e8dcf1d6220441038dcc899307ac6e58eb0837b3ab405480a71d6606f438195e516fd06f67598ead017e02a46d9870b09d613a42fc84851d82120c0de8b7e88db00bc05f858d00a23aac13080e31d65115600b800f0a92154475383610281112e12d8b2b24ed10ce3328ec286cb3adc018825b07be00dc75d82d58ff2096c1668b2b2a3a11242a48eb70b963b042b78ea7046a3ad41ef8a3b03620e9475442359d4e06dc42341318c52193202bc02f05a22cac1c980511d5e1fbc0259223001e0b44a2483931d6253b4757401d8bf6383200dc01d1d662cac38c84cd001e1194227846308b639ac75c8ebf1d6e099402c83e302621fbc91188b323ae08d407282d51d5e006c758806928fa4ae402b8ea7013653d200dc0e5099a005c007928b26860d1c75381412572152400d842a85ab003c025866729da522c3818eb11d5a1a24a24423588c611940b0413196560bc417582ef1d6a3ac4757834f04b24a2c8eb87ef08ca22fa02bc04700922324735401d8262199475c86671d5e1194735864f08b63adc01883e3001e0974afa80571d4e1fbc02488b3003a006c216413188c604c4023804902b904c638c9369001e0074b1686868203153466a40fb807e44dc3808eb11d5a018416a802f23bd024e17080931d72092c327800f0cce3b0c6f7936b019a03569328ebc81270b84704408fa4461b2400782ed01263ac4345808f1d7219b4aa18ead28923acc125801f11ae258c75e4093897e024ca4e40978d720b1a049c8b30c9e19b458b8eb8811f22a44c440559152162c1f384bf116629fc216401d81ce218200dc06b1d7612ec6cf4017811e3ae402a8ea9002e130425d83091d81005e09880d51d82025c761844b01f6040400d8ea7012603ac00b82351d55005e00b813101aa3b0407d80c11cd60074081c8bd0ff2016200ec08f1d720354760810100aa3aa4a748308802f025c76181031d5e03547608017003a0d9475580c128de39ac12d8eb286cb04c404b8ec30896035476080fb0202006c753809301d608d60d58806812f0354760813101f6040402a8ea9011e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11341a38005017e00ec73580551d6a0d84757825d00b21fbc8eb84592bf2001405480a70caa3b0c3e18da280ab00140718eab006e3ae400b800f028211341a380bf007639ac01f81ad00aa3abc16c91c71d5a015c32786551d861c6c06a8eb70b52496475d87f32bca1f6a06ac64b0d0d015e00280bf007639ac16c91c71d5a038c75581ad007e4dac75b95c50b923ac202ac00501c63aac0d680371d7200ec73580e71d7a005c0078141089a0d1c05f803f040e193c9b584471d6e3aec6ca83eb0fde1fcc761889d1b42367201bc453000a00ec01b946102c100de002803b006e01547594037806e3b0c01d8e6b1d7e005c0078141068e001405f826500b21fd43fc889111ba015ca0083810183161c2c48cb680af112475b86652a3a21da01bc057006e3aca02bc03b000a01560718160806f00ec7358005017e09948cd8058800b00ec735803700ae3ae406a8ebd036a001426a84d71d823b0c0d781b91d563a9c0a58ebf0bf2203a002c0571d7200ec73580551d5e06d40028ea7036e3ad4007804d28b23ac412987ef23ae4d0a002c20501aa3af406080571d72013401b80551d5e0b3401d8e6b04b6005c0078141068e094c3f791d7251608dc11e8eb1000a193c034951d25da02f475d8eb705d6042c7614253807639ac01b8055046b3abc12d8b2b00b1081602b8eb9087e081475a81b501aa3af402b8eb9007639ac01b80551d5e096c59582351d4e06e4760855f1d7e01642248364846b152406a8ebd00ae3ae401d85650ade3afc47a8ec0840b06d402b8eb9036e06ec17241b581aa3af406080571d72013401b80551d5e0b3401d8e6b04b62cac00781b51d62081475b8031029a54443f780630016475c75d8237099e51641a78eb4840b015c2248eb8836b030401b80551d5e0b3401d8e6b165600fc030920d007639ac01b805508963aba0a6c03114a904060d58eaa81ab015c6cf40c180ae3ae430580d51d8200dc02a8eaf059a2cac01d8e6b04b6030411a8eb500ae3ae402684b909663b0c75d806b22c1035601b80551d5e0b34595803b1cd6096c06082351d6a015c75c804d001e12dc26284bd1d7a3b0c75d82f123f1030602b8eb9002e003c22681410ade1734760409f8caa006a02bc0571d7a00dc02a8eaf059a00ec735825b16560e4c00dc01b1d85015e214803700aa3abc166803b1cd6096c595800f12aa040425a8ec32aa2193c02b8eb100d20bac05e80491d4e027c4bd808e813f06dc0608eb480af0154757803b1cd600dc12d82cd096a2cacaa8864f12aa3b0c214810100ae3ad4178809f01823a9c99c806700d63aa475d81b507ce3b043e193c108961a244618470818336cc0dc8ec125fe1c5c38a87a2813f01547578061096a00ec7358037059a096c595808f807e46ba02bc0551d5e07d401d8e6b006e015475782cd04b62cac4288055069e3aba02ac05705de3b0c01b80551d7a1c3425c82e71d6201841768eb5059202b40258b2b007639ac00b800f011e3ab40fd809f01aa3ae40608ec103a6193c21f824702823a9c0db8ddc818300ec735803f002e06ec48488d50181035601d8e6b01aa193c0a6919b14a90536afd81fb009600ec7358017006200a475b84171ac90356386814d0409027e01d8e6b04ca00da02ac057006e00ec735826505ce3ac403082ed1d6a0bbc76182c9165600ec735844f08b63ae475b84c300620144a8887ef037606cc02a8ec106123aa2047c02f04c20a4caaa805080af012c01b803b1cd6003c04f8ebd23f23aec0478eb904ca015a047c09f0c15015e04f8ebd009600dc01d8e6b001e023c76084cb29da02f4758801b1d861a2c02b8ead29164b344da408f8976018c04f8ebd006e2cac01d8e6b00363b0c168808f0fbe5444327802f0b15023e01d8e6b03763ad404787ef00b1027e01b803b1cd6027c75c80d50c9e199c76182d10e1a05341328205965600ec7358a55000e00c4017895b1d6e3ab445d864b03f621f4112829105fd053638684b5007639ac59587ef0ff222cc46e825281ab027c75c803705ea00ec735800f29163ab4017826114aa1fdc43e8c2b04960e24a9240cd8596053204fc037165600ec735866d2a86074c7568ec1005e098425b80cd1d861c342aa809e819b19b400784d72a4900de01d8e6b1d6603341028ebd006e3abc170866d088500de01d8e6b04ba09c475680371d623acc06a884d23ae1fbc1028ebd007632747354037840a3af475980cd009a00ec735800f22b211bcae284cf0e163adc75d8031006d09c61028ebd1d66033402680d5007639ac00782710fde475c2ae954b1d623b0c26b915884e300ec735802f14a90816759844f019b03343948205255a3aba102ceb9019a116c75b83e300363b0c13784c314da534c0fa8ead13663ac2066c2051d72035401d8e6b001e3af406684b505723aec901920911b2172c7588069250a3abc2e7870b0e3613a4761946b05b609c4ae282571d59172e15c8ebb1d723af4102800f0b963abc170926f2a49172e06a803b1cd6480c45d91bf04ba213215cceb91d7a12d401d8e6b019a081406a800f00d64a1475782b90b9e172c75845cf85be0c3a2e5c2d30e3d172640884dba43a54ca237c2df14ed0ae6102800f00d64a147578ebd1d7200ec735871b05723b0a186c2df2ab50ae616d825d04e300ec73580cd0725) (q (ReplayFast.packedGroup 6 0xfe02a80931d6d00260038ea7000a02fc053803b1cd6092412791ad1d5a098475980e701c619b475e8eab1d72049c4af4003863a0d0a000c0071d4e000c080800300261fdc43e87ef1166488c0038ea703723b040d88ea9001600dc757800100a63acc002946100120d741b1803f1d72015c756808f1d62080c1cc9441012e2f52047c005017e512406686890e161c34a268ec280af0014a3080a70146028400b8db303f6015475b838d020500fe0029461000e3a9c0dc8ec103623aa401d8e6b1b66074c2d282288013001400180130fde488c0038ea703623aa400580371d5e00040298eb3014e003ca218eb1001246b4756400983de372a001c00b006e3abc00080071d4e001405f803b1cd600fc8ef8003005e47ac756834701f500060038ea7000a02fc053803b1cd6003c030805f012200040048eb11d5201441cc87ef102e4bbc0944037800e3a9c13780371d5a07b402b87ef23ae0d4c11b4057806e3ab401d8e6b005e09bc04f403780ae3acc137800b000e3a9c00280a7007639ac007808f006e06c40dc81ab1d523b04755946100261fbc8eb80d51d722554761886d0f860d1c1ed928b073d035600280071d4e06ac755946103723b040d88ea904de002c05480a3014200ec73580171b66169406a8eb7074a1c3421983de81ab0fbc01481eb22c608e42b6864f25d900de13780370009023e0038ea7000a02fc01d8e6b00c2017c0488eb11d52566c42a4057800e3a9c00280bf007639ac0718eab0356299a029c0071d4e00140718eab035600de05f803b011e39aa005c0071d4e001405f803b1cd600fc75a81b700a63acc0058eaf06b2471c01b8eac8017014c759800b1d6a00ec73591ab1d5a00bc00280071d4e039c75e81b7017e00fca948eb110221fcc6f14053801600ec735805304c2096c06a8ead03f63aba029c005017e00ec735803f000e3a9c75a81b700a6483490e89090fde015c757835904d9015e005803b1cd6015c0178ead01f707ec00280a70491015e0038ea71d6a06dc01d8e6b007e001405f91df00a7002c75a80071d4e018400080091d62014c75681fd01aa015c3f788171349035600280a7007639ac12d82491d5d015e00280bf0076014473540539d6a00ec7358009000e3a9c0db8005017e0d4402b400b9d6a002c0298eae813f001405f805080af04a48e4954c80a7014c0048001068e001c75381b7000a02fc01d8e6b2936496a029c347000e3a9c0db8005017e00ec735803f1212483441c91f300a6001c75381b7000a02fc01d8e6b007e005c0078ebd28c2039c7558eb323b2486c7548d9903a9014e0038ea7036e00ec735834700a6206c759405583f635da029c03b1cd6001c7538347093100de01b890923d61fbc001925a806f00140038ea7017e00ec735806100123ac409495c50cd23adc3fa92588017001c1168368800f001c09d800a800f001c0058005007639ac01b8eaf040e1e0c02b4037800a001c071800b0076015401b88b3000a001c0718eab01ce3af40058549017e00ec7358017096a2724a7484311d863aec32795b51d620b4c02981af0a15015e01b88b3000a001c0058549014e00ec7358db3040e46ac3278ead2a7a48cc2b581eb1d720dc4218405582c2159475c40378016001401d8e6b000e00dc75782070f061fbc05f80a30142005c6d9846d24b23ab475b91ab03f60d7c6bb40378fde00ec735825d0027001405f803b117d001e00580071d7215bc76085651d7e00ec7358eb3006e3abc12d8005017e112c41e88d900263af425b85f909ce13ac224946b0e1a3adc75d8ec3029a199416a40138016001c75c856f1d82159475f8eb3000a039475581af0bf608c2003ceb3006e3abc166803b1cd6096c005854900aa1fbc45991d7000e027c11c8013085d001e02b8ebf0016152402a87ef116653a475d8eb3006e3abc166803b1cd6001405f825b07263b0c3fc88dd23ae488c05380a3002e003c6d88db51d7a12d4988951308563adc32786570ca60f84003801307d208dc0de83471de607f4758834b069e211475a892510da49fc76095070aa9015e02a87ef006e3abc01d800b0a9200142b08ec100ae027c0a580e880ab00ec7358eb3046a00de0058005014e36cc09d80371d7215ac2b9919d104d00de005813b1d66001405f80a7007639ac01b87ef2a9a50fc75640379166002c09d8eb30a9200dc76084c100aa0b441658ec31b7a3ac202ac03b1cd63acc1329223000a029c00780551d6a015c327948b226e09442648eac80af1304459843080ab13044598005017e029c01d8e6b007e06ec484812d01f500de0058549000a029c01d80171b6615a42b88e6d233a518412884b51b75002e00280bf014e028c050803b1cd6005c0078db30282113401b8eb900aa3acc0058eaf06c20d9c1af8eb5059e099468c87ef0fee227422c887d05fa015c75681fb1aee3adc9b5864f2915015e14882cf068e001405480a7007639ac0078293027a3ac46e98203050e3aac1c181e70dba0efa005c0551d6600dc75c8017001e05042268347000a02fc054803b1cd600fc116825b059a015c32a809f1d8603a40f381e100b2112c3f791d708b208dc2f8800b0f861e049068eb52c1e06cc2b3405780aa3acc166803b1cd6096c01b8eb9002e003c0a0844d000a02fcaa84055806e3ae400b800f0282) (ReplayFast.packedGroup 6 0x15849b094208ac7158c67446898e9a1d1c3a98e168cf704540144569835215a2007c0e5001d0b760dd82dc87db1dc41f644c9a5261322114c783045106fe06881be821f034408746798ee629ba33bc4772c8119ce25c92968a971acc2a5466f80464caa0b6c63b02d9042e283810a8cdb12d498843618d8a52da129c36104a506be3e781ae8ccb0ac4ae142818c660a0232ec5932bdd131e263940e8cb7134c74946578a9a5432329c6b329c9182e02594ec8c131e945fd428d8fa20a322f6c77f0bd917de02e8ed08bd31dac46845d1808e46322e6c75920e9172e067921a8b9306cc92542998f220a622d4c765277d13be3b484ee8b1b16dc9c5458b864a2a0a040c0d7010115b606b959c8ad706ac0ec45698186591a2b3c24d04960d1c16491ea8acb012403381c522810b7616e92528abf1d2caf843298d8213e4194455d8fa62fda2aac46508c255aa285c5b7080a16249fd40cd823e033226bc5b51d3207b226ac5b70c11133617a84dd0e25023e310808f23aa29f2265c6bf2ba913268a28176897b16643f544ad8bd64d0224ec8d10f1a1ccca9144998a1e29ec07d4471ab4622f408143738a2e0dca236c2450419117e3ae94aa88b3105429f4455823a05821ecc5bb07b1114626e935a889b1d84ab2400f899a003a225c5970aed111e3b193de88871f4c5da44338a2e4bd2217c63f110a0c5a215c42b1b061b4c6c3442b8d9a1b3c6c043ef9b0a362c3658d8882cb2694927816487db1894369865a87d711ec3cf86af0d5a1d3c3db85aa87d317a498f43e7876201bc2df914905510f7e35786a905d61c1a1dfc9370e1d0e9636789d907da196a1cfc28504190c5e18b83a706750e6e0ba89e287270db41b782ed08a10e360e383dc85731b3c15c438986364252098c6b502610e1e1da8b8c87031fb48bf93dc86e3170478043658bce293a1acc5e70a3a4f0a1a5c93b123648c2184d2b3267d0bfe10b890d1102299217ec61f0e5e536c35542e780a61d3c91042e58b0e4532047c583011d0b5633a9302859f118c07442b9a34e1eba149c51708f656fc2a240518c52014c360813126da07f41588050851b1df42f086fb0f89075e0eb950b027e51ca145ca8f07522aca144c3b117290a1e1d883ab1719013602692ca800f12fc00342719d8e3f02137c2ed2639021606b8084845f1e4c117426da5c61f22129c1cb05da0f52086c72510760432128d29529d1093e1358d50847f250c399863c81f303e4936423d86361a445d6423ba77208840494239a0b6123477342378a4a148c8aa42358fa65042118c76523761d52114c5992561081e35b956c840b009c143828d05d656ba0f7c47b265d07b62c488d083d718dc02941d5804608920e9c6b904fa0b120dec4e10e1d06d635e93de835f1b943e3414d826e0c8c777413d8dd24c3a096d1bb0685049e09d8597022e091499f81270a3e11042bd41278052044c6b2411786360cca085c1e726b5041627c84ae8203356c6ab8d5f2726358207dc74b0ea60db2073c6210e1e53fc31e40db8fa200b4b1580bc81ab100c4d140cd8b264f62051c321022e4fda04fc3b10735026e1d8806f0b7e26ea04bc41f0a8d024e361864c81231614047c511080a16ec29b4057822e3b3a02ac6b904fa1aba029c47b266101463f280a701b645e4144403f95d616f42dc8d2e80771e7c01bc4a7095a036c3f2401b8d8a34ea00bc7510e920daa009c6cb0c4a21a2007c2f128f5002e067810480131274a03400787ca5172002c6ff0e0e134c357400180120d1c0058eaf000e3a9c0008005001e46ac7568df308bd003e01d80130002003c00240098076004c00080050012003e75980e905a2006a004c00b1d5e00040038ea7000a028c050803b1cd6005c6d98207006e3ad40048eb11be60b5c7568ec3235607ec33b835d007d002601b8eb500163abc00480071d4e00ec7358013000a02fc00b8203001e3aa4938802f1d5a0aaca874037800a039c75e800b1d5e00240038ea7007639ac000809d013202fc16e8dd11d8601443f7873f2ae1003ea4087d72881002e00480071d4e00ec73580131d56000404c8005017e029c0518017001e0b346cd82db05b20b4c7598ebd1d863ad4758835323fa46fc0058ea907325204a3b817f1d5a481c3eb823b0bfa0a2c3278ec107b61b9497f400b800e3a9c0028009007639ac05f8802801300ec7358387000200ec73580091d6a0b3c16e8eb30b1a3b0a004c001013a00ec7358009001637b2009c001013a001401d8e6b01c63acc16682cf1d5e3ad4009800904c2002c7564013800200140718eb3059e3ad41658eb105a23b0c1668eaf013a02640038ea7006e3ae400987ef1b7e152422a85571d7e08fc760403780020b3c75a82cb1d620b4476182cd1d5e027404c8005017e02a4050803b1cd6005c6d9867922860d741b1915b0a9234646df87ee8003001c7538005017e00ec7358001013600dc0299460806f000401d8055000a03a401b8d9e80ab000404d80071d4e001405f803b1cd6039c75e80539b5a00dc75c803b1cd612dc25c8ec11d8619e40e94037800e3a9c002803b096a518470a400b800a029c0fd824b0f0a028c050803b1cd6005c6d9835d1aee099475b80931d65000600280a3014200ec73580171b66002c01b8eaf000200241ae836304ca098c7598ead03f6))) (q (ReplayFast.packedGroup 6 0xb947958fd91f8e3e8c01c83e30a66103c45888af114a236496f84e71eea1214248856d1d990b9606981fb04960b249e295fb0e1a219446d887d06020a44922831b06da33cc67687810da633ea00ec1fb0002092c16495fb068e45749e2949d2b42119c22b846508c2053c0a28725003a0b9402285f91f0a3dec7c58f891ef23dfc25a80d30e1a01841f18865246e23547c185fb121117e602285f91faa3eac7cf8fb90986033c03081ad239d17e606884b5008a17e47d28fbf1f663e6c7de870d10ca0f8c03088d5246e24247db85fb8b4e20ca2fcc0d1035a076442088391086229448488dd0786018450c84eb0d9e3e8a172cfc91f9a3e047da8fa901a206b44328a9103b100762e0935b05ca00746cb8fcd1f023ea47ce870d01a201845058e0e803b00747dc42e59fa23e1c7ec8fcb1f763eb406881ad008a283c3868db68377331c2c28cb8821b170408685fb0f3904360dd8fd0800304340fd8681044e19ac18d86610eae011c000806510550a5e3b682e4800307ec3ab846108ca19ac34086612566089c000810d008e0a5c36284f704e227f418d882a89ef01ac34889e4852f0434123c1fb0d02089c335831b048e4acc33086830eae011cae982c300d220aa086c68103f6089c330866b0eae011c12480ad021a08c619e882a837717f47c3410d808e07ec2308681044e0924056823100021c5416480b72566199ca9491ad23561a0c3358457021a17043e6829710ed00760dd8f851faa3f447e48fc3098a1e9c00e42978d360a4402d846708ca056c14b81e3057a13dc2fc8fd90fc73eb43d3870d19f517e62fc860d198a334c2c28d7489ef13dc7e8429783d259542f9829711323ee214bc5c11ee612dc14b8fa91f4a3eb47d387e31f6122667ea8fd11ede3f0c7cf8f290f4e14cc1c58c8e8fc71e9c706429781a622747e68fd91eea1f8c7e3410d808e07ec2308681044e0924056810d046344e43f341878fa25222086c8990be607ec12482c9016e02b48d68681044e54a434d91ab00020cb495982910cce198433584650eae011c08688050eaa08c4b2a8677214a571c14b8ec51f4a3dac0c38f26852f228c44e8ecb1ede3e7c14b8f2891473cac7668f75052e3e8a44ec0d30e1a21948f388da913307ec0008249016e016c233810d03d2056a415c755100b149444e47158452147c8d143c183c6067a086c1fb049202ec05b80ad235a1a0411395290d3646ac00092b30522199c33086830cd6119c22b846508c2011c0ad887b03c627943a98401045204342f885a70f4a0af427b8fd11ee23f647d0871507163eb4069870d078113de899882b19b90af67dc8fa51f76219c7df410d8f9a3f5c27b8fbc800307ec3408227065a4acc330866b08ce115c2328461008e0524ad281451aca4fd443b952923560924a50875301fa46ec05b87e7028250642ba8001021a169c0cf410d857a4edcae340ef875630cc9538b24818b310c6738379167900ce5428aa906f22b3a000c0b70522069416196550f3e1b14a44861d113200044518a8680031c6400080c50066433c783849121a503168058ed309224032000c0011e9612447a4403381de00cc7878f131e223b840d4810c8067031401988049147228c44cc8991db5228e555837915b9226679684f78c1a13da348c3fd0d2109c6763827111323b2244ec523005122662488fce91231b140824885824a06acb0481b91fcd218643081288ad3437c81e90051e1218042b448818b0a16245ab487b829e21da259c4b5097212cc88c4879837e438a43bc1fb0682089a438cbf906b521b61bc8c4890d32c7c59283b5168d219e386884490cb12e438684ea90c7130c70e403d836e00f2430c5511c39215e13195b290ab18740e186148e671ccc1ef4853a53614147f5400f8fa2577430c800f0c29214631483de909f16ec2c285e8909b015426993a090972f741d78abe909316dc4c640e983ce03a2423c78f0f26328a422cd231ae635742c18d4484f71ae431b827b0d5520ee0df9008906720cc0d881ab036e3f7a419c833035206cc7be48339eda3da2416c82d1f1606a47ba482d836206ac7f44187830e1c62415ccd10b0611842a38cc28ff306c43fc9209262120a63368827a6f601d2411c06914250e5e0e383972ca91a3e243868e903b45e479193c29037547c9c68d50902b011cb09419d82220672409c51d0af120469fa919307ad203e57e85bd0b762b72405c63509021ac2403c4b914d10a5e01980c5052e201607781871025200e20993b68ff30184165920c88571e7c4fd43ef88560fba3f9c54d0a9e3ed23f6c7e509551fae3c085d72bb9083613d820c8fbf58343a793ce812f167c04b47db84f618dc10647478eb62b4a290c4e10e2503de2cc813b02b61d1c011852101ee08a49e347d9884204c20e0c77f0bba1f244de81c104d91f0e21f865c8f7b09dc35647af804a048a392c7870e491d1e09d812302b51cfe6268379168d1cce37a936e8e4b15ec391c0fb05da157a38dc0ad22fe1c6a38fd0090e1a40aa38ccab30e322b4238dc787237a0ab238cc3b515511c560d981b11f751c1628a853e8e0716d454f47019a9651fa370cb3f168e123c5a046df948216f461246dd93ce32ca028c42100a11b6e2e9855c8dab14742f395df0efe4d842bc46a58e9a15ea346d52f0b550cee474833a8ac3) (q (ReplayFast.packedGroup 6 0x43420b3c16502ce00f423081b32bf607ec9e2915d020254fc2a387cf0fa2092c0568001024a1d5c023846508ae43d4271886682cb05940b3803d03f606ccad0949d2bf64f148ae81012a7e1e7c12580a7000204943c0836704460b0c23085470f9e1f443d280b7015a0d1c3ab804702b6119422b81e909c605fc0cb88450e1a406c7aa85c921790596000803d03f606ccad0949d2bf64f148ae81012a7e1e7c12580a7024a1e041b3822305861f4405b815b08ae07a47a290a902fe065c07681652009059e01e81fb036657ec9e28101049600043d282c9068e059c22b90f7036e09c60948df9103d059e07684571ead00f60fd81b32b425274afd93c522ba0404a9f879f0496029c00081250f020d9c11182c308c2151c3e787d10f9a1e946b280b7015a0d1c3ab80470852138c402803d02ce476413881b7025203ac07693b900523cbc2d3840084e33d34807869f208e065c0f4416788c200040fd81b32b42527412593c52bf60d1c6b281010f4a45743c087cd2a7e1e7c3e887cf024a0d9c11185470586011c3ab80ad0852138c01e863b1032209446088ad04e243c47a690b107c603b401c8989081a43f424285a72b8e403c0bf81b102cd09c640f88a5000207ec0d9824b2bf60d1c08087a5059206dc1e1403d898618ec4228551007a0bec1f19311116a22e4456866904e204bc0db8f4085f7433c7a190a7036e03b4b1e8671103e435c45285a7078a400a01ec55109861c3420884651ea242dc87780ed007a0bec59c44118aa218ec1f19311116a22e4456866904e204bc0db84651e950406208857b020206ccafd81fb1aca000409284610d0a464c0fd915d293a57ec6b294a5278a03ec2a185fd87de3254249928f0da61b342c28d52882304040fd81b322ba5274afd824b1aca529431d82c901760d1c9e295a10002118423284570bf6447c8718f5921f6430488480d301da14cc01c81b7007a04a42598819115a09c420883e1090a120a2fdc5510bfa17ec87990db217644440db80d300c212d4b2f45fdac7a04bc0db8f4e8bf70f8c40c8821115a22f413894f71ec515ee0fd81b32bf6092c0568001024a1d5c2b6c0470ad9138e3c384e2820307ec0d9824b015a57ec00081250eae011c080856d8f0e115c271c57b2af61d4c1af410183f606cc8ae949d2bf63594a52863b068e4f14ad0800108c2083c116804f08ca115c34281010b82153c27191f08a9f45749e2949d225a43b48828f65219a448425a80d3036e03b4030856689c74f14a4e83ef09de1e344a78d4b0a9e15b426181b709c63d7c87290c901da01842b382fb0dc1138e261949d0e1a42bc7a390d900c203b401c83e30ace04a427185f9903222b4206456da1fe1c3486a454fa2361c3486f41018a9e0fbc277878d12ae216c2b691f102021c347af911b21fe44ac07681b70aae19c20c0d16d030104062a783ef09de1e344ab885b0ada1c3488d90ff22561e9c2ab81008adb437c86a90eb04ce1e9c2ab8b5c8a9f44b487691051eca433489880d301da12dc01e44e78eb61d7469c40c7818e034477444e5a1aa1544868440f87c601121afcef128b50d5e43c904283671a0443b875303f6089c959866700020494230820f1aca54a4b1082290fce06ca172c2e50aae153c87b42e5a1f2154488141b3862603140d982bd987e33441bc8b3883671d6c0d98357057a33d466187910c4625f4a6742bd86f22cdc5a08585229906ce6238c3d189616140b4c76d229904362a88828811705fcae34045808a130c905401d8f0a0d9a000c1fb08ca119c00095fb049602dc05d801d0be6022c0b4874d0f021e1c2f881b30d0a21ec0868f891fa618047eb41b383f6000412580bb003a02dcafd81690f021e1c045915d278a5274ad0846708ca11842f985f105c905a6045801d03f60004125915d278a5274afd95a108ce115c232846106ce088c11386c30c8a1a141af85f3017602dc0568347008e1c8c392836d0be20c8c8bf9413276e1e9420082bd0b4e0b0cae3817f081e13940b48f6f1eea219c7b8416983660f141c5889f104a05a2272cf9f1f46219c7d0440f9f5a3e647b580c1071631f21afc1fb000257ec9e2808b06ce089c342801d08ce115c23284612c060d7a1b3c31b06d90d7e0fd915d278a1f34a4e95a105cb0b9434394a506020fbc6688cfd0b863f6a180d41301810b967e88fd91f761f8c7eb408b83f6000412580ad2bf61d5c023814506ce0d7c0998d65277220aa00ec1fb0002092c05695fb0eae011c00e8d650c8a022c1b3835f10550b7666d8cd71676337466c81f719bd09c62998039081d022e00095fb03f600746b2868522ba5274a5293c52b4211940458fb91f4a0b947df408b83f600048ae949d2bf600746b2863b04960b241a395a108ce115c232846102b60c047d58fa91f5a3c9c7cc8fa71f62581c01c83e30a66103c45888ab115e229445988d905ba4b7c0818faf1ed609c427384e501161b3c1e14301800257ec0fd801d1aca1a148ae949d294a115c23283011f920b947e6430188ce0004afd81fb003a056c8ae949d1aca18ec1a3846508c20c047ea8fd11f863e7c79483e30a6600e420788b11156229445482dd25be3f4c7b78271000e169c7e74271890a15b42d3827086030074233815b000257ec0fd8d650d0a4574a4e94a50c760d1c23084b501a6) (ReplayFast.packedGroup 6 0x22e1a3814f0116034c068903f207a40ec0c094f6811712e40a781250e4a02ec05b80ad068e1b24020805f011605fc08d811d0446089c43f86c30d0a0b0c0cc82dd0e1a02c442294690bf902c67f291d31ff9022e25c834700be049402080472b8e018c2fb82dd121247ac38688d501d613ac2f9808b0be21e04a0983670245022e7f39029021e4072031c0f5283e00a4a09869b0f5d004601c875703f6011c33586810cc2089c19e8129000e121401e875708c2000401c814f08ce119422b864f0cd619840fd8681044e046c19e95c7011612e405881ab025603440238011068e06c2008c04100be018c40691eb117a0044216901909163b52031c05d00c63b5a02fc05f179d04ae01c81fb0d02089c19e86610cd61d5c07640b181623b94076c06b0eaa0ff440a40b18916121c771408b8116413483087550b4608e2045c1ab01163c54a968f1f1e3a1544095875501e2169476c408b83560174061808b221a441c26180b081170174246840f223a445c2d18754807b001c242845708ca119c01c814f000211843ab81fb007a19ac34086610cce089c08d833d2b8e022c89791111e421d5424685a3224d022e04580ed037e44542488f2481db44242488f168117414c2488eea807b001c242845708ca00e4233814f00020494020846103f65684afd949d04964f148ae8347015a1c8c392800b02d60554069910520ca44848669115096a018424891d101163c92005d12d223e418c874855103e2033c6928cd123e62f8441e811f04e1001e22b84650072119c0a78001024a11840fd8047000e002c0768347007a091c125915d0e461c94896911f20c643a42a881f1019e334465391f3233e20f4138c0c10ad5091e0fd86810cce089c896911f20c643a488884f70aa206ac06783e3224e12ec0c240ed80721d5c0fd8047049257ec056866b01d900f6003800b08ae00e4233814f00020494020846103f6011c1a3803d293a092c9e2915d015a02dc391816b01a605548829065224243340db84b500c247ac2e591d101d603c41c1817f02fa40aa0aac347036605542d39067037e448a0aac0d3024a20cc1238271096a407c82c80f102a909c602091eb241a03c48f9901f03e23fa2123c06100be400201ec347024a1d5c0fd864f0cd61a043308667044e0cf427b8129096620b40b580d3007a44a488c81bf20b905ae1ab90ec807b018c020880d23d622f40789547203d002ea4c82e10d06574a003c4570072119c0a7800108c207ec023800b0cd61a043418661044e001c0b592af067a1d5c0fd803d03630924056882a807b12e4327834709ee04a401e81b10862551c0818551221506c60d8901920260f9425c82dd1fee4064809870d01a648da0d8c4b90082017c0d880f1100e47ac118c0d1207905ae34092b32a520acc3328246807b22e4904866911b2476433982dc800f00e40fd800b0d02089c19e811b02264acc14886610d0619ac32786c908ae119402d8467029e000409284610eae011c003806908de54a41598665102a0d1c00e84f70d520f84a408bd50792182c258803d085a22e433491d9204607c47f1403d807a441a003c64f03f6001c094c0671055001e0b581290362001a094d0231ff6406c80a855109861d5421885a3116a08c481040078082017c0788271217a441c82a87550b46445c25f80071186231c8f9880d0252033c1a391ab21b909c6261812b0aa24434864875507c6168c2169125116a08c6460800682573874095416ba23a44ac8879025110a1544af580f12779002e364845708ca00e4233814f00020494020846103f65684afd949d04964f1405b80bb0e4a002c34292b3044e1afc089811b06ce1a6c395817d0f021f4c41985f102d608c488e90e72256418488790cb204a130c2a880cf0ff108c6020880704e105ae030805f1ffd002e0fd8001024a57ec9e28039288e053cad0846708ae092c3928723015a0d1ca4e86c908ca11843ab816b0f021f341b3836d102a2fcc19184010a7e169c091817f05f6049441980410602002c7fd901b1fc6130c8e9416b88ce00e4afd8001024a115c0fd824b0e4a1c8c05d80b7015a0d1c9e2949d2b4211940a784610d0e06cc11886170b4e29e441982fb0602002c811901b202a3f8c2a884c307c6033c0c2400b8082017c07891d9103220848f98825117a05ac1e284c30786002c82f43c5a17a0e2c87a43c38082130c2a8931100164132180d0dd21ca42b480390d30aa20e2c63842fba78a0494419804109720bec16e805f01e247642b3882101a222f481f903d29ee40ea16ed00510763f72118c6c9294a0fbc02085f105ba33fc0db823104e20bee403870d144509c687090eb037e4102118c301225506ce0929447008e100401480f50b61059e45e865682cb1db43b48cd2820302ac9fe83da81db1a043308231044d00f602090dd1e2a445c82a82d1097e06ac3fd403988ce115c00081fb0eae11840d995a12bf64f148ae824b015a0404a9f87d10f9e151c01e8165036e52743cf81250f020d9c11182c30f4a359431d82c9068e00e40768f531eb217ec26e84c7082212ec7ae40ed836e03b41384039849602ec053915d0a9e448488a8f650a1a0f8c0768039090a17e40944165a20a3d3c8798533220a0494023845709c643ec2a88cb6807b06cc0fd93c52b4200f40b2816708ae)))) (q (q (ReplayFast.packedGroup 6 0x155e00c8af68aa70064a31454f803235e22a5c01925ad13de00c93b889db0064b2b44eb80322792262c0192851130e00c8a74897f006477944bb8032478a1c4c019071112ce00c91ba89630064855429d80320a72153c019054d123600c8f36891700648bf4489803213b2243c0192a0511ce00c945888df006445b4447803215f2218c01922a902f600c80bc885b00648a04029803200a2214c019227110463b281b4881b170440943fd86460f2c9e643e584624e820eec5d7214a07742d741ef8d7a1b9423d81ef040e082c3a482e9035d091e37285d703e2091c930874b0f02194ca2190a4878b083ca6743c3a68a16ba0d1c01900fa50dcab5898123ee068a1aec799080a0d741ab4399823650da1c2c5bb080a142c1aec72f0e62265431e435787b240c21a6c62529c50a3e3e791450e8200ac076950503fa0d34147959105d21f1a1a6c0190f9e451401594c32a0a1d0c3a086bd0dca06bc2a582770e5612243e243078c5e519a180cc2311c90bee362807d058900b600c87cf005a4e1c90f42a18a220a82175c62f0de21ac2172c5890bd10b5600c922102f611ec1cc82d483ff09f40ff805485bb00640ba91650902351a16bd3ed1a910b2e165839924410b4626c92d085971adc23d80530d5a18bc97f42c9a7860aec3a7847b00a655bc2d742718efe088a130c019100a0e1401442478bae1d3c3a485ab0d4207c211cc7550463006433a40458caa0112111c0190bae533400781f083e7079ca3441f18bae514a0dfc6f12a4106e660581bc8367175c3e8861883631ae43d1419d8bce15e20b8c1710339066631786f10d561e7ca9041858d8212ba0c0c0192399002e00c807d01da0c1418394370346002c2788473003505ae07185ce82cf1cb439a94b082ab144422f412b8ea61a92081c12102064eba094d2d503e5043e288855a821b0eacac641038ea61512078c2e51f7903b603e86c5058d02d63e89072813b1f4c058404b82424f542a2404984b239ea00cc9b70032285c04e8a21009601244d68a2906f227ac1b4855f297e55642d483b30f02281451788d3226a46142c289fe803300643408a29135a02d41139495140103aeb0f869a813b02743418a16813b28a44d6809d016b02d41bd89d2816b45ac50095590f02234a058c6bf296d02763428a11135a02745148019041e089c11286bf016202d450687d3276102d6a18891112ae012c024951f06f2161c4f58a050abe52fc2d440b3880645e2058c0190d0a089435f82270e4e52da04eca290092012c05883b306d202744f540b18c9e02c44f589b7297e0124025855f06d21b2451480b5016655642d487bf140a28bc38489470d66161c2c28a0d088e27fa058ca29013b0de44d64099a1263ed41a78f92811b081c3a793c281170984746408985ca3eea03ac75b1fdd018e1d483ab152d018635486af05d655f202fc2e90d11011ea4e960e80831a3c38740398f0200e201ec3d3033500e60bb8011879606ba006c5972cb9002e033834c800f173424940018eae07ec0238461000200e4233805b08ca115c00382c901320274a45943f0c9e19ac34086830cc2199c1a392b3044e046c19e800d0252002c03282b70562571c2be848507c21a44008803d0aa23844216403d807a438c16b90a8807b0b2c16890c0802302740468011007a437c16590be802322e4904866911b2476438f84e88017011c0fd87570072115c00382c9291650fc33586610cce1a04113833d000204a4233805b08ca1a0c00692b305220d1c327809d0132053c230800b0022010489091151e4a209c01e4041808203c48ec88611032442478b87fd00e9010680f9017021a3b72008c09d01320b5c168804100be01842a8801080c340142378ff680bf03c48ec8861103247cc3fe883d0ad211bc77e80752169010602091d9104247cc45e883d007a15a423790be808340242378ffc807b040caa3910a8023218c097400d868e193c04e80990eae07ec094803d05ae0b44008846f21ba43940069006807b409c896800d223d00468648ffb217a003607888608017001c164948b287e07ec3408227008e13da003c03903f6002c9e28661235a0d741b180070b821d5c02380ed025216ba005c001024a07ec005949d2a521a0400e8226801700e400081250eae07ec023800b0cd61a043308227067a00740d8400b88ae000409280070b82580c0dc84650072119c0a7846103f6011cad095fb049645741a380ad016e018c53c800b096e00442ab800d025e034c0688821207e059c81d40118022034c1184011896e06e4020805f203e0b747f08ff70e1a01846db400b8372002c18084c50022415485e90f5019e04aa008c4c50372155c006812f0112033c41091f320be22f41e1400788ae119401c8467029e0004092846103f6011c0038485007a0044ad095fb293a092c9e280ad016e1c9404580b100c629e418080cf20be40dc8228fe3071631c42a8905480c7018c0cc811b0446089c36182c2816302c41a3804101d60554261810f00be4324872902323a605fc0314155868e447485e90dd21ea04ac25f91170b4e406c96f92d323b104ae030804100be474c2e5901b02fe0e0ca0f410f89861544006d65f001a0612075d05f209a415426183e30aa502c60d581b72089022e0928723015a053c04581ab036e20cc0d985a72091) (q (ReplayFast.packedGroup 6 0x53f411d454f9a6a153a25dc4bb1179283662885b718b9282e17d8b9d1301281650283b107522aea502cb8b07562a52500d14d12261cc4a5e49ff95520ec45be428985122b124fecb9307622b0a4f5c62313d527ee61983ab155127e6aec8c7093e3336465f86eb199912c6b2684b093d71444a5d93a493cb2e441d88ac093c72afc1d88b8e93b72b441d88ba093a72e6c1d88aca939327041ab95da938331b41d58abe937f31e41d58aca936f1e0c3a889b709651ff63fd84830172507c3fe43978ea60e5c85243f387e6109a20ac41527a121864308cc0937718c48284101815a04024dbc4410cf926d6920851d0ad526ce69585b915cd0f161e28d10935b31542db8c6493531374a0441c18fa216540e049a5996e563456149a18b7a2b0a20ac4150c0210a4a38498b931616e44f8499f96320e9c5974999961e0eb4581499595fe2f9a4c9caa717bd26360bb81889313262455c83b1171126261d483ab152525ee63a83ab158d25be31884390826148cad449698efa173a3f1c7e316a216dc5a44963982e16d4601492d823e535a081c121020622ae455854489e713cc96c486d90da2d0a279c4f3125a24da472c8e50b6a16f457948e59a5216e4572481391ca5944409495f92be2a742dd8a9a92bf16f42df8bf091ff23fc57385bb15b123fe2de85bf1a09227644e88fe92bb0424a32495b8b121614606495598ca16e45584937a66a4ea4933492f98b2161462f492d8a0e10fc99a85dd24ce165496d8576922b2f9c1d78ac892030584079815e8e2b1c5456348ff9a0e16fc574457b8c020d0222cc59f0a82167c22c857a91f705449fa417982f223ec2d78753053d23ee0bc85b091eb334c2c28cc4888f0c7422393f4827304e414f960291e722c458e419b879e066a456c76b115923a60488cca91cb594457248a5914a2b1a46ec7911a8616246b848db9a7e16246b648d991022a1246bcac911ab0ec45cc48d3863a2f0a467c51d284216ac9b089850aed2326a0f8340918f0d04462c4150965230e62085b70b6a313a460ccdf0b6a331245fc18b0b6a2ee245ec4b3067d06062598181068122ee61983a916f922be45785b90b7e314a45cc8b915da16ec56f48b98b7a16fc68548b7955216f461e452d8a5a315c2dc8aac909321245a585b9150d0e3618e916b116a0e348b848b5863a45ac9cb839c9167047ca6348b186f22c92457caab0b6e2aba419c833189e16fc55648338b7a16ec555482d906616f441646f395c61bcc6934885910a59645a848ad8eda1dbc630468d8e921a32455c21f0851146e28d843091531feca0048a78d8a57521cbc5d7072e5772452c3b1172d228e3b086c125b9227e0b785d704d922762de85bb15b5226639a8536910b16f42da8a8a91030ec4581433b875e0cea296c5bd0a5919c63b29423023619c243fc37717c91a363a785d70d1a07c243dc08303492096a4e882490f301ec2554877874e2c92349c693153a16e45ff486b8f261e4463c48678ea20e4a225c13b089521961e886ef2951218e1d796428e3f04cc088871e90c31614667485b86462f0a329d351130a194a406c80d1a1a16ec6944843908634b42db8d06908716d44354841800a529241dc1510c2920e6a0e8b650f5520ce5a485bf151120b62dd8a86905705142af482981ea45c2413c62b0c5a1802412c24b05c20b02411c0a7017614323e3c8810f8d20863b086291ac5207ea4e915d0d5504fe09f839290331664b1f45038496457443f43c9826e0f241b441bb82224682060c0c1037513c628184f1017907a605480b903d120563c083d30bc61f22409c5bb15ad20362da85b71a051cbe2cf94010e5e504a403c5110b8616d45bb94252756041c51c428b85160eac1d88b86900b009c11247058f261c123fed5c109a21fea1f4c51d07d1082e10586ac8ff7145cadf47f98e9e16aa3f1c5b50b762d2a3eec3d307a213d2284c7630a2e1d5227ac4f50a1202f23e3cb4f0b0e2d423d7c13706d11e761e880bc8eaf0f1c1e480bc8e8317c40e485b08e37089c16047038a2e1c6a349c5bd0e0511560f18454885b0a340c3842c801f177400746538ba61a4a300c119005110b62d087d10ca610b4300472f882a15ea393c327289d003e3e8800e8e3f05cc3ee46fb8dfa1bec05e471b8ec64ba238ac3af17c91c263c792108e0b1e4464c4317841e041c18b433b8a22042419d85388de72b8c2de8af08dc30c6c8c98447888e0cfa352c51f0ad51a8624080548d231b340de4671864219c2347c58f0e091a262e988128cf71f4c27f861c8ceb11ac9a8467389021aa2338c1e3034a56b40da940701064af44ef466b8d7a52da334c11f2a0119963ea94b68cc709a417e46578de61bd405e46538bc6596a305c90b123e4d3a300c9db0179003e00787c48bfb1df425187548bf7047c9eb45f99c2e0b0a2fbc32307962ea2266c4cd2ad5061e1e8818683b705840ae81db028117ce16082c501b20c3a00cc0191045138e00c84e28b9f006441545c980322012007c019001d0d7e00c835e8b53006438a457d803246322bdc0190cf515e600c871a870300641c041278032049a096c019025908de00c82368477006411d40f9803203e2251c019094515ae00c8b7883af00640eb423d803208f206dc01901b504f600c813c8ad300648fc45678032198a156c0190559) (ReplayFast.packedGroup 6 0x1dfc14793bb0bda23bc0cd802b078a130c278950502e207f451440038122147400185d30b2e4d444c2920103ca028c30c9241001e11ac25884450f221d6435d8949124a0de439f8aef167d1aee49989db11ae07dc46c461983c6046c004c1a50b2e4d442e98009191512c6048800303ca12c42cb87d30ba6233c9a885d3130a18649cf93f48a3718943699230888b24b45e540a383ca2974051418b86f22cd2051c1e50146062c00180910f221d642228bcb12860de448780c5166e463c59a444583c6593ca42844489e700cc8b580ee8147079452e851b06f2031459a80a303ca062c1bc8b370122000c8c7890b1a96247c2cb93510ba6147492084f308d62a041048a210d962cfa28dc1e5013a000a051c1e50236028c04880030b2e0794b2781e3137a111608d876f0e7e0de443680c51a224fd48bd820f241d0dde2e084dd05ed062e0c5800301221a3c2019189125a108c1bb8f3310fe2a642df87468317000c048868f080611148c4892d0ec62fbc0c584230e290a2670c8bea83170ddcad68beb0cea5032001c51b00061fc435d818b0d2e0244001828906ee03344e4840308461d1c5f249c98b02504a144c28b124e0a242c4918513c924c63b785928fe3162452b46bb8d7607940c5809100061e443b787590d2e27241bc8a5d0fe2188c3a391131286083c19f8313126214a459b49c98b02047c42b93e508061d1c06246bb83ca062c00186bb06f2235659b88d38b122cea35dc033230a03ba0c5c0030316162428dc3791675062e048918914ad000e04887910ede062c28d89c90d2e079450388d10ec21dbc14589e50f1a4ff418e895112ae253c4708921123a352c46983430006041c08986bb0a7213dc77f88d491a70a2c18e93fd0ec245c428e817b086213dc2b5905111a5281e0f280cd0121272628d80910f221dbc0bb91890b270de4520450b91a2142c65285b71971146e0c581e510ae164c34b876f0eb21e3428d8950900342e45f145938316079429ec2211a21142e3ac892b03da16ec65443c5900211bcb0d80bc83171dbc1e28697142e0f14048818b018a1dbc3c68951229a083c285916b1391142e2c9853c878b062c3b780c50f1a254448683c48317281c3b78bb910fe062c2858f32940f02443b791890d2e281c50bc79111a1281e04891890ede1c544d1898d8806281a041c1e30236067ca2280828733078c1cc453d8eb2047c50b898c80074ff40018107022614f427b90c492d3189c4b44a618d820cfc3a88321063e193420d8028891b34c42464a55ac9a047c527c4190966508a4f5c6c10b421a04210832909f20414a8e922708d1256e4ad8bfd0b0e2ffa413c40327f102463c8876f0eb202444f5882703ca19a41bc82bd00662cdc2de85850f1a23444a8851b11012356527879114aa563449988812472235252ec22129fa501419f84170965296e1cb875494ab330465e9239166d209e062882703ca02443b7875914aa295e1bc8b3694ab295c4d2c791121a2954a678511041e26948b589f894af25443c68585057929563118791121a2514a67831320d528e6a8e8468904f079433489ea8a372384a7e8221280a45ac19f834508060c8418f8107005214f420d8ac12bb6590c6524425884a209c20c851b0a8927ae04881e50ede0de44f588b30dbe03043c689511472255c48e895111c2295415e49eb9166030436f82bd0f1a253c4a887910eb203144f58b3694ab53f41108a5527ee1d441908a5694ab041ca328a54949f2a145669239159126363118791121a2514a8c850f29f5024604881e303ca046c0cf94450b42056a041c11b03c6067c0d285a101460564041832909f2169c9ad409186f22cec1bc83730f221dbc04881ed166d02463b7837301821e344a888e106f21e4459b8091149e0af437581071319293e0bb8a40931b028c13f40918ede0dcc060878d12a224844868091018a533c4c6820f1a222052048c76f06e603043c689510122293c664409186e60de459b87990ede03043c6895111c2253c1bb87910eb203144f58090814753f411080a327ee1d4452bc31f090e024a52ac68519822cdc34092391979293e65383d9196d040e218810290af088421188569497003c9fe81c08243012c0904a43841e0884a678c4294832cec59b8b03164a0ea40f64a3d81da05ac17d404b8096593420e84ba821b2a14592810d166d28ee64084e1190d28e63c88759150a2cec9508b02946b10742594a2fa35a54a434d4a29aad612fc00d4121a72204849a54987930e594c1098b7281232f845ee809117bd133626680ec944734142db8d2a91a70a2c46b88d313b519ae3e7866a944333b467d88d3227928663e780b0942f0c4c19f4a138f2220cc495498da29a188c4d1820f0806282a431c7cf0995209e9e78f35104e563a42bd509047520564c689268ce31d7c43144b1a32a19c222ac59d08a9003e3bf800e870b16241c242ff875a0bfa081c4b102050e5e3a683968207593408145dfa9961cba006c5df001900be01788568dcf1e445f4466f804a19ba273c7d110290e563ac84e680bf0e5402f44198a3210622abc5b52449135e2c484d6824f1e0c093423f8eb608fa219c78f0dcd027e2df809e83db16d40f6423d8eca08f21fac0650aad09463b18432806300c412840cf819e0fd2508c6b92c51283e18d93c68477))) (q (ReplayFast.packedGroup 6 0x974834454ba5923a743458e908a5b421ca7c908a8a533a0c74444d38ea21002252c26b1761125683c8712869b1bac288875d0ef60c641a6434b869606f2247c7870b2e04ec34444198b2a194a208c78104450e6627b848b13950a3631286d3091e153432c41dd83ba32ea0f8d41b0ca5036e273878129a2219406d41dd8b0a33220bec4e70f020a342eb81f10786134c24181dd004a05f2146c3cb0fd509c63c081f08413268465b41f3921a2484a8c8eed0411061e273828d030e0a740f980bc84775144251854a825b1dac3b488da82171dac3b68cca82072bbc247846b1ec1028e3b6858711a1020e43b8b0e8007000c62380a304e21b0408180830842041420c85d302161f9421081e5025a044c11d427180060e6420c81e50106104405181030eb221b452e89ff142624e4138873f0d9a1c445be82f9163d09c62cb82708833020c08180a303ca14f430c43e989f24aa21ccc6850145020e20880a30206000c0f28399010620cc4f5819b10650e6620887910006020c64b839913fe1b6a1ccc1e514ba028a041c1e50146020c08142f3823e4f8a051c10303ca028c20c80030cd222dc30c81e3023606942cb8a4b0732593c3eb8c5b0ba64d4428e83e907ae185c4c284950ad248040138d11049a1bfc15882b705e5106600181030146079433488b70006040c05181e50cd21d940f1811b034a106462f8c59125e1db42dd955d0f1a31540da894f094a319c6a58c690ac65072252d469094a4b7220cc1e50206325c33f4195987616fc55440a38006310c0f284110006028c889820f0e8e1d643c8894b0c460cfc1898c3d10fe14a43c587e08147040c0ca859703ca1d942088003083214b452589ff13f6028c9fe831d27ea111c4368c4d163e044c35281f7188910660818003083218644ff44198c46165c3b28c3d13de30ec20c84051216352c48f864113f60c749fa8447022610dc3528c4517865784626464183c6046c68881a5041e01b433a8640832b03140ca81e5192e10443c880030d761b6e4688c3d0b0a30fa35dcc970206000c3ac852d187a30fc4d289d4832b000c621800303ca325c20881030f221d640ca8949122210620cac67f13f630f49fa8c3f1876041c0ca467f83c6046c688819f041e5114523914c8a5b0e640b688ba883330ec8c78c3c8823040c33481e48207000c081867f08221b0420c852d117e046c6889423195e08dc3a884b3083611dc9db844f08011066212827e8823040c00186bb0832104436d44198cfe000c20c88a30d7b16d462044198d7619fc0818003019a047c64b841914aa25544c5914d09664e8a35dc67f0206000c45f8bb90b7247fc554467f8206000c0f286bb084a1b6c35e810303ca1aec0cd80030fe21b043c8875918822df44a484d711a221bc20187310ed6117c62281070c4e19fc9fa864d163e21b4619820f05f23c3235dc0030f221d6438a86bb1286243c06294cf00062df41098b1e8d7b1af4451c00318791c560018c410006040c0f286bd0e2a30f42c48c4310ff1e4488988d1041e1cc41a2810708bd1c5661e8c410b1227bc621871513f645ac9fa820f1486041c50047159a22508c107821b0ea61d4414b8181057a104c21b95a88d7b079420881028d771c544ff410380061aec35e88c3115e532c08e866f1a62040c5dc85b71e651af600186bd0db61aec43f879111a21dac0018681188921fe35d800303ca1fc63f889ff279627ea3f8c53d0e291b6e620858918791af645981e48d77000c35d88c3115e462408e8a0d0eda50049fc85810806268c4d646bb80061fc400186db0d7621fc35e8c4290ff1fc48c289fa8fe3310461d8c43070a30f235dc0030d751c560bb88ba8d7730ec35d8c428db7000c6208c3b18862f241c28c3d0d762aa41d786bd931a1d1a35dcc41070a0dcc61e4593936616d42de8af4884b3cd408f84248963288c2dd85b51a1d11161da89d88823047c04b438d80ca028405681e1861e0b0a0cec51d0efe06720c2c59f084619343a78542821b18f4048c7390a75000e0018a4c801f16141ab40098a22155a001c0910f221d640f280cd021a002400189310b2e0de459b89b1160600cc458800f0b7a0c64a4b83b50e7d000e004800303c2043404881e5019a1e443ac93fd082211144518379006621b439f93f522d60e3459b85bd11021b340898431014e531420d87e509ba0612222c7910ede1112208c1e5001204340488003019a1e443b78411088b0de40198b3b166e22040f641e18122000c0f2800903c2111427c800d0961111600181e10122165c004810d03ca03343b293fd063a1044007837927ea45ac089820f136a00cc0628b370d7616f488941e1821a02440f280cd0f221dbc2c981e5063a00240868091019a1dbc1bc833f041e00cc0628b3716762204add4009821a0794048811b03c2078c00441e183ca043404880cd0f221dbc0bb8592821b000c0f2810d033753f40f0412d84421b141a1812d0ea23062096c22129fa04b2086c1e50122000c086819b09f2003422284b19e064d6446444458d8a4ff44018446878b1f541b0410d8122000c0f2819b019a1dbc1bc8b3711a603143c8878d229a2544107916b0219066e08d8caf033607861108a6083370e648c4876f06f203146888b3b166e083c2c4914c82e307843eb40a38b2e1b6a015c07d0d7a) (q (ReplayFast.packedGroup 6 0x228a284d4cb0c4e28d4284457b8cfa112422994128027004c50c857a80a3014449b8b6b16ce2c8c5988b5b16aa189418c85110eba454214cc67709660a62300c75b12562464522424d849a57ecb0845af930634e22bdc01314ba1a1a254c47b244216bc3a787b7040d0e5e24484a8869b23143f34299867e086c2bd405180a2318c3bb8c6a80a31de43bd8d54802701443a980130cee517c2594013802601443a6834d00060a64256897d06421d4ca9a811f13890a661cb834d0006004c14c434d872e0a2c00980510ea60c84a9a806b14a20c7c30089c880270d3410788a50d0a000c0098b44914b0d3402883210ea258b435a8a17090210c21a6c39700a222945308345020e0d32530c75328be297e51a811f27f12296190831f0ea21d343a9876511490e5e1cb8050939735646b785831a8106ce3c9879102ce3222028c1b30a16014452f89cb12fb0e546738b4518fa330c3c9897c93970a2c00181ef1395297e34380518a1606cc0288340869b000c49b8cdd189633bc6688c7d19860d3467a48ad94ae33d2028c10700a200fc1458cdd19a231f4661875d29921baa028c00300a222b41458ad5018223443c9816718dd142e08f834083670d042d081b30a16088a4ead4cd036627549a6823721490d2e5c28bbf17760d2c5d34a5785f21b2c38889391276248448d824f247230e252ac395000624dc6618a4719ce25f64be8b9e94a3272c047401399f22e7c6778c7d002633d2521ca43159d1cd63c688d112a21e4c39a88e10a6e2ca24becc4b19de334463e83190ef218844be9600949b1f1c5af8b5b0b062d52525cb6116b62cc45a68b550a221e4c3cb4a4780062d12522c003189633bc67c923919e9290e6618b9f18fa32cc67c875d05f21e4c1f34a4185f208cc0378ef48433075410c434b8d9618941a5401385f2004a0dcc1b909a928e669784051a250f3e1e7966087ab1bc435c8672830f533413881870de205f20dfcacf075631f205ac7d10de258840df80b504ee0f52500c51d273526ce36293fd0d36153cb30827509124eda4bbc5b519b9231e52f8a511066055245ac79318f91fee451862119dd17764d985dc8ddf32bc2f38260854f1f3c9fa831d0bae20ec37783cd054d1bbe45a86ef0f95120eadf848312ee02e4a0f85ac8b231d243a58a010ff5150e2c88515118e150a2a0c5910a8114b62968d1e9187230c6594a2391de00a2047cce719de32cc6688cdd011e330a510cd551a7a160c6b54a178d5e1aa437c9474853320c414c45dd8fa217724c4c3951311227e9c4817507460ffc13c85ce8bc71d4c3a6889e87ab178c1ea49378f261e4464f429999f2339c14c8cee8bbb24dc99a85dd01724b923d8c7490f621aa2509c7cf2821227e3e8889f214926266738989198528362098980940f1d9451a8d3293c7047c8c949df827a1aaa1ecc9e507b2278a477c5c911dd20ee41d89de8ff74774a1585ac8ce7096c03482310ce600a2300c7fb0c0128164f2858513f9280617882e90d55262ea65898a93b713641ef470f8f2631cc6368c75070a31ba0f9c70f09ba07ca4ecca39094d27561cb81b304460d0c285c74b269a4292188c50b12a109be31786f10efa0c440cc86ab04de30b24e5c8ad15aa1d644e5879312562544060878c939731dc6378c7118da31d40478c72939323149fc49c18b221b524decc730b6a31ba4dac5d713ba09824d9c6b725b926b636495ae934b0b243dd929293430c643ba875b0f364854a78889b0b82143c5d7953885cf09a40b182e6919323245cf498b8462142214cccf505322e7a048c405012229f24c4ccef196625e62028fee92ab16ec3cb4933a72e0f72498d0cf0a663d021eec39d07ba0e740e383a2917f576c45f897a8e0f1c1c5cf492f88b6187234cc6370d31039607292b88d3308c434c806904b524b61fd916922b51c56a7785c90b591c1e1d48c7c8ba7174c8c546a3886e15da252cd41094a3232269c75309a5081631a82050b2502a605380a90e0d1a6637f82310d461a6405687149253103c62549258f1e24a214fc29f2cb923be240840091bb24cc6be8bf51b15236e7808cee827310dc09c443587ee10d41ef48d7abb616144fc48d3ac4e0b02452c1310d6a12fc030454186821d4c2a0435d914a278c1ae89e4919f1b3c67748c987622b3a461c4051985105621484148d1743f4858868b220922fe1ae89c090ff0c74259820510fd228e3ad89788ff712043fd487f8ea2164c25948778f1e2372143c2870d4920ce5228a5114d6160c52f44cf899e1ac23f8c80b25fe0982398ce8f06bd1c5631a825b22d21c1a2c9c479266114b62028d44850f1bcc8a68592830322f410d818080c7018c1438abc8a5314b429446a58d4a2342371c76f03d91b6e371826304ba41b22bfc6db0afd1b8e73f82551d151b6e0a385748d770b84a9e46a5940a45344c443078dc60c1a344c21307cd19fea9492bb294915ee259857a8433570c12d41a7834e0862002c0050d55096e35586ad00d608c2045c08b2ac23a0412d908081174234045906e8ceb1efc3c4454ba2c61d542be862b044914b612c825d0a9514a629482650a59196632c825904ba3a6a32cce8d04ca4232207c40f06a60d3c7dd440fa866425a16dc655081d0b4e16982db05b242ca320c76527fa0c742e7461985563c122b4c26504c6) (ReplayFast.packedGroup 6 0x1d94009831d27fa087c4b48a2f061602d2028c01327fa01d411b831d0eca1ad4314875500a24a4c23d87b080a3004c03a821f0d6a0144102811327e901460098075043e4ff44da86b50eca0c7411b86290eaa09b4110808704de25a451783cf0616014402b93f52616044c33983591c4624a40a98151059d015e18580571499014603a82210026087c9fe89b50d6a1d9418e82370c521d541378a2f079e0144985811309d619cc24383591c4623bc02d845322660c2c2078659163d09be1ce87bf294909b6aea82e50f662772102c6e50ce507060e08cf883b718bc378865f236d071e23a80bc832f044c01441598c16533a05ac057168901d68b5801280af2b3c6598cef19f2312c5208b9e80a34fd4009c057097a014402b80130bce1c849b18477265a19ac14c84310d0d015e00980510cd6015c08d8caf00ea071ca1b8a3d043625bc01440758026046c03a934b0d02015a03ac01300a2015c19f811b195e25bc259405780260144335805700fa502c9ae811b286e28f410d802908ee283202bc013023632bc02b8051053201d45278a5480eb004c028864b00ea508c08d8caf064212cc0ed847708ae134a03ac6c1023632bc2318803097501868b1863880af0144009876525264d741f5820500c2570c45e405180a24d8c02b89850b32578202bc01300a2179c390851d0efe046c3b2829922c61bba028c01300a201d405a805704de023c08d8d7b038e050465782a11956056410d85c90052128c21c81db08c2000420091b708fa1bf405e41598026046c6bd8051038e05041508cab143201d405a805704de023c657833f0ea61d4418f826d061e0b8c16f850b2912261422b879f0b6205640cb82c484db1df43b282c10f3e09b42f580bd0dfa522401484392c290b06160834b087200a2285c7510ea61df43b286bb253246da1a5d5292b2246da150c01300a2286403a80b500ae09bc047877d0006342408d8d7b038e050465787650b021174229846705420a6410d85c90052128c200846b08fa055c0e884c30dfa19f4b0a952905c252243e6879f0b820b0c302806d120633e4465858d19650a666888012811f000c047426f8026046c3b287d103c6178c0d292f7067d071e08d8caf04dd015e0288013023632bc688826f0eca086c02b40b5802614f4028407586e6004a02bc6b905ca1e8a028c50b00ae071c02880031a12339c383893700ea2712028c50b00ae071c610868100063424383805100060a6467a8cef14ae33e202bc013023635ec02b8141195e1d94509834b0a8232ac1ac86870c5e02d48db845703b515061a5876514261a1c3be862f0de202d44c1450b8026046c0f19469280e06921a5c34b0025015e0b9805686b31be437b80bc8697046c657806085cb09843db8672854334246978d671ade353451c82a080c31d9435a862909761e8c24085230f62018214ccbc506962f02137c025030101d6383807519e9071e090801280eb1dec5cf401380261dfc03a87cf0bce1f2413681c7284101d603a80130a3a1b542b0822884af14543f341c185f22e7a05ac6f12a5258841374075816a06fc0e080130eca01d42ee819b04ae339c63e8b450f260d643004257938200fa03ac2e5016a32cc56785bf19de31f43c981bf0026339c4c480750a2a100c3f340b590da000c0098359053202d400982e513821c3c34b825706f227ea12bc7591286243c1bc8c4318763104622943109c2095a172ca5d03810a6605a8013163e2cec5928a850b721e4c1d589b10a02142c60e833d0a8507060e0800319f207040018b4519de22b45cf41c1838233e40098359038202d45a2830b051620c463e8cef19ba2e7c6258cb30f2608cc17c84e128121d6c71a867f19cd070605a828b00260a644e0835915aa07043c98896838315040e08379187a31141728c408a831d644a1890f06f203145be960118890a6605a801313820a2c46282988a031dbc46a88d085332c7c59b86e31675070628a87650c5258b4503939b02620cf42a040b58382004e4be8a19016a06fc009425784be5022009c0b5114a095c00982990af631f449b8395007e33d46618ce718961404668457b807e18bc378820718fa1e4c1a4ccc319ce33746598cd10a22160c3cb42998d02004a12bc0b5037e25f405a88a52996095c14c883084af004c3be897d016a15ec12b94cb0a2e1d9467a9113041e5424a9a846b09463c641a4833f04d21b2425984390cee585461688d284af215c06240b5800602d445780c1016a004c3be897d0d721bc431786ab2a5219f422984570d022adc457820715aa22fc43689c9192e23dc46887931c7239846d58a3b04ae0d5c59349c99392319461a8c5f0f26028a4e4c7590ede1e344a989c90f2623424e4cc911906250c2708e60816b25f400980b5000522be4be80130af6000a424c8af06f221222bdc77d0c5e1ae437886ab2a5215ea4e2c395126e2dac5918b3116b62d545b085018c460c64280498388a619f24bec0130d0622cc00988a512fa260c1458a47173e00fc49b8cf50ef61a046734983914a22cc009897d0c5e1bc43408207051600fc4c18b9f018a084c5214983949a292a4bec30b0efa000c31786f104de19f44be845708a6030432c497d800618bc1458a4d040e2b5415e876d11a223163c988f2914b004c3be85a104451dee31186278426))))) (q (q (q (ReplayFast.packedGroup 6 0x54a1a5d62d0c521ad4243881f1c090d260988403019a088c0b1882d060f4a3c95584931a6e558a0fbc843096234543f181f7101906162cf868508461d840c2864d022a1d443a4862d0c560bac27b9169125a0514050959e85d71d3c43342e588c2193216fc325090d005e3268825002d0b3e20e8398858322a4a00941307e21ff2153c82d06f6257a152c32508d90a663ac8769242106663c68ad503321cd2137c28504dd09061208004850f1174497426f882e13120ccc199133e0e9c137419996322c440cc8b1484df2cb4593819992ae1fa44a888cb03310946230845d02c2240409140b988f6081c02a83df09b202e41e142478e9a1d4c2e94223819a0792102c8991255066649a81bd08d606620e0d49d048217ca0d9c6570ce5066636485fe819b29740664187873e121a066d33f019a04c400140cda67e027c0668417097505ee122846d1492338c09b91da82c718a435a868508ba1184185808b293a207c0a9c2411081033699f916b013e026c3ec8002813f58b4001409b82a6026c010828b0e7e1e3c04f80c506f2307461e8c3b032a2df42028c30813f008439f8c1d105a0a2c4798b1f0f1e1d643cd889b129a14040b18f02813705ec3c787590516000c0988403019a26440c3803317960de461d8b7d00de027c3cd846b10e64c14134809b04be0a920c3c00305161da43c78759105a4b1c342886d0f364844367889b0d92529434082692b7a2c82066c0cd02a505ee010873e82d31acc1834153867e054c0b4817b116600843768395101e2ecc423806306261d4c3cd92151136170463e8baf072105ee0a9817b101e05a45d98021067e0c4c15e8cc30a221a14661875d00661bb41eb884700c60c2c01d958d22a21e6c83d89711136061c5cf826304aa3a5c84492272a52298a0c3c0631662291c1c786b50cc505ee52f833e82d3054c0108cfc82a7054c010828b057a2f2c39f814b0b0a17320a9c33f0ea60d320a5cb3706f230f2047c813117220b444e81f711fd00860099195004101d63228754807707045a2402180261e0401093fd079629c48b58a312c1e05ec0fd823d29390086010868300260a6401086830026008443287cf06361e043b2803b2326047c089833f0442522c10d836b06de24b40a3814506c20fcc23487dd0e52530a01dc19900261e0401d831b02a60084432948b06de01d4128820f0516023c060803f0365023e1ca814b0516023c47b879511ca1dac143415380421d94509414b807e24dc14589491222339c88994311b01023e38286f302161a9203ac7810bae091c111817d0296110a032c3b3295101863b6861080771a14010c01306361d941378021137600ec99686e0807709bc0108013022e091416082250331008613780130332061c01d919304360884083811f022608f41ea8069004202b403289f710661b14241815315aa143c153403b80261e04137819902d2061c107831b0eca0b0401d81072566023cae18a490a1e01d40a381450dbe0c2c1458061168a19640d9c2050b5d018606081b300c105a608f82510a124fe2030c06113f225ec0b489be80c3117c03088d0858b1a04959408f86362a9404742c18d0209ba11ec5c904790a9e41988c708be23443b68a3e85431224257426f802609bc14cc7810eca0c6c09d851d072509be343826f00260c6c3c08765033246a4a458367015a04cc21884f70a461d520dcca4d05362c2c58481b9160909be34380130f020c6c1b7803b028a051c393876513aa066410f892d043e004c3c0831b0eca191432585cf08d2028405796490a1909b627b85ce83c302840f04237814202b40f0c30f10b9076e17c908083334cfc0094153917e06fa03ac07503b5019603280a103c1023e3b292f480eb06642d182ea80c31db465b405791ae06fa028c8231ded00ee8c9801380761dfc009831d27fa1d94028851d0bce4fd42bf83fb088d014601d877f00260c749fe876500a20e8c28e817b0a9645aa028c03b0efe004c18e93fd0eca45ac9fa81fd01f2570c3aa854b0c5220a201dc013063a4ff43b2803b067e2ea40ba9389074645cc2e785c90e2a324c0c687bb0d4e132444f839a8077004c18e93fd0eca054c03a821b0b92015c1b0803b0bfa00944ee87bb0a9d00ee0a9805700a2004c03a803b06c21b149fe821b0b920f3c18e8765011e0f343da848910060182047c54f082626ca02bc01327ea00ec028823700ea015c9fe81530436172418e8765011e044c2fe423780264ff40a980750436172401d831d0eca02742eb89dd0bfa1a1a0a9c051000600ec00988c902a608dc03a820f04da00fc062911319e909b61e793fd0fa2175c13683cd053a51a447d861484db1a6c9cc87ca846f054c01d8013063a45ac28b82512b860e743da87c12baa4ecc24f87e682a700ec02880031192004c02b880f02a633d43c88348840b444c4e54153879e1d9496e82a70d8d015e8c2801280a300ec009831d0eca015c13e93c90d720e740bd89a500a2284202bc01300760c743b281530c5e589402b41538076054c359868682a700ec03a81d500a102d637287cf09ea1caa028c013063a4ff43b2961f0462014202bc77d2b720baa028c39d0d5e096cadc86f10ce900ee009831d27fa1d9403a822100a245c40bd843100ae1b0423b841b00761e8a02bc68500a2000c03a8221010e) (q (ReplayFast.packedGroup 6 0x1f4c3c084e70dca3cc4016409b8ec6145c3468a5a805b219401687c481231accaea4013802613cc0f240138eb2004c0f2837922d630ec0ca8c330f2625844a488e712220d1460e81070122052a009cb3503ca45ac009873f258e1e3c01987590b7e0a644a586c9112645ac0018b1f13622c9404d95bd04f609a41a2880b032d09c6b028bde84df1884487891b23ea50c2130c6b3016e0ba44ef40418c46246448d890d124224ec020951881171014045424f85f21a22075c22101d5090631b839e83e3163c0f84223a7fa111a0b3c79502cd01863e98060841b18cc15241f78c6a164a0e0c773100d00b635f802c837316f419d4187a9de09820b1c2d505960b2206cc0d907e9054e17c83e6821f1d8c28a8787027619741c980e9886e122a049c5c108a1023e283805b01d10186282925e800b1a040308d17000901860478061000a088c2c080cd0ec24a3c1a685890f0e04ec4f982eb03c619346a784650855023e0308223019a1a1404786c30126064411687490e4e13da047c0cd00c204c4111928f192a1e440478189021e058c3b58348821f088c06680610d0a04c49478c95000a023c087849303c60902087c1892a2a17344a885bb1242093c658408f992a0c8c46684930ed254540a98951129e0b3c4908d4b0b762f0c6564061811e01843618223019a105c342822d0322061c1a6408f882e01843618403044603343b08685251e08b40c8848b0666042c955808f25ba27cc3c685b52945023e111800500c2043c34284170d86100c066808f03ee08b40c88307030f122c199408f84460014030810f0832042c3c6894f11d616840f194b50d8607042e0866f09ee023a087c4170d8658b4314868508c211742458191041a121c088966a80c3100c00280cd00c2043c40a817710d64a3c26b89f2821f018408780cd044610641a6410f8b4200140f1806104461064085878d129e070447585c10cde061c323808f819a0b940af928f25560494087406188060334047818900c24a3c4f985b50b12022a0b1c3110f19018631486b5000a088c066868508c2112422d845d251e0bdc0dc81e30b824aac1a6815f0a220494030408f8c521ad420180050446033404786850892117494789f3037216d42c4830704de28c2047c6b50806088c066876125ba4f7c047928f069a058c18385bb166909beb1683cb04dd06e609d95d70aee06e407d424f98da2e3c1278cac848309c43f5946907a24d9a0e0c45b191506460e08824830f1d3ca2f84f682a7253c6a58951124206445e18994811f0c8c314876110421cc431481312c5a1ad4191818704060902002c0050446033416f8697011e0d840c281531fea21ac14d41538f02537c0a94361819a0614085812d2556161c4f9418588463002047c2df000a088c35a808f03090d2e1468349967e0dec5f342df800a1674a4842cf91a217343c88cf685374aac05189f2845b275c1bd89b082a7145c6078458811f58b40988821059d001611180cd000a023c3428153069a05f6085822d1fea2f2c0be8198845b042c5e58a3104d205f40cc8a73122a206c144420593ea2faa023c7810796011c5184153819a0014047810b1796088c1a6812d8f1a25444a789211a9604b4003408f84460d9400280cd1796088c3ac808f1fea3284342892b000e16043c58152811f033494780cd04460014342808f0f161604116820484a710ec3ab422d86f632545428b350ce2054a102c0cd04460014342808f0b121604102415392e224640a942058ca62f8a047c3231796001c539891505122fbc40d943d14a5022e3ac808f12a21e343968e98800b0334045834d019a4a3c066808b021600145088ff50262100c5e587590f1a023c4a8408b8262088c116808a811f2384102408b819a04c4201808b011e088a045c34d011508b641086292c5a1d8416f8a00825b29cc5f78ff510b62452047c8210c5204c4b16876105be500a002c005019a249c096808f15aa042c060819991a21e343c8895117d22384565923513e1023e002808f02fa088a096c08f06ca088a047c005019a249c111875903322b54342808f0b0204b443b8949129624746a580c1019a054a0ccc0cd011e0d3411180050831054e2498c9502a60ecc41c87ab06f6309a0a9cd21289608b42e083ed182a33b2047c0050d0a0334493808f000d022e5e58306800b001431481312c5a1ad411180cd0ec2054c1a4878107961a141728449082e117424587550372494414d802302460304045825302b9022e18581310806033404581990eda4aaa14dc6292c5a1d842e741b9a5fe168c3544153800a021c31481312c5a1ad4111876106921e040d7841709161d540a9834b0d92338ca4e80c106161174066829b04a207440dc837b16e50d2e35485a30f99054eb16848b0c521d84a01400584461ad40668761000a0d2c96e962d0262105c24586290d6a1d842c885cf02a647ec17682e919350d2e04386b50c520b94098845b0d0a0c2c074962d04460d2c1a4d62d0262088c20b848b0c5203343b094030691054e1288130800b1ad431481310d0a58b41118417091603343b0815307960f1c002828506be0d261a4834da51e16149554153810e1ad431482e50262116c342830b01d258b411181530697139c3e883592a7d054e11181312c5a105c24586b50c521a141a5839f050a) (ReplayFast.packedGroup 6 0x2402a8097083e467c27d82b50e961d4ca8e8469028a0db495589f302160ecc2c3878d129e352c3d693bb092501561b98013001218ec107822700aa4aac4f982971929015635f827b0e2e5752004c63b0d0e002421f85990a3a575a004c055267e18ec02a81711bc21b14343820300fa0a0c95589f3251e1db4004878c8407080c1cd8283255627cc947876d0f1a25444709465041a124c2e685c3227e0a2419b8dfb055e2fa2106c3cb12de153a101c39b05064aac4f9928f1fea1db4add823f0332083419282030fb505c602a863b0d0e004c8ca83930f0a1d8c2cf811d02e24eb44e38caf0ea61184224872f02ba248c106820304f209cc09b836b0df60f6a1cdc88506f61a4a02ac63b0d0e0e6c1cf805500420f1202ac0c10d8a083c11692ab13e64a3c3b682970a2216d43c68c9500aa01f42ab405591ee01547fa439f8c761a1c6f0839b841e1e141388393232a086c8c98ad5022603041cd931b094619021cdc63b117e23da1ccc4a30b9d0e563c28a4906d619f409b922c87271b744f98385251d0e4669083330766122c02f89ad128d05c608e8170871f05d49e441f38d9a07ca0f8d5af0051073e3e786e503e206bc3e281cf09e10dbe1e987ae86cf15e421b872486cb16ec65c4363997a20bc65b436191a223dc19c816686b3517cb1a80bc847f1b7c060878d12b2241c4a888e1121a254c7fa88d1047e06643c9840306b227445eb8677103a1494014435f8796583a1acc33918e231cc3758c6e83af165405e85530bb610ec0eb914f0ea60d7a03cc1e32549006635b84ab0d524cc403c801886971adc23d85d50bb212ac03c80bd0e661d3c118817324410cee4ed86a8862311e4014430780421992176c2ed040f06343a7820685db1adc176915303190bb60ba84a8830f1c840c341c7838e13f48cc42df887210d216ac687087a11a2168c45d27290b3ead79457050a00a20e3c657038d0a0e3e3837b12b5063623d818c838f1adca2b86a90506071a103c47b040e0aec0ba817905a10b2e013822681df1e4c1d3892a81b3036439f802103c9036606c863b01de000c0f293fd22d6589402a81eb04490b2612c935e85272a8c2de8c0681df0364001847b01de0a4c45493b3080616042e09515227e2544364890d040e187c31e40ef80061da43c780d90066052c07785bd11a2161415e93ff0a3a17bca7093c2855f249c36486cf29aa24520e4c47b27de1adc28e9365259e4f0c0e482a5095601ec276813d0f790a9635b871d0f7a13c212dc7d304b50a6e23582ae83ff45e49b684fd0fc9058e362847b25261d143a185ab0b62081c0e486e9027a13c443c405588f601540ff874f02c5096e27f86b708f612ac8bc87ed01ae0a1a12bc6c904d2515a06cc0d9031508de13e94d50dea0f7206cc23703ca0084009820f000600cc424825701b203bc35c831d273a4f2413e93f501ea0f74178825a84af008439f87690f1e23448b391330806101412b814a846f08dc0c5c18b187508de00181e500421d94009820f054a0a6c10d823700661cfc27586690b7e1e3c012814b080a003c8b382bd01de0c7413e80eb062a1fc206cc0d900650a960f2809d0537079433481e50042004c107814b00661cfc5e584050f1e459c06cc9ff06f2220204dd4310e02242a045c46f0169004e002801301164cfc062408b800a004c020c69d17c9004e009808b00824cfc425404180264cfc009808b1fea0c8c493879901b20a6c3b6800f1e7e28445398623008220042c389a30f1a10244a889591242241c04d8bef146209a434a846b08163c6c9d9409b929e352c4a889210b0e170c3d68aa108160ecca1d93848083003c79f804101362fba020c00f1e7e1d8c49395ad0512166c539876d0d9a0104a09840304e254644d189151216352c146400f8eda003a14dcbe1075e2b0a06cc08b00263fd498d80d910020e1414c8f3e81b3022c7fa89270026036420c408b80260a942fd8bcb054a004c04585fb27ae041c010829b0583329c65a88fd19490a6e152829b00250a9604589e681f71034482408b81f61a5c009933f01150a6e8b5802104a74fa408b82ed23f650ac2cc925108ae353a045c0fb0536022c95589f30eda161c4c6849c81170304129808b1bd10a6e07d8013045a27cc1c2928f05331f0c087425397c60e145ef40fb802603ec12985bf179616742088ad084a7004c07d8253013617ec249409b8f02026a129c0fb00264cfc249928f045a1f44202808b0e8e0d3464a80f703ce139c3c083590f8a54fc2f0879c8483168420841f18d66529a0e9ca090b0a280a07dc0fb267e004a0cac78f0eb2250c487819517222cdcb008cbc822b101429d40fb8ed2004c07d81d30ec6532c28b81f128e2167408a82c128260c8c201823b192a4aac4d195191216352c48b834a81f7004c07d832303a64ad44c585df050a09041b1839c83a7004c07d832317961734116834d279a0ecc4b580f70b82079c129844a81f703ec2df9039153103ee07d801303a609c63b185170b16177a0e9c5cd0b021da43ac83490f1e250c487894b0a4e18847f79431080614fc28787e1065e09c207dc013179617343d2878f0eb20d34947813b12f20d24114843f0e4603eca15844a832b1e3c3ac894311c625e447440d98646074c9ce8a3701b221342ea847f0ff100463c08010805b))) (q (ReplayFast.packedGroup 6 0x4a133cb5f0b6a2d52039c93910b20be45d587130552270c03987ff09b6099a12dd49f15c108fe31d82710d0d08be6f08830829b0eb40a6422584d21b340ac4217880a0432073c0e722cd08363b886cf04de24ec388825f0591082659b85b51675080e17e88a28093080c02442078c5e195c05e84cf0cf901262b480491cf1080e12f825504c63a120fbc3a717d9026e369809b287a05620f9c9771985006e27c81e300fa006c64585a7034104363ad916712860ce448788e3021907c61d68337177e2eec5db8bc7178a1b3c46f41c9864e1c7a0b1c1c902c507ae152801a83c301f49b641db8f1e1b3ca6241cf98fa05b467a41998eee1b3c0cc40958a2202540aa41c7866e1bac66841998b8624920cac2a3094a101468d8f0d190905ee60d8e65181105c63c0835e82db0c8c1e5939c82071e3c67e401f820633ba007cab522cd001e007801f000e18ec112933f045905363c780d6820b1d6c90240ed842e20dc073cb750025035e10b8012818311d410540138eb62e0a007c63b000e004c00780b38612045a009c00f091e18ec003800f00264a3c4f985890b6a02cc49380d711ed02ce31d8007001e004c94789f30b6a162405980d711ee06241fe80ec816718ec003800f0026123c1c94013a62a46244f187870e06004a007c00f020a039c060805b232a001c3ad814d005628143c784f902ca05c44a4891102da16145c9961729e602cc666416d89f22e44b0b816d197d05c60b284f9041216145c8816d197e585c485890d1a96245c49c828d197a1a0c7fc8cc082db2e4410986b704b645e423d8cc108060be41b195cd0d924dba0b2cb370b0a2ce20a6c021000e1e344a8890d02ca05343c68951121a001c0b685bd151e220ca7993d3159505b63c68951121a001c5c8888329e632fc20181fe82cb2cdc46c8a85168e1e3cac6410b8476128c0bd40c180b64654060878d12a22434003810b0dbe05360a6914d0c8623dc20181ff13a505363ad820f042645ac5c3822f151d042e01088d9110a234447b85cd0f26083c8b58b32820b039c00792ab069a042c003928f0eda05343c68951121a18ec11580d716e62c3c8a68643286218fc64a84030692187c35b81050b421a0c16b81db17d505363c68951121a0dec4cc8b032ad20bfc29a83608217001c073834d251e27cc2da92ab0eda1e344a888e10dd60594ab18403121a003c06b914d021623dc64a87850c5e249c0c486b7029a071a0b2c339066e23da085d431132a258c47b40ed840e05b2073cde1001d035e31d8986812f195ca2b400f800e025c06b800f232a2f2c009820f00b6039c0768a0500561e3c45186210d06065465640e79796004c107875b01ce2814015878f22ce218407d8585080a329a07dcac11722329483883e681db1d948a688f7046a274a073c013041e18ec1ae88f6801f025c00740db8d9e55dc073890b09ba352c1b882f6801f4aac36e800f251d035e0038393232a016c060801315aa1e3410788f707b2254206ac1e3023a21ec22a40979166001c31d822b06e6004a02dc02102c90156514871d2b5d00f620981f708f20ac413b8396801b14fc4158546801318ec04e8686800f002431d8007001a008499f88f927d20404093400d800e002431d822d001a00762cb813b045210fc3a2855f048a138a006c2990b2e04ec3c38687007a1f4c282964f0026003407b914703ce0d9c40c80bc800f0024003809d000e4cfc10791930042002431d86870b42015403480ad03c204041c6801d0f3e050c30e84dd146628942fa8a1e80ab001c016c31b0c761a1c3c28765267e086c8c98113073100ae01088f4800f4aac015834d005a1a0c955802b069a00b494785110eda08b4004878d06ae254436e89210d8a10b4249878f00aa016c04b8c95000e188c06a8a0a812f10b427c8785012e549c06b400789261e3c3c689570fd24a3c1ab86dd12a21d6c64a862303e645344a28289065e0a4c00340d7885a13e43c2809706da0dac099866703e1025e1d9896d128e1704364935b2c42535413b91fa80b71d6c3a983130ea2122c4a284390826188c20084791929015631d92ab0eda00ac947834d06ae1b74107914d192a089c0fe81ea805b4a3c288876d001218ec34386bf0fa614142d0802d092654541ab894f0dba23ac2ae867b10aa17044b6913f03ce0ecc36484990e560c141ac402d801218ec2d0868701b600b436e8331192900ae13880090ec618ecad68686801300ac18d833f0012015434188f880ab0024341802b2326047c01084ef02260c6c19f821b041e041c00486bf01821e348a6895111c2015433989f080ab00ac0048717016100ae004822d0c76015414c83930d0608b414c86bf005600f44f9928f092616d42c4876900b601f407682fb2cd20e4202dc59902761e1c07b81d101f500f609d82cb055a122c8d483328057166409d86bf005600f443285ed01ee02f423780d700b60b1c0ae95fd02450156004868300aa0e4c242828300121c2c1a392ab13e64a3c08585110b6a1e344a8894f12b2238447589070dd6025c24985c3227e1814301855b295e1a7c0688df109d1025e0048055072613ec94789f30b6a4aac288828302161e344a888e10a6e100cab5822d008e3fd40cc88650f021afc0d786e5039e09ecad783d328da11bc393916880ab0024341859f0ec6) (q (ReplayFast.packedGroup 6 0xdac0fe8145028e15f4016808707e6203c047801f22e6063c3ab856505a900b65248147026e050c100878506d600b41ca91a50fca179427c879f19c900b60fe9173031e169414e8616803f1d6c4a4886f22ce444c0ca8bc080371a0c31d88050eca1e1418d862f0eaa46541859193032e0c24ae18a4900a6050c09b8087011e081c32b828112461ac42d1879f089e186a009c00b00120c6c010876522d6006c9eb4009801600440048013001600443b2863b100a007c08f863b0d0e06d431d84270a0a16843e9802d26761852016c5a110a5004e99f800a8023002c0108765005a464c99f821b002203e4370813b27d2045c47c8441131e46d49f5401180221a0c0094011801600b499f820f2326041c010831b000e4654370811f0022019467a8cef013633f2045c523276e50542d540658c6a1a82008c03f041e211c0df8010807331f47868cf4805b002c31d80b300261a0c0059195000e00e44f1803f041e2324010802d27ea041c0818010805b232401f802c8073002c010916b04a6002c8ca80070bf600fc9eb8113020e00848b588471192004c18d8765168a2e7c109801122261e14085823b19ea065c1fc8168805b211c3fd401d827602cc370933f0a3e08a447c401380164654005802d001600843ea831b0eca001c31d88c90076007410781d500261e1400f811f0612570c251803f06d6292488981cb007256e467a863b1192523449c92930d621b24388852d11b900e68898847234a459c67a80971185007e8c9800a803b002c010831b0eca45ac9eb80130037044c085823c802718ec34340118eb6228c4a187390c42238c69e8a210a71003e35c84810676061a005c007145a002c120800717da001c005800f2c9e33e4249878f002239f466180130dba16ec202821701b60cd419b8cef0c8600744898d2511ce144408a40138b42006a008c0070016593c67c85a103c61e3c31d822b17b228745cf830b0076420470f86870022330c00985310a5e3ce483e95cd0222112436486cd192a0a1c491879f0ce5004e06b8533106d00468ff80d4801f001c56790c30926003c66185bd02121e3c003897f0025003e249800b0b42001c56790c30f1e378436e85bf01ce001c4bf400b800e2fb4008810d000e002c00f800f10c60a3c36e8d0925f231f46618793042d007e24b8046801f0434008800b001e32544f98007159e16e48618296801f1e040d783d310ca1afc256808a801700444f9810d000e124c3c78039001e3254005832300ca247c00f8d2502ea0e8c14d92ce80cb1d6c48594cf2a32085419a84031296271c133401f9a961eb41d99262801727cc00392f9192a188c31d8b4518fa0854889863f085e16dc0f9890b020e1b743b18d4b123e002c28b801f0b163592007c0390022003c191838e801f00e4249878f0022043400392f9001e46240b186dd1a12085c661400f9a4a001c97c803909262d1463e8215000e28ac51389f30b861dcc3c7810d0e161d6c0078cc303e6160c2889215124a53ac4aa925d076e0ee40689328801f27cc008810d023a132c00785b70dba11ec6bd81ea801f1e3c0074039800e430c249878f12fe09bc003897f159e430c24989f30b721e3c1464011800e2fb40868011012200e408680910022001c5cf8a1d00ca325443286b30dca082c3e787810f8a134426181af07a6169c05a9249034101960038b4500ca31f2048c493021a001c5ec809103e61e3c0038a1d11461884076c68319dd024624989f30022001c5cf8a1d17b2462408e8d250b8609ec3b9878f0eb6523441b80ed242a23b42018581076612642a24065ac2e09ac485815911261b2403292fa8023001c5cf8a1d17b227cc0868acf0b72444c64a8091029a0044249414d93e62b3c2dc878f029a20dc144826e812304344f98007159e16e450e8bd92226325431d822b02da1f3c048826f1b1e50420b6c007143a2f64423826f045e167c12d8847143a039a086c00717da08fc003816d021a068c0f981a3070627cc00381bd066a330c0f083fd039e0c040e341e1800e06f419a832319f2124c0ba93c90746089464a41bd86460e0c0038273042a52348898971192a073c35c939d04fa124c1d9878f0405068e4f987632312047469281bd034616dc9f886dc837b001c67c83350bee27cc24987d50ee6170c9d381b11929068e0038cf90eb618ec2fb81bc821b05b411f8007052607cc97c81e1021a444c64a86b918fa330c3c980131146459c08386210806101467786dd2c3a09dc0d1410d842a04343c98b3083c34be4423810d2226459c64a8403198610140f086dc821b4be467c820f042a2d54138810d147a101436e429386e605b213dc5b723fe1b72138c75b16aa2cc41d380ef0f36043449c8889080610145a684cd062e50da0b6c23f000e27cc8618acf0b7209c4149827b092605b464a829792fe444a13dd0c30f1e09ea149c007116a001c861827b92fe09ba138c9f3000e2b3c2dc8cf9218608fc3ad863b052606f41388046837b27cc24987d50f1e229c49586dd127206f429086910d920bd464a827b0d7209f438d4293800e2b3c86188b50b7209cc10a828d8026459c144c107104d09ce0038b44847f001c5f6823f000e18ec1158a1d061600ec67c8e2103e6001c5ec89f30eb6444c8b39409192a100c26e84e122f21b72137c03f0942) (ReplayFast.packedGroup 6 0x9d413480831be90356a4e950501a90256037803913e6004c68b803f0b6a1a140478d690146024400486c30c96108420b845b012a064400286dd0916326c06b8279005901be00981c9007227cc04d80131a2e028c342808f00120b4436e8091007e16d4270801f09261e0422e805f08a60394322806f0b92288c2008c9501cf11ac36586251ecd039636184f70c99036e0b582c6816b13841df401380721a14009409ba5563342009c00900721b0c009862d043a017c34082e50846108422d89f3011e1b7412884e112ce020415f949d01b5004e01c8681002500fe9478cc28027004c09d93c70b321d4c19395d7021e115c091815c802700e4048808f13e600242ef8d69007e004c051809b0f02011c7fa80b50dba035439380d710461194091816102ba07a407240d789c2398484f85e9281209645a240d593e6023c36e84e10122140c125915d192a208c7f640b58bbe028c04d80470f02035a051c9f305060df4668409b8072024424985df00121b0c051809b0c5202e436e40138072177c01f808f13e6160404a80b50f02011c06a872701ae119c04786dd09c2011c7fa85811ad20244231845301b619140098a2302f9004e2708a23192a24dc00940db800a1b6c5a240d78cee01ba06ac009016a011c7fa87810b0200e42ef803f1ad227cc3618503293a092c9e2915d192a029c17087cd0f22170492e8c1f09ba200c03740b58bbe16040488493013602d436e409b811e27cc2708f3d013502d601c80090bbe028c31486c30171028e2498609007e0244096809b807e35a44f98cd12186026a04ac091082e108403786dd0f0213842498f3d003e3342048c34919dd023e1028cf8810f52749e2839c80df122c037408581d2138a036c7610e9e18ac0364079a586055a01fc39b007d005e02f86c3002d01be01481330e4e4f141b6406d8f0e122c09f802880bf1b0c316821d0c9901060208ce68073001c0208096806f017c161402d83ee4be45ed40138d965312005c77107490026003802d0012004c02040098012001c01686850081002601692ab0eda001c02080090b42002c4f380371a2e078c947834d0b761444a58810710f6058201bc02d001600242d080370822124a01bc92700720d3415385cc801700242d0802d040a001c02084f913d6002c3408c8b00f20d341a485c10fa241fc249402d80120904004848f005a025c004964f17b200ec01b80d50dba35a466185bb0d02124c3c7964f19f201b42e089a905ed01b63c7892b12e2236a01bc009005a593c67c849319a21dcc01d84f905ee124c2e0834b192a1b3438891770f5100b60048241012e1a0404b8685012e1d84004806d02761e1c17581850b2e124c185803b006e00b40ad8bf3024501b6004809700da1a14249878f159e2e7c493830b007633e404284dd13d61b74af3806f0b7e3714a044085973e33e401d830b09261824567892713d61b7403785bf26b6021c2e08dc5119e2492036c09700121a14249830b007627ac016cb9f03a21e3c5678927010a1b7403785bf1b8a25841f3883503260ce45f64011978a2c041f38d1e8013001c00480410d0a00240038041002627cc036928f0b6a27cc95585870eda1e344a888e1000e010401695630806023c04880a30312004440a4091800e01043c986e717a6004631486b5026200440b8408f8b0e1db43c6895111c21d641bd895d01de2a142fb8b2480db002401cc00729820102016c9f32556161c00380410faa124c01685cc802700dc1c080048013001c67386850012001c67381851ad200dc36e80130b3204ec5ec89f3007633e4270819d01225022008c681002100de21086810d821d843c3813b05d60e043264009800e339c00986850011004e4f988870b6a345c6614009973e33e4185803b17b227cc0098d691986002436e803717da138469285830072391c2318e428073160c3cd815514b221cc083833903a20aa403681a4806f27cc6618b9f17b22b3c5f68d25021214442c1845f168a1cdc10881b88013330c6b4803b000e339c4f983470d021084004803717da001c6738b9f17b234942c185f7011e24dc3cd815510e60ce401c408f8d8218a4098847b142d00de2108cc313e62fb45678bd91a4a0424288858308be1e440ff8c94801327cc004849280272e7c67c830b0076001c6738bd913e6345c0058acf0dba021c03784e11b8a371ca04400d84d2452a005c59f1a2e108c36087df0d02491401b800d09362762004cd69002600245bd8c2f18260dfc6148c0902f60be42e1888d0d9e066446f85110572205ca9b8c04801318243c7808f12c2252c4788d4b0012360c6a28d5d108a02542e186790ca21562004c78f12921fa40058bb700123552005c78f03322efc69e8a21042214440aa81090015004e58d808f16da2d6c5b38013163500b63b0802c8137066467c408b88ee022a04bc00719cd02463b08847139a0c8c3149402811f0eb40f88bb080e71b3c029d4ad1e1500b640a86b50f45007e2e18603284e3c02009c75f033100460fd881e801724ac3cd89e110e601ca004c2f90c0d001e004800714590026005863b0022002499f812711f1002600580090026464c089801b8dc2009c11e401380120044005800700261a0c31d801b004227340ea8805041e4654464878506361d9401d830b0cd2464c18484eb1492)))) (q (q (ReplayFast.packedGroup 6 0x1a6c74d90d500021bb468880cd010b03640624083aa5200b413f80810d36099485790d52576198437690ed0e7e0de400187a718661ac4875838b0b4e4022040c3d7235a45aa03ec99d019e21d203bc43102450156040834700aa000c0f940558dbe01f435b807700aa0a4404281ef060e020c040407780fa015414886df010a020403e89bd118211ec35b8799076a01dc364808d0d5a1704134893f247a56f2040c0070101015603e81f300aa16d4043c00702950156a0b86c50dbe001c0f9800317724d7418380b10302009c0128054810b0bb40bb40838106340410440838b6a08241ba8bde81031af461e407d9fe60d9465440778eea1e641da87ab12e22254ade82e7129901c63c7875b049d01be00380c480db0c741ee4009863a0022009c0130111019e2e193830cf1017e445835a80b7422412e8e9680b308840664051800e0792020c00704fd00f61c38b848073032402c4037800e00b6010827e8057424412e8e9e803f095c8a540198d6e11ec0c682bb02f21d143a7860f003100761d88052803715bca224011816e004200bc4e51f49004e3f980f080230294187400987ba0b8c34d40078012004400393e900420402003c011232a00249fe800700262854b1694fd13ee0a2c51689eb05e62f2c0e98040802700440108009000e004c3408a148027002405780ab0be2004408080ad014201ac033952519c616ca008c009045a28b2004c0130d02004400e800880270024009801100a2087c0368388802700440048a0f004e1b84059401180261a0c008401380221a040048021001200dc08980110036002401b811f020e4654008831b000e0c2c00b80390b42007c52481450025007e00481130022091411e4013803e1962008c009232a004c34280130012014401b803d041e016c008802d179600842778759020e017c015878f02ca0b0443080fb0b0a2e4c0a98ac280bf01bc3c6816712a2238402f401180261a1400980510c920024009803d00760c2c010805b1192014401b821f041e01c440780770226065c27b807b0dfe0fbc4e68e49127a004203dc2df144501de10f8417032d01c601084150faa5752037cbcb13ca1734662405f9796017c020946513f9017e5e589e50081016e01b800900a2004c10f8021007a0c6c360842113d6065c33b80870792022a028d33f0011011e5b286cd1dbd010602d88d0807b088499f4013805a00240108007006e041c00980968073001c3798ce719d2332447e8cba806f464c004402d93c60022009cac719d233240098cba803f0774673401796b22a345b18b6116a6004e2de88fc8013001c004801300821d8436185a1002e4b741f481e32c9e345c24986dd011e00fc2dd8681012200b43b8801f0276353c02f856c805b004c0038041002e345c01f809b00121b0c3b092dd09261dcc1f486dd0b76593c0478d6903c6024400f806f006e00b419183a102ea0e8c0d083ff271d00de367834d1e7a0ddc89f401f882e122c68b8d690d86593c0f183e90b42192c230806f032200140dd802d090e09e464d401780261684004800700821a0400b813b003e1a3c02f80f703be079c1b381d6803f1a143618423084200e41284017802616842088013003e1b7404d80910eee002400380410d86124c023808f007a017c0288d69007e16ec01b806f21863fd4002834d0c8a04b41958017144501be36781db0126249201bc0130012001c020805100be1b74023808f01221b0c3b081d103be079c01b83230f46184c4ee85c9005216ac23e8757017a09d41ce4037807e16ec6b4878f1fea00dc0ed884f0f36124456784a1132d014602f842927a1011e0038685008100f6003804108460944004801f000e010436180398102192c06d88d2806f00fc2dd85111ad21e3c7fa884f1286238c250853a803f004c2d08009000e010436184f9084227642088013000e010400484210d0a224403d805f065211ac27c86c3006e17049ad801f1006277401440378926023c04886c31e0225c44909507192a18a405c401f8026001c0208009092602442d086c30ec2077c0a4801f0c9a000415883690766159ca528af91929007e3a482ea802f1a04a8e868505be37dc2ff4013802604ec00480390ec21a042cc801700be02149e340178b321a14340813b0d86192c22495d70322157a009c0130d0200e2009c039002605fc00482911a2e1a144f9809b0122028c01f808f0b6a01bc04a805f002e4f1401e86dd09c2007c2498781008e0f44393844d0f7200dc932830f2ba601dc75189651e3900de02f89f31a2e00fc2da8685011e35a43618761010611942e4826d0ce603a401b403d876600e40098d17007e028c04d89f300121b0c03e85550382124c1b783d10541005e0048039012a017c03789f30026345c01f85b50d0a023c051809101361b0c0bf8291002e035417a94e7056e0da409b8133007a1b7402884e10a42443478e84951282101c2e2890700e2135201ec029007a28a44c08c9509ba039a06ac0390012025400980170c8a017c03789f31a2e00fc2da8685011e35a4051809101361b0c3b080d519c60da409b81330052039436e84e1003e124c3c080470106208c232844f01d2288c2fc408389c2035c84f90e504b2020a074c08f13e6196486380830b62131c06b40e580fa155401e89810542541432c8c9508d6) (q (ReplayFast.packedGroup 6 0x1648c140358002011c018801b002a00b408d81d10cb21c6401a8e8d04c641bc03f815f1df24d840c18ff0806b09541a7825d18663a04a3b8e95071639d49b0815e8063041c00a832d008e0004016814f028a103c4f48c4d13da00c406f811b023e22dc61e8045212e411c7dd82550356420ca3b807f08ae119494c8f1321ee43fc16980c30069011601880df0236011c0008145081e27b40168c4d002a30cc0a783b707720174819825508ae11842329299205e415c827905f20ca01fc1f180c70089017600080310236017403380c301a2119484f8f1d04aa01fc8424067802a011c0008145081e30cc0168c4d07720edc08f8c3d023622dc4f689e9020e0cb401a80df08c2119494c910d213e0b6c8964035896a24249068035111a48241bf846111fa19b47e2405d828a019c068805d08ae3f2a033c45708ca446a02ec015008e00040a2840f186600b462683b9076e047c61e811b116e044c4f689e9020e0cb401a805d00ce1b4436c8c490d0633c2033c0470002103c61e88b7005a31344f78107065a019c1bf80d9227e23f406285c1057a0334351807680cf22344478817107a04bc03381d880bb12e425b913f189500c60238001028a103c4f6802d189a27a400a8c33029e041c196846500620edc1dc805d211a427c8198f9701a6046c08f88b7187a00d425a8457213501764f689e9020e0cb412c8255207e3eb4872908101a20cf4a11811f116e30f401a84b508ae437a01ac99b121223f4446837e8063425c12c90d4805340cc12e8e768037425c12e8ea0802b011c34d916b002a1864155961f0d0a0c2a00ac0470002005486a908d069e2c7c023801521aa000484682d9069e4fd4083831d07060cb40168659029e051481f8fad189a06b41de88a1230a508c8f9888f187a22dc09788fd06fd00569fa8383065a011c000802d002a00d400d865904b203740a280e12066103c84f9373189a27b44f488a10b96223c25c84b7227e0dfa00dc0bf014a4fd48b580472bda03d49fe869b03fa00a418e80012c6e00b44d58b47163e26bc1a7840f028a050c985918528463a34819854901f20c5402e801b0b4e15c484d909d22be00c484c405da142020c3d385732146426c05484c10e1601f201ac02d0002011c00a80bf014a4fd48b595ed01ea4ff434d81fd00520c74b1b909704b24b145a38fbb028a4c2c8c294231d4203e418a8b3f00ba020c2b9803521ee19544a3408387f615d202ec5490036169c2b890f721fa457c01890f0802b005412c93f522d6011caf680f527fa1a6c0fe8029063a0004b1b802d168e2c7c1a7840f038a4c2c18a8b3f168a000c89a961f10da04f49da4015a7ea011c000802d006a005439f4035968a312c32c8145081d00569fe93f522d6011c34d81fd2bda041c8c2831d2846020c07c8549006603d401483e1041e09a400096370006052ca8a80eb0462587c11c85bd12a2255c3f2864b11c23be484c853900ba00d439c873d0a2607e400a85731445005684b840f1f2e27a40db80148107011c0009445057a103c6258c3d116e23f2023c001005a273c58683d7008245ac9fa831d011e508c0238659028a020c341868108ca031406c808b04b200ec84f82372afe33e43868088811742347d683531895020e045802d161a0f5c020916b0002023c023865927ea044c18e9423230a083c08089cf01261a1406280d919de025c04193c105e2587c03640978d921b4c67a86b307ca0862049c3d7139e4bc40448093012a0de467c40958f1e1b3c3668ac9197a33ac3ae823107ca0b3c5cc81531959024e62486cf1889022e016873f19f9011e0168b47008200b41eb93f502262c3408080472b4e022c523823104c1022e01683d700820c7408093f502262c3402381450286072caf4916b2c6e14742b595a705e2023c049808b21d9024e01680472b4e0bc417483d700824fd40a2878f063a508c8c28383076600040498e672146433475281f501962c7c5428b3710be1dd42de82952421024e01683d700820c7408093f50226011c0a28143039657a4b1b851d0ad6022a023c041005a0f5c023822300ca291a023c047012600b41eb8041063a508c586916b011e000406280d900762c8c84683531f59022e0458b42808f00b41eb8041063a011c1ee82f1294a291a049c041005a0f5c342831d2846024a023c041005a0f5c18e9423008e1a14049c0c501b22d12023c02d07ae01040238a4701231a04b124047805a2c341eb804122d6273c18e8473020207f42758139011e58dc978878901222e9402396250d6a2142048c00121463f6496290ec811f0c34004408b8d9e2cfa044c08305c6574a041d0a304b243b2000c0832a5200b413f80810d3621a4044943f03f657ec8d58001015a0bbc32790d51d424414065808b2c4213ac0018b6b004a2dc434586d7097e0fdc878936b21ed022e04482c52bf5022613f8d11005a020ca9480810d3621a4045927b011209240538129160502264d38088810709fc041808da356022eb0892328113009c45e4083aa5200b413f80810d36020cafd808b04c6097c0444083aa5200b413f80810d36020c044825f01161a0c046408b84fe00b4841808b0dda0334062408daa5200b413f80810d3650fc00082ef1d421bb4001886d2c420be43d0408b9a22420c06c86ec811354a4016827f0102) (ReplayFast.packedGroup 6 0x1d6c01b8cfd0f1e33e42c0815f08c2119400b85a90aee08a46bf80270b4a1b2400895ed0019005e2c08001002a02640118379159e330c2de8ce70eb600b467c803719fa08343ba8a270082010c2a8854d005609641a78017242a01f402b402b80563e547c78f911eee12d41dd847080470004020811b00f1002e000801501060d4c1a8800a802322f410d84ea80173a1c13290888003007c3b28125006e00b400a8379001600043438cef14ba08cc3bc8a2d19f233f4185803b0d9e00cc8478c7d0dfe1a6c18e8629050a173a000c01506f200b40008cf8801b0074b118b8c800300dc00f88b300460494016801506f2001c5168cfd19861e3c3ba875d001a337402a87d500024fd437683412b9e1d446688011173e1c1c02986c9136d00463b291451afe32cc36480b48003015400a837919ba330c3ae878f145a1d940038147023600042518acf0b0633446bf86c9003a588c5cf8c7d063a0c54111400d802a0de401b801f1166330c3ae8cfd0f1e00b4516800b004600c40a2811b09462b3c2de8011067e083c01c8b9f005e00ec464800d0d3500e600a8379145a1d9410d85ce8023046c0038145005a0c7419e9361009200447818140806300541bc8a2d003e001c1a0803103c6067c25994450882091a018c01f06821d4400a837927ea31f401b88b319861d7467e8a2d00162b3c2de84b3087248bcb11400b80461d2c0058783000e51140a081cd0b59002e00a8379005a33e400a8379006e33f400f802d0d0e00541bc804d19de08cc52e8007006e1e243a694230ece008c092878f0d9e00cc0058031191a018c01e8abd0eba0212018c5730e9a508c3a4916b0d364fd49fe864b00ee07f4a0c80310cb631ec01d908e80171b3ca3f800b12e61cec02f402381fa03cc01183430081008e07980ff01fa008c9b88341044e04d403a8037000e1a043c44033888a0c641da8870805f00b41858037002a0de400386ed0076016a004cbed00121bb2016c01f00421d94342801506f2001c01685a10a0a1f4c3348cc300660c749fa916b145e0a7c3d18235005e347405889b900ce33d40a789330b4e1a6c00482f10a5100ce00a8379003e00840168033008631f418c8cfd0eea1e3c3428ce70a2202745cf82130d060414677403380c200b6342801506f2339c3ad801f004233f43ba878f000e33744598cc3005a046c6889423205a204410783130dda1a0c677824d0466188479d803319a2166484b85330a564712019c5110b8610ca016c01f002a0de445980550d0a339c567803318fa03b418e8acf004233f43c7803f173e088c032802d19e900ce00f801506f222cc02a802119fa1e3c3428ce7076a0eac34189a119dd007e00a8379006a2fb200ac01f0d0a007c00a8007009e310cb278018803f0054035801f0042001c00189ef009e310c08d801900360f040f181810fae003a00fc01f002a1d640358021000e016403f8039189200cc5be8045009640b43408087117631142dd807280ff0054035801f00b2001c04f8003006621fca11401f802a1d640358021000e05fc01c80031892013c3c780050c5201641078b7d13fe054c0228425116e007a03ed16b00fe1a6a035c035000e01445e840678566570a026d4cb00ce04640268519086222f2033c42311561232026c4230fcd00fe1d88088803f0be400f8052805b146c48c891d124225d45e1402b9456001c4f68379135d003e35c8173005a05bc01381b3001d00660458051007e001c01c87690006036400c8765205a3444a11808707ae1d4c3a68751064201f42c080670b121834035808f12e2461c2e08a810aea09347478437009a06042e8802b1611023e00380d91a22083c486864280fb00fc043805500721da49fd806b800e0364a11831f0642000c2018405008a1adc03584fb060d00fe003837301b1006604580390032022c148800701b2000c8c4812113e6026c2e1858712da00fc1d982dc807f062404d85870b9a2e8c2db86c913ce1adc28b807d0176030200cc00701160364148863b00721e3c3b48019003627cc0f6803e8033000c06c8291075a0ea4047818915f6264c1c2801917b9023e81688b11175022e010805080d71adc04584a680d301a403580ad015e4c5a045c06b06210226310862680e71e3c03940858b7a014a023c4052202011a041c08304b2097473840839cde09947c6407fa8ee589430c407d88f61d049e14067800e44ca027c0070109011e2dd8114808b001c0c54043800e0af2019c0070065006600c82ec8073001c39f4035800e2022018c02711dd00be3e9883a805b18bc34c40298eca010200dc11b2696344200ac007189500163ec80048003046c023802d002a006c434800100623a82000c047000200b400a801b10d2425c021802921aa0b340658035208e2c7c5a389af150a103c1aa811f26c22cdc80785bd035200e43f787f50fee242441f887d03b20c0c2e384df291d00a600d8047000200bc0a18028805f013c0238001005a005400d8869212e0cb4823802f0066057c9b094b8805f01fc50d90830522069c017403581960b340a1934d1f76370c8074031808e00040a28029881e2c7a00dc015008e000401680310cb2006c01a80290286103c08d8113008a05ac185805d0ac60364625405d83361b0c11088d2808b27bc625800301b208c435980c527da))) (q (ReplayFast.packedGroup 4 0x1dd43408ce71afe483c0218cf50a220b3c0238cb28017007c000800700420f5c9fa8101139e00b400a837925e24614816811322d6083c0108cf919fa330c5678687012a1e3c3ae85bd14ba00745cf4009996601c45cf4001802a0de401a8bed001a00dc00a8379000e33f44598cc3000216040a884670b4216649fa8cdd00861bb40e04001802a0de40168cf9002e1a1c01b88b319861d7467e8775001a000401a80070022002c0ae830b02d601f4071929902360024b108acf037e33d42de86cd0e1100460008015081e00b400b868706f2339c01b8cf91166330c67e8775145a003400380dd029e118422b93f50dda009c0088341068a18c43a6812b041e19f4021920f002633d40e18656802f00541bc8037005a22cc661800d0002001c00b840f0046053c23093f5280a1bb4013c30b007624c2011c00d000200b4005815d061605ac08d805c802f00340a8846727ea4fcc017400d8046000401b802d002a0de403c800d0d02010467c8cfd159e33bc52e811f0f1e08cc367830b173e00ec6618e350b7a0072006c00100f2041c00a83790082047c661801702be103c22b800c802f00541bc803719fa010400385a108ce166466e800b008601f43769424801b008c00a8379159e000403c8041023e330c2de8a2d022600b434384a319ce) (q (ReplayFast.packedGroup 3 0x93400880ad048600243a88631032e0d02004c01506f200dc0088cfd0eea001c0009529003e02040168cf905de0934005800d294a5884004801b159d0036107869b0dda33f467c800d19ea08849078ce6801700541bc8037002233f40168cf900020bbc0538007003e0934a9480810d36002c6888acf001204a40064009a94a515cb10800919cd004600f8001000e50fcb088248801b33e467e86ed18fa2e7ca1c8cf48017007c000800701190006005801f0002001c01083d7139e00b400682f12afe0244036400d8016007c00080210202001c1eb916b27ea044c2519185020e083c1d9802d002a0de467c8cfd1986) (ReplayFast.packedGroup 2 0x22d140208007001201bc001962d000a087c005802509d5002e10f80210c5258b435a8685090e01ec2184009801a001c00c800301b2593c00587d10d7201a4028942302360022006c00701b2014431d801a8013078c3eb83c10012003c259400b805206c2004c0290469000600f8001000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41861 : (runProg 6 (evenMask 217) (s41861,get4 s41861 0) p41861).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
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
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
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
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [57, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [60] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 46] [60] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6697 := (m.poolC false [43, 54] [57] 0 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h32 h54 h64 h66 h76 h84 h94 h96 h100 h109 h110 h116 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u45 := (R u109 Z2295 109)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s41861 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3376,Z7342,(R u1 Z4 1)⟩,⟨(R u65 Z847 65),(R (R Z4431 u32 32) u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1706,Z5376,Z1706,Z1706⟩,⟨Z2472,Z6174,Z2472,Z2472⟩⟩,⟨⟨(R Z295 u66 66),Z3564,Z7518,(R Z295 u66 66)⟩,⟨Z1062,Z4718,Z1062,Z1062⟩,⟨(R u109 Z1914 109),Z5532,(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨(R u116 (R u100 Z2695 100) 116),Z6802,(R u116 (R u100 Z2695 100) 116),(R u116 (R u100 Z2695 100) 116)⟩⟩,⟨⟨(R u65 Z430 65),Z3757,Z7788,(R u65 Z430 65)⟩,⟨(R Z1206 u32 32),(R Z5054 u124 124),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2071,Z5711,Z2071,Z2071⟩,⟨Z2873,Z6977,Z2873,Z2873⟩⟩,⟨⟨Z653,Z3939,Z653,Z653⟩,⟨(R (R u28 (R Z1419 u12 12) 28) u32 32),Z5216,(R (R u28 (R Z1419 u12 12) 28) u32 32),(R (R u28 (R Z1419 u12 12) 28) u32 32)⟩,⟨Z2242,(R Z5864 u124 124),Z2242,Z2242⟩,⟨(R u121 Z3057 121),Z7195,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3430,Z7383,(R u65 Z30 65)⟩,⟨Z908,(R (R Z4458 u32 32) u96 96),Z908,Z908⟩,⟨(R u100 Z1750 100),Z5404,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u57 Z2509 57),Z6359,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 Z318 71),Z3609,Z7627,(R u71 Z318 71)⟩,⟨Z1093,Z4948,Z1093,Z1093⟩,⟨Z1957,Z5583,Z1957,Z1957⟩,⟨Z2757,Z6852,Z2757,Z2757⟩⟩,⟨⟨Z485,Z3803,Z7829,Z485⟩,⟨(R u121 Z1271 121),(R Z5097 u84 84),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2125 121),Z5755,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u116 Z2916 116),Z7030,(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z4111,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5246 u32 32) u96 96),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u100 (R u76 Z2286 76) 100),Z5998,(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,⟨(R u126 Z3204 126),Z7234,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3473,Z7441,(R u7 (R u1 Z99 1) 7)⟩,⟨Z954,Z4562,Z954,Z954⟩,⟨Z1805,(R (R Z5436 u32 32) u96 96),Z1805,Z1805⟩,⟨(R Z2585 u54 54),Z6478,(R Z2585 u54 54),(R Z2585 u54 54)⟩⟩,⟨⟨(R u7 Z335 7),Z3663,Z7672,(R u7 Z335 7)⟩,⟨(R Z1124 u94 94),(R (R Z4981 u32 32) u96 96),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1995 7),(R (R Z5614 u32 32) u96 96),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z2815 126),Z6898,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z545,Z3831,Z545,Z545⟩,⟨(R (R Z1337 u92 92) u94 94),(R (R (R Z5123 u32 32) u84 84) u96 96),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R Z2185 u110 110),(R Z5784 u124 124),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u121 Z2949 121),Z7119,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z739 71),Z4215,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1577 u32 32),(R Z5308 u124 124),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨Z2401,Z6054,Z2401,Z2401⟩,⟨Z3256,Z7266,Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3521,Z7480,(R u7 (R u1 Z206 1) 7)⟩,⟨Z982,Z4619,Z982,Z982⟩,⟨(R u116 (R u100 Z1860 100) 116),Z5476,(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R u116 Z2643 116),Z6675,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R u71 Z367 71),Z3708,Z7715,(R u71 Z367 71)⟩,⟨(R u71 Z1161 71),Z5014,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2044,(R (R Z5638 u32 32) u96 96),Z2044,Z2044⟩,⟨Z2851,Z6937,Z2851,Z2851⟩⟩,⟨⟨(R (R u76 Z598 76) u92 92),Z3874,(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨Z1384,(R (R Z5181 u84 84) u124 124),Z1384,Z1384⟩,⟨Z2222,(R Z5816 u124 124),Z2222,Z2222⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7164,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u76 Z795 76),Z4298,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1659,(R (R Z5343 u32 32) u96 96),Z1659,Z1659⟩,⟨Z2435,Z6111,Z2435,Z2435⟩,⟨Z3323,Z7300,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3386,Z7349,(R u1 Z12 1)⟩,⟨(R u65 Z854 65),(R (R Z4436 u32 32) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1731,(R Z5380 u124 124),Z1731,Z1731⟩,⟨(R Z2480 u64 64),Z6234,(R Z2480 u64 64),(R Z2480 u64 64)⟩⟩,⟨⟨(R u7 Z302 7),Z3570,Z7579,(R u7 Z302 7)⟩,⟨Z1072,(R Z4911 u84 84),Z1072,Z1072⟩,⟨Z1926,Z5547,Z1926,Z1926⟩,⟨Z2719,Z6812,Z2719,Z2719⟩⟩,⟨⟨Z459,Z3763,Z7802,Z459⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5066 u84 84),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u100 Z2075 100),(R Z5715 u124 124),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨Z2877,Z6985,Z2877,Z2877⟩⟩,⟨⟨Z663,Z4055,Z663,Z663⟩,⟨Z1458,Z5229,Z1458,Z1458⟩,⟨Z2254,(R Z5871 u124 124),Z2254,Z2254⟩,⟨(R Z3069 u124 124),Z7199,(R Z3069 u124 124),(R Z3069 u124 124)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3446,Z7392,(R (R u65 Z34 65) u66 66)⟩,⟨(R Z915 u66 66),(R (R (R Z4462 u32 32) u96 96) u124 124),(R Z915 u66 66),(R Z915 u66 66)⟩,⟨Z1765,(R Z5410 u124 124),Z1765,Z1765⟩,⟨(R u121 Z2538 121),Z6378,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u71 Z322 71),Z3620,Z7636,(R u71 Z322 71)⟩,⟨(R Z1102 u54 54),(R (R Z4953 u32 32) u96 96),(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨(R Z1972 u110 110),(R (R Z5601 u32 32) u96 96),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R Z2766 u125 125),Z6885,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R Z514 u12 12),Z3809,Z7839,(R Z514 u12 12)⟩,⟨(R u121 Z1279 121),(R Z5105 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2138,Z5769,Z2138,Z2138⟩,⟨(R u116 Z2923 116),Z7048,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4126 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u62 Z1509 62),Z5268,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u109 Z2339 109),Z6014,(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨(R Z3232 u64 64),Z7241,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3493,Z7458,(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z964 u84 84),Z4574,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u116 (R u100 Z1847 100) 116),(R (R Z5440 u32 32) u96 96),(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨(R u116 Z2599 116),Z6529,(R u116 Z2599 116),(R u116 Z2599 116)⟩⟩,⟨⟨(R u7 Z339 7),Z3671,Z7678,(R u7 Z339 7)⟩,⟨Z1129,(R (R Z4986 u32 32) u96 96),Z1129,Z1129⟩,⟨(R u71 Z2010 71),(R (R Z5619 u32 32) u96 96),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2825,Z6911,Z2825,Z2825⟩⟩,⟨⟨(R u76 Z577 76),Z3839,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u28 Z1342 28),(R Z5138 u84 84),(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨Z2189,Z5798,Z2189,Z2189⟩,⟨(R u121 Z2955 121),Z7137,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z746 71),Z4243,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1591,(R (R Z5314 u32 32) u96 96),Z1591,Z1591⟩,⟨(R Z2422 u45 45),Z6066,(R Z2422 u45 45),(R Z2422 u45 45)⟩,⟨(R Z3260 u125 125),Z7273,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3527,Z7490,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1023,Z4662,Z1023,Z1023⟩,⟨(R u100 Z1866 100),Z5498,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u116 Z2647 116),Z6698,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨Z386,Z3715,Z7726,Z386⟩,⟨(R u71 Z1169 71),Z5018,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2053 u36 36),(R (R Z5642 u32 32) u96 96),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2855,Z6942,Z2855,Z2855⟩⟩,⟨⟨(R Z623 u45 45),Z3878,(R Z623 u45 45),(R Z623 u45 45)⟩,⟨(R Z1388 u92 92),(R Z5187 u84 84),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2228,Z5842,Z2228,Z2228⟩,⟨(R u57 Z3019 57),Z7173,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z808 u96 96),(R (R Z4317 u32 32) u96 96),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u1 Z1674 1),(R (R Z5348 u32 32) u96 96),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u109 Z2440 109),Z6126,(R u109 Z2440 109),(R u109 Z2440 109)⟩,⟨Z3335,Z7306,Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3413,Z7367,(R u1 Z16 1)⟩,⟨Z875,(R (R Z4446 u32 32) u96 96),Z875,Z875⟩,⟨(R Z1738 u36 36),Z5386,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2489,Z6294,Z2489,Z2489⟩⟩,⟨⟨(R u7 Z308 7),Z3585,Z7597,(R u7 Z308 7)⟩,⟨Z1076,Z4927,Z1076,Z1076⟩,⟨Z1937,Z5566,Z1937,Z1937⟩,⟨(R Z2741 u54 54),Z6818,(R Z2741 u54 54),(R Z2741 u54 54)⟩⟩,⟨⟨(R u76 Z467 76),Z3780,Z7811,(R u76 Z467 76)⟩,⟨(R (R Z1234 u84 84) u96 96),(R Z5077 u84 84),(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨(R u57 Z2086 57),Z5735,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7004,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z677,Z4082,Z677,Z677⟩,⟨Z1470,(R (R Z5237 u32 32) u96 96),Z1470,Z1470⟩,⟨(R u100 Z2270 100),Z5958,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7219,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3454,Z7417,(R u1 Z39 1)⟩,⟨Z924,(R (R Z4467 u32 32) u96 96),Z924,Z924⟩,⟨(R Z1790 u36 36),(R Z5417 u124 124),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u121 Z2547 121),Z6390,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z327 71),Z3639,Z7656,(R u71 Z327 71)⟩,⟨Z1108,Z4960,Z1108,Z1108⟩,⟨Z1977,(R (R Z5605 u32 32) u96 96),Z1977,Z1977⟩,⟨(R Z2771 u125 125),Z6889,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z519,Z3823,Z7850,Z519⟩,⟨(R u28 Z1291 28),(R (R Z5113 u84 84) u124 124),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2149,Z5773,Z2149,Z2149⟩,⟨(R u57 Z2940 57),Z7073,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4140 u32 32) u84 84) u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u62 Z1520 62),(R Z5275 u124 124),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R (R (R u109 Z2346 109) u110 110) u125 125),Z6029,(R (R (R u109 Z2346 109) u110 110) u125 125),(R (R (R u109 Z2346 109) u110 110) u125 125)⟩,⟨Z3242,Z7247,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3501,Z7465,(R Z162 u12 12)⟩,⟨Z969,(R Z4584 u124 124),Z969,Z969⟩,⟨(R u100 Z1851 100),Z5455,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2625,Z6614,Z2625,Z2625⟩⟩,⟨⟨(R u7 Z343 7),Z3677,Z7698,(R u7 Z343 7)⟩,⟨(R u7 Z1139 7),(R (R Z4990 u32 32) u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2018 71),(R (R (R Z5623 u32 32) u96 96) u124 124),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2833,Z6920,Z2833,Z2833⟩⟩,⟨⟨(R u76 Z585 76),Z3859,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u28 Z1347 28),(R Z5150 u84 84),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2198,(R Z5805 u124 124),Z2198,Z2198⟩,⟨(R u121 Z2962 121),Z7147,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z758,Z4260,Z758,Z758⟩,⟨Z1597,(R Z5325 u124 124),Z1597,Z1597⟩,⟨(R Z2427 u45 45),Z6079,(R Z2427 u45 45),(R Z2427 u45 45)⟩,⟨(R u126 Z3293 126),Z7283,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩⟩,⟨⟨⟨Z268,Z3533,Z7504,Z268⟩,⟨Z1049,Z4683,Z1049,Z1049⟩,⟨(R Z1897 u45 45),(R (R Z5512 u32 32) u96 96),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨Z2652,Z6753,Z2652,Z2652⟩⟩,⟨⟨(R u1 Z398 1),Z3722,Z7772,(R u1 Z398 1)⟩,⟨(R u71 Z1175 71),Z5036,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2059,(R (R Z5646 u32 32) u96 96),Z2059,Z2059⟩,⟨Z2862,Z6953,Z2862,Z2862⟩⟩,⟨⟨Z631,Z3882,Z631,Z631⟩,⟨(R Z1392 u92 92),(R (R Z5192 u84 84) u124 124),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2234,Z5849,Z2234,Z2234⟩,⟨(R u57 Z3029 57),Z7184,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u1 Z819 1),Z4344,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u65 Z1692 65),Z5363,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2452,Z6146,Z2452,Z2452⟩,⟨Z3352,Z7328,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3424,Z7377,(R u65 Z26 65)⟩,⟨Z885,(R (R Z4451 u32 32) u96 96),Z885,Z885⟩,⟨Z1743,Z5399,Z1743,Z1743⟩,⟨(R Z2503 u110 110),Z6338,(R Z2503 u110 110),(R Z2503 u110 110)⟩⟩,⟨⟨(R u7 Z314 7),Z3594,Z7608,(R u7 Z314 7)⟩,⟨Z1081,(R (R Z4939 u32 32) u96 96),Z1081,Z1081⟩,⟨(R Z1949 u54 54),Z5573,(R Z1949 u54 54),(R Z1949 u54 54)⟩,⟨Z2746,Z6833,Z2746,Z2746⟩⟩,⟨⟨Z476,Z3786,Z7822,Z476⟩,⟨(R u57 Z1248 57),(R Z5085 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2117 121),(R Z5745 u124 124),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u116 Z2910 116),Z7023,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨Z683,Z4099,Z683,Z683⟩,⟨Z1487,(R (R Z5242 u32 32) u96 96),Z1487,Z1487⟩,⟨(R u100 (R u76 Z2277 76) 100),Z5974,(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,⟨(R u62 Z3193 62),Z7227,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3469,Z7431,(R u1 Z44 1)⟩,⟨Z940,Z4539,Z940,Z940⟩,⟨(R u100 Z1794 100),(R Z5429 u124 124),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2556,Z6435,Z2556,Z2556⟩⟩,⟨⟨(R u71 Z331 71),Z3647,Z7664,(R u71 Z331 71)⟩,⟨Z1115,Z4973,Z1115,Z1115⟩,⟨(R u7 Z1987 7),(R (R Z5610 u32 32) u96 96),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z2807 126),Z6894,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u76 Z526 76),Z3827,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u28 Z1302 28),(R (R (R Z5118 u32 32) u84 84) u96 96),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2159,(R Z5777 u124 124),Z2159,Z2159⟩,⟨(R u57 Z2945 57),Z7084,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z723 7),Z4195,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1569,Z5294,Z1569,Z1569⟩,⟨(R u62 Z2364 62),Z6038,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3246,Z7260,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z3509,Z7473,(R (R Z166 u12 12) u36 36)⟩,⟨(R u28 Z975 28),Z4596,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u100 Z1855 100),Z5467,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R Z2634 u52 52),Z6658,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u71 Z363 71),Z3691,Z7708,(R u71 Z363 71)⟩,⟨(R u7 Z1146 7),Z5008,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2023 71),(R (R Z5634 u32 32) u96 96),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2842,Z6927,Z2842,Z2842⟩⟩,⟨⟨(R u76 Z594 76),Z3863,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1358,(R Z5159 u84 84),Z1358,Z1358⟩,⟨Z2210,(R Z5812 u124 124),Z2210,Z2210⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7157,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R (R Z783 u12 12) u32 32),Z4274,(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨(R Z1602 u96 96),Z5336,(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨(R u109 Z2431 109),Z6098,(R u109 Z2431 109),(R u109 Z2431 109)⟩,⟨Z3318,Z7289,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z288,Z3547,Z7509,Z288⟩,⟨Z1054,Z4698,Z1054,Z1054⟩,⟨Z1903,(R (R Z5517 u32 32) u96 96),Z1903,Z1903⟩,⟨Z2658,Z6793,Z2658,Z2658⟩⟩,⟨⟨(R u65 Z422 65),Z3753,Z7779,(R u65 Z422 65)⟩,⟨Z1195,Z5043,Z1195,Z1195⟩,⟨(R u100 Z2067 100),(R (R (R Z5650 u32 32) u96 96) u124 124),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z2866,Z6967,Z2866,Z2866⟩⟩,⟨⟨(R u109 Z641 109),Z3899,(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R u28 Z1403 28),Z5204,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2238,(R Z5858 u124 124),Z2238,Z2238⟩,⟨(R u57 Z3033 57),Z7190,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z833,Z4411,Z833,Z833⟩,⟨(R u65 Z1700 65),(R Z5371 u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2459,Z6158,Z2459,Z2459⟩,⟨Z3359,Z7337,Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3382,Z7345,(R u1 Z5 1)⟩,⟨(R u65 Z849 65),(R (R Z4432 u32 32) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1712,Z5377,Z1712,Z1712⟩,⟨(R Z2475 u64 64),Z6178,(R Z2475 u64 64),(R Z2475 u64 64)⟩⟩,⟨⟨(R Z296 u66 66),Z3566,Z7535,(R Z296 u66 66)⟩,⟨Z1064,Z4726,Z1064,Z1064⟩,⟨Z1920,Z5536,Z1920,Z1920⟩,⟨(R u116 (R u100 Z2698 100) 116),Z6806,(R u116 (R u100 Z2698 100) 116),(R u116 (R u100 Z2698 100) 116)⟩⟩,⟨⟨(R u65 Z431 65),Z3759,Z7791,(R u65 Z431 65)⟩,⟨(R Z1207 u32 32),(R (R (R Z5060 u32 32) u84 84) u96 96),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2072,Z5712,Z2072,Z2072⟩,⟨Z2874,Z6978,Z2874,Z2874⟩⟩,⟨⟨Z654,Z3947,Z654,Z654⟩,⟨Z1447,Z5218,Z1447,Z1447⟩,⟨Z2243,(R Z5866 u124 124),Z2243,Z2243⟩,⟨(R u121 Z3058 121),Z7196,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3441,Z7388,(R u65 Z31 65)⟩,⟨(R (R Z911 u66 66) u84 84),(R (R Z4459 u32 32) u96 96),(R (R Z911 u66 66) u84 84),(R (R Z911 u66 66) u84 84)⟩,⟨(R u100 Z1752 100),Z5405,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u57 Z2512 57),Z6366,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u71 Z319 71),Z3610,Z7629,(R u71 Z319 71)⟩,⟨(R Z1098 u54 54),Z4949,(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨Z1960,(R Z5586 u124 124),Z1960,Z1960⟩,⟨Z2758,Z6874,Z2758,Z2758⟩⟩,⟨⟨(R Z491 u66 66),Z3805,Z7831,(R Z491 u66 66)⟩,⟨(R u121 Z1274 121),(R (R Z5100 u84 84) u124 124),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z5758,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u116 Z2917 116),Z7031,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z4114 u124 124),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5258,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u109 Z2332 109),Z6002,(R u109 Z2332 109),(R u109 Z2332 109)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),Z7237,(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3475,Z7443,(R u7 (R u1 Z100 1) 7)⟩,⟨Z956,Z4563,Z956,Z956⟩,⟨Z1817,(R (R Z5437 u32 32) u96 96),Z1817,Z1817⟩,⟨(R (R Z2586 u52 52) u54 54),Z6515,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩⟩,⟨⟨(R u7 Z336 7),Z3665,Z7673,(R u7 Z336 7)⟩,⟨(R Z1126 u94 94),(R (R Z4982 u32 32) u96 96),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1996 7),(R (R (R Z5615 u32 32) u96 96) u124 124),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z2816 126),Z6900,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u76 Z573 76),Z3833,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R Z1339 u94 94),(R (R (R Z5124 u32 32) u84 84) u96 96),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2186,Z5785,Z2186,Z2186⟩,⟨(R u121 Z2951 121),Z7120,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z740 71),Z4227,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1578 u32 32),Z5309,(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2407,Z6055,Z2407,Z2407⟩,⟨Z3257,Z7267,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3522,Z7482,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u28 Z984 28),Z4651,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u116 (R u100 Z1861 100) 116),(R Z5479 u124 124),(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,⟨(R u116 Z2644 116),Z6678,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u71 Z368 71),Z3710,Z7717,(R u71 Z368 71)⟩,⟨(R u71 Z1163 71),Z5015,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2046,(R (R Z5639 u32 32) u96 96),Z2046,Z2046⟩,⟨Z2852,Z6938,Z2852,Z2852⟩⟩,⟨⟨Z599,Z3875,Z599,Z599⟩,⟨Z1385,(R Z5182 u84 84),Z1385,Z1385⟩,⟨Z2223,Z5839,Z2223,Z2223⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7166,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u76 Z797 76),Z4302,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u1 Z1663 1),(R (R Z5345 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2437,Z6114,Z2437,Z2437⟩,⟨Z3326,Z7302,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3388,Z7362,(R u1 Z13 1)⟩,⟨(R u65 Z856 65),(R (R Z4441 u32 32) u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1734 u36 36),Z5381,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2485,Z6238,Z2485,Z2485⟩⟩,⟨⟨(R u7 Z304 7),Z3575,Z7582,(R u7 Z304 7)⟩,⟨Z1073,(R Z4914 u84 84),Z1073,Z1073⟩,⟨Z1928,Z5548,Z1928,Z1928⟩,⟨Z2735,Z6813,Z2735,Z2735⟩⟩,⟨⟨(R Z461 u12 12),Z3775,Z7804,(R Z461 u12 12)⟩,⟨(R (R Z1230 u84 84) u96 96),(R Z5070 u84 84),(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨Z2076,Z5716,Z2076,Z2076⟩,⟨Z2878,Z6986,Z2878,Z2878⟩⟩,⟨⟨Z664,Z4064,Z664,Z664⟩,⟨Z1461,Z5231,Z1461,Z1461⟩,⟨(R (R Z2264 u12 12) u36 36),(R Z5872 u124 124),(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨(R u28 Z3081 28),Z7201,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3447,Z7394,(R u1 Z36 1)⟩,⟨(R (R Z916 u66 66) u84 84),(R (R (R Z4463 u32 32) u96 96) u124 124),(R (R Z916 u66 66) u84 84),(R (R Z916 u66 66) u84 84)⟩,⟨(R Z1787 u36 36),(R Z5413 u124 124),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u121 Z2541 121),Z6379,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z324 71),Z3632,Z7637,(R u71 Z324 71)⟩,⟨Z1103,Z4955,Z1103,Z1103⟩,⟨(R Z1974 u110 110),(R (R Z5602 u32 32) u96 96),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R Z2767 u125 125),Z6886,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R Z515 u12 12),Z3818,Z7843,(R Z515 u12 12)⟩,⟨(R u121 Z1280 121),(R Z5106 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2140,Z5770,Z2140,Z2140⟩,⟨Z2928,Z7052,Z2928,Z2928⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4137 u32 32) u84 84) u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u62 Z1510 62),Z5271,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R (R (R u109 Z2342 109) u110 110) u125 125),Z6015,(R (R (R u109 Z2342 109) u110 110) u125 125),(R (R (R u109 Z2342 109) u110 110) u125 125)⟩,⟨(R Z3233 u64 64),Z7243,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3495,Z7462,(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z966 u84 84),Z4575,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u100 Z1848 100),(R (R (R Z5441 u32 32) u96 96) u124 124),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u116 Z2602 116),Z6586,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u7 Z340 7),Z3672,Z7679,(R u7 Z340 7)⟩,⟨(R u7 Z1132 7),(R (R Z4987 u32 32) u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2012 71),(R (R Z5620 u32 32) u96 96),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2826,Z6912,Z2826,Z2826⟩⟩,⟨⟨(R u76 Z579 76),Z3840,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u28 Z1343 28),(R Z5141 u84 84),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2190,Z5799,Z2190,Z2190⟩,⟨(R u121 Z2956 121),Z7140,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z748 71),(R Z4247 u124 124),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1592,Z5317,Z1592,Z1592⟩,⟨(R Z2423 u45 45),Z6070,(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨(R Z3261 u125 125),Z7274,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3528,Z7495,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1032,(R Z4668 u124 124),Z1032,Z1032⟩,⟨Z1871,(R Z5501 u124 124),Z1871,Z1871⟩,⟨(R u116 Z2648 116),Z6713,(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨Z387,Z3716,Z7727,Z387⟩,⟨(R u71 Z1171 71),(R Z5019 u124 124),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2055 u36 36),(R (R Z5643 u32 32) u96 96),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2856,Z6945,Z2856,Z2856⟩⟩,⟨⟨(R Z625 u45 45),Z3879,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R Z1389 u92 92),(R (R Z5188 u84 84) u124 124),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2230,(R Z5845 u124 124),Z2230,Z2230⟩,⟨(R u57 Z3020 57),Z7177,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z811,(R (R Z4318 u32 32) u96 96),Z811,Z811⟩,⟨(R u1 Z1675 1),(R (R Z5349 u32 32) u96 96),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u109 Z2441 109),Z6134,(R u109 Z2441 109),(R u109 Z2441 109)⟩,⟨Z3337,Z7308,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3415,Z7370,(R u1 Z17 1)⟩,⟨Z877,(R (R Z4447 u32 32) u96 96),Z877,Z877⟩,⟨(R u100 Z1739 100),(R Z5388 u124 124),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2490,Z6318,Z2490,Z2490⟩⟩,⟨⟨(R u7 Z309 7),Z3589,Z7598,(R u7 Z309 7)⟩,⟨Z1077,Z4931,Z1077,Z1077⟩,⟨Z1942,Z5567,Z1942,Z1942⟩,⟨(R Z2743 u54 54),Z6823,(R Z2743 u54 54),(R Z2743 u54 54)⟩⟩,⟨⟨(R u76 Z469 76),Z3782,Z7812,(R u76 Z469 76)⟩,⟨Z1235,(R Z5078 u84 84),Z1235,Z1235⟩,⟨(R u57 Z2093 57),(R Z5736 u124 124),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7005,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z678,Z4086,Z678,Z678⟩,⟨Z1472,(R (R Z5238 u32 32) u96 96),Z1472,Z1472⟩,⟨(R u76 Z2272 76),Z5962,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7220,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3455,Z7419,(R u1 Z40 1)⟩,⟨Z926,(R (R Z4468 u32 32) u96 96),Z926,Z926⟩,⟨Z1791,(R (R Z5418 u32 32) u96 96),Z1791,Z1791⟩,⟨(R u121 Z2548 121),Z6398,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z328 71),Z3642,Z7659,(R u71 Z328 71)⟩,⟨Z1109,(R (R Z4966 u32 32) u96 96),Z1109,Z1109⟩,⟨(R u7 Z1981 7),(R (R (R Z5606 u32 32) u96 96) u124 124),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z2800 126),Z6890,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u76 Z522 76),Z3824,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1293,(R Z5114 u84 84),Z1293,Z1293⟩,⟨Z2151,Z5774,Z2151,Z2151⟩,⟨(R u57 Z2942 57),Z7077,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4167 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1553,Z5276,Z1553,Z1553⟩,⟨(R (R u109 Z2347 109) u125 125),Z6030,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨Z3243,Z7257,Z3243,Z3243⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3503,Z7467,(R (R Z163 u12 12) u36 36)⟩,⟨Z971,Z4586,Z971,Z971⟩,⟨(R u116 (R u100 Z1852 100) 116),Z5457,(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨Z2629,Z6626,Z2629,Z2629⟩⟩,⟨⟨(R u7 Z344 7),Z3679,Z7700,(R u7 Z344 7)⟩,⟨(R u7 Z1141 7),Z5002,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2019 71),(R (R Z5624 u32 32) u96 96),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2836,Z6923,Z2836,Z2836⟩⟩,⟨⟨(R u76 Z587 76),Z3860,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u28 Z1349 28),(R Z5151 u84 84),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2200,Z5808,Z2200,Z2200⟩,⟨(R u121 Z2963 121),Z7151,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z773,(R (R Z4262 u32 32) u96 96),Z773,Z773⟩,⟨Z1598,(R (R Z5327 u32 32) u96 96),Z1598,Z1598⟩,⟨(R u109 Z2428 109),Z6082,(R u109 Z2428 109),(R u109 Z2428 109)⟩,⟨(R u126 Z3304 126),Z7284,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩,⟨⟨⟨Z269,Z3534,Z7506,Z269⟩,⟨Z1050,Z4690,Z1050,Z1050⟩,⟨(R u109 Z1899 109),(R (R Z5514 u32 32) u96 96),(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨Z2655,Z6767,Z2655,Z2655⟩⟩,⟨⟨(R u65 Z415 65),Z3732,Z7775,(R u65 Z415 65)⟩,⟨Z1177,Z5037,Z1177,Z1177⟩,⟨(R u100 Z2061 100),(R (R Z5647 u32 32) u96 96),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z2863,Z6955,Z2863,Z2863⟩⟩,⟨⟨(R u109 Z632 109),Z3883,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1393,(R (R Z5195 u32 32) u96 96),Z1393,Z1393⟩,⟨Z2235,(R Z5850 u124 124),Z2235,Z2235⟩,⟨(R u57 Z3030 57),Z7185,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u1 Z821 1),(R (R Z4371 u32 32) u96 96),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u65 Z1694 65),Z5367,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2454,Z6150,Z2454,Z2454⟩,⟨Z3353,Z7332,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3425,Z7378,(R u65 Z27 65)⟩,⟨Z895,(R (R Z4454 u32 32) u96 96),Z895,Z895⟩,⟨Z1744,(R Z5401 u124 124),Z1744,Z1744⟩,⟨(R Z2504 u110 110),Z6350,(R Z2504 u110 110),(R Z2504 u110 110)⟩⟩,⟨⟨(R u7 Z315 7),Z3596,Z7614,(R u7 Z315 7)⟩,⟨Z1082,Z4941,Z1082,Z1082⟩,⟨Z1951,(R Z5575 u124 124),Z1951,Z1951⟩,⟨Z2748,Z6835,Z2748,Z2748⟩⟩,⟨⟨(R u76 Z478 76),Z3787,Z7823,(R u76 Z478 76)⟩,⟨(R u121 Z1265 121),(R (R Z5086 u84 84) u124 124),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2119 121),(R Z5748 u124 124),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u116 Z2911 116),Z7024,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z689,Z4106,Z689,Z689⟩,⟨Z1490,(R (R Z5243 u32 32) u96 96),Z1490,Z1490⟩,⟨(R u100 Z2279 100),Z5978,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R (R u62 (R Z3194 u54 54) 62) u64 64),Z7229,(R (R u62 (R Z3194 u54 54) 62) u64 64),(R (R u62 (R Z3194 u54 54) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3470,Z7436,(R u1 Z45 1)⟩,⟨Z941,Z4543,Z941,Z941⟩,⟨(R u100 Z1796 100),(R (R Z5432 u32 32) u96 96),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2560,Z6462,Z2560,Z2560⟩⟩,⟨⟨(R u71 Z332 71),Z3649,Z7666,(R u71 Z332 71)⟩,⟨Z1118,Z4975,Z1118,Z1118⟩,⟨(R u7 Z1990 7),(R (R Z5611 u32 32) u96 96),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z2809 126),Z6895,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u76 Z529 76),Z3828,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1313,(R (R (R Z5120 u32 32) u84 84) u96 96),Z1313,Z1313⟩,⟨Z2161,Z5778,Z2161,Z2161⟩,⟨(R u57 Z2946 57),Z7098,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z725 7),Z4199,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1571,(R Z5296 u124 124),Z1571,Z1571⟩,⟨(R u62 Z2365 62),Z6042,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3247,Z7261,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z3512,Z7474,(R u100 (R u76 Z185 76) 100)⟩,⟨Z976,Z4610,Z976,Z976⟩,⟨(R u116 (R u100 Z1856 100) 116),Z5469,(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨(R Z2635 u52 52),Z6662,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u71 Z364 71),Z3694,Z7711,(R u71 Z364 71)⟩,⟨(R u7 Z1148 7),Z5009,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2024,(R (R Z5635 u32 32) u96 96),Z2024,Z2024⟩,⟨Z2848,Z6928,Z2848,Z2848⟩⟩,⟨⟨(R (R u76 Z595 76) u92 92),Z3866,(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨Z1367,(R (R Z5163 u84 84) u124 124),Z1367,Z1367⟩,⟨Z2212,Z5813,Z2212,Z2212⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7158,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u76 Z785 76),Z4278,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R Z1603 u96 96),(R Z5338 u124 124),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2432,Z6102,Z2432,Z2432⟩,⟨Z3319,Z7291,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z289,Z3548,Z7513,Z289⟩,⟨Z1056,Z4706,Z1056,Z1056⟩,⟨(R u109 Z1905 109),(R (R Z5518 u32 32) u96 96),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2659,Z6795,Z2659,Z2659⟩⟩,⟨⟨(R u65 Z424 65),Z3754,Z7781,(R u65 Z424 65)⟩,⟨Z1201,(R Z5045 u124 124),Z1201,Z1201⟩,⟨(R u100 Z2068 100),(R (R Z5651 u32 32) u96 96),(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z2868,Z6974,Z2868,Z2868⟩⟩,⟨⟨(R u109 Z644 109),(R Z3903 u84 84),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u28 Z1409 28),(R Z5206 u124 124),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2239,Z5859,Z2239,Z2239⟩,⟨(R u57 Z3034 57),Z7191,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4427 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1701 65),Z5372,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2461,Z6159,Z2461,Z2461⟩,⟨Z3372,Z7338,Z3372,Z3372⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3384,Z7346,(R u1 Z6 1)⟩,⟨(R u65 Z851 65),(R (R Z4434 u32 32) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1729,Z5378,Z1729,Z1729⟩,⟨(R Z2477 u64 64),Z6198,(R Z2477 u64 64),(R Z2477 u64 64)⟩⟩,⟨⟨Z297,Z3568,Z7557,Z297⟩,⟨Z1067,(R (R (R Z4908 u32 32) u84 84) u96 96),Z1067,Z1067⟩,⟨Z1924,(R Z5540 u124 124),Z1924,Z1924⟩,⟨(R u116 (R u100 Z2704 100) 116),Z6807,(R u116 (R u100 Z2704 100) 116),(R u116 (R u100 Z2704 100) 116)⟩⟩,⟨⟨Z436,Z3760,Z7793,Z436⟩,⟨Z1212,(R Z5062 u84 84),Z1212,Z1212⟩,⟨(R u100 Z2073 100),Z5713,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z2875,Z6979,Z2875,Z2875⟩⟩,⟨⟨Z655,Z3951,Z655,Z655⟩,⟨Z1449,(R Z5220 u124 124),Z1449,Z1449⟩,⟨Z2245,(R Z5868 u124 124),Z2245,Z2245⟩,⟨(R u121 Z3059 121),Z7197,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3443,Z7389,(R u65 Z32 65)⟩,⟨(R (R Z913 u66 66) u84 84),(R (R Z4460 u32 32) u96 96),(R (R Z913 u66 66) u84 84),(R (R Z913 u66 66) u84 84)⟩,⟨Z1755,Z5408,Z1755,Z1755⟩,⟨(R u57 Z2518 57),Z6370,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 Z320 71),Z3611,Z7634,(R u71 Z320 71)⟩,⟨(R Z1100 u54 54),(R Z4950 u124 124),(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨Z1966,(R (R Z5598 u32 32) u96 96),Z1966,Z1966⟩,⟨Z2761,Z6880,Z2761,Z2761⟩⟩,⟨⟨Z493,Z3806,Z7833,Z493⟩,⟨(R u121 Z1276 121),(R (R (R Z5102 u32 32) u84 84) u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z5759 u124 124),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u116 Z2921 116),Z7033,(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z4123 u84 84),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R Z1499 u125 125),Z5264,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u109 Z2334 109),Z6006,(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨Z3211,Z7239,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3483,Z7456,(R u7 (R u1 Z101 1) 7)⟩,⟨Z958,Z4564,Z958,Z958⟩,⟨(R u100 Z1845 100),(R (R Z5438 u32 32) u96 96),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u116 Z2590 116),Z6518,(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨(R u7 Z337 7),Z3666,Z7674,(R u7 Z337 7)⟩,⟨(R Z1127 u94 94),(R (R Z4984 u32 32) u96 96),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1997 7),(R (R Z5616 u32 32) u96 96),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z2818 126),Z6906,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u76 Z574 76),Z3835,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R Z1340 u92 92) u94 94),(R (R (R (R Z5125 u32 32) u84 84) u96 96) u124 124),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R Z2187 u110 110),(R Z5786 u124 124),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u121 Z2952 121),Z7121,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z742 71),Z4231,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1579,(R Z5310 u124 124),Z1579,Z1579⟩,⟨Z2408,Z6057,Z2408,Z2408⟩,⟨(R Z3258 u125 125),Z7268,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3524,Z7485,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u28 Z987 28),Z4658,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u116 (R u100 Z1863 100) 116),Z5488,(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨(R u116 Z2645 116),Z6690,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u71 Z369 71),Z3712,Z7723,(R u71 Z369 71)⟩,⟨(R u71 Z1165 71),Z5016,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2051 u36 36),(R (R Z5640 u32 32) u96 96),(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨Z2853,Z6940,Z2853,Z2853⟩⟩,⟨⟨Z620,Z3876,Z620,Z620⟩,⟨Z1386,(R Z5184 u84 84),Z1386,Z1386⟩,⟨Z2224,Z5840,Z2224,Z2224⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7169,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z799,(R Z4306 u124 124),Z799,Z799⟩,⟨(R u1 Z1666 1),(R (R Z5346 u32 32) u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u109 Z2438 109),Z6118,(R u109 Z2438 109),(R u109 Z2438 109)⟩,⟨Z3328,Z7303,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3390,Z7365,(R u1 Z14 1)⟩,⟨Z859,(R (R Z4442 u32 32) u96 96),Z859,Z859⟩,⟨(R Z1735 u36 36),Z5383,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2487,Z6274,Z2487,Z2487⟩⟩,⟨⟨(R u7 Z305 7),Z3581,Z7584,(R u7 Z305 7)⟩,⟨Z1074,(R Z4915 u84 84),Z1074,Z1074⟩,⟨Z1931,(R Z5549 u124 124),Z1931,Z1931⟩,⟨Z2738,Z6814,Z2738,Z2738⟩⟩,⟨⟨(R Z462 u12 12),Z3776,Z7808,(R Z462 u12 12)⟩,⟨(R Z1231 u84 84),(R (R Z5071 u84 84) u124 124),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2080,Z5733,Z2080,Z2080⟩,⟨Z2888,Z6988,Z2888,Z2888⟩⟩,⟨⟨Z669,(R (R Z4070 u32 32) u96 96),Z669,Z669⟩,⟨Z1464,(R Z5233 u124 124),Z1464,Z1464⟩,⟨(R (R Z2267 u12 12) u36 36),Z5879,(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨(R (R Z3092 u52 52) u64 64),Z7216,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3449,Z7399,(R u1 Z37 1)⟩,⟨Z917,(R (R (R Z4464 u32 32) u96 96) u124 124),Z917,Z917⟩,⟨(R Z1788 u36 36),Z5414,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u121 Z2542 121),Z6382,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z325 71),Z3633,Z7638,(R u71 Z325 71)⟩,⟨Z1105,Z4956,Z1105,Z1105⟩,⟨(R Z1975 u110 110),(R (R Z5603 u32 32) u96 96),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R Z2769 u125 125),Z6887,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R Z517 u12 12),Z3821,Z7845,(R Z517 u12 12)⟩,⟨Z1288,(R Z5108 u84 84),Z1288,Z1288⟩,⟨Z2141,Z5771,Z2141,Z2141⟩,⟨(R u57 Z2938 57),Z7059,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4138 u32 32) u84 84) u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u62 Z1518 62),Z5272,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R (R (R u109 Z2344 109) u110 110) u125 125),Z6018,(R (R (R u109 Z2344 109) u110 110) u125 125),(R (R (R u109 Z2344 109) u110 110) u125 125)⟩,⟨(R Z3234 u64 64),Z7244,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3498,Z7463,(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z967 u84 84),Z4578,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u100 Z1849 100),(R (R Z5442 u32 32) u96 96),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2611,Z6606,Z2611,Z2611⟩⟩,⟨⟨(R u7 Z341 7),Z3674,Z7684,(R u7 Z341 7)⟩,⟨(R u7 Z1135 7),(R (R Z4988 u32 32) u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2013 71),(R (R Z5621 u32 32) u96 96),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2827,Z6916,Z2827,Z2827⟩⟩,⟨⟨(R u76 Z581 76),Z3854,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u28 Z1344 28),(R (R Z5146 u84 84) u124 124),(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2194,(R Z5800 u124 124),Z2194,Z2194⟩,⟨(R u121 Z2957 121),Z7141,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z749 71),Z4251,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1594,Z5318,Z1594,Z1594⟩,⟨(R Z2425 u45 45),Z6074,(R Z2425 u45 45),(R Z2425 u45 45)⟩,⟨(R Z3263 u125 125),Z7277,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩⟩,⟨⟨⟨Z247,Z3530,Z7496,Z247⟩,⟨Z1044,Z4679,Z1044,Z1044⟩,⟨(R Z1893 u45 45),(R (R Z5510 u32 32) u96 96),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u116 Z2649 116),Z6725,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u1 Z389 1),Z3718,Z7729,(R u1 Z389 1)⟩,⟨(R u71 Z1172 71),Z5020,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u100 Z2057 100),(R (R Z5644 u32 32) u96 96),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨Z2859,Z6947,Z2859,Z2859⟩⟩,⟨⟨Z628,Z3880,Z628,Z628⟩,⟨(R Z1390 u92 92),(R (R Z5190 u84 84) u124 124),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2232,Z5846,Z2232,Z2232⟩,⟨(R u57 Z3021 57),Z7179,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4319 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1677 1),(R (R (R Z5350 u32 32) u96 96) u124 124),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2444,Z6138,Z2444,Z2444⟩,⟨Z3341,Z7314,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3417,Z7372,(R u1 Z18 1)⟩,⟨Z879,(R (R Z4448 u32 32) u96 96),Z879,Z879⟩,⟨(R u100 Z1740 100),Z5397,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R Z2501 u110 110),Z6330,(R Z2501 u110 110),(R Z2501 u110 110)⟩⟩,⟨⟨(R u7 Z310 7),Z3591,Z7599,(R u7 Z310 7)⟩,⟨Z1078,Z4933,Z1078,Z1078⟩,⟨(R Z1945 u54 54),Z5568,(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R Z2744 u54 54),Z6825,(R Z2744 u54 54),(R Z2744 u54 54)⟩⟩,⟨⟨(R u76 Z470 76),Z3783,Z7814,(R u76 Z470 76)⟩,⟨(R u57 Z1239 57),(R Z5081 u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2112 121),Z5737,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u116 Z2905 116),Z7017,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨Z679,Z4094,Z679,Z679⟩,⟨Z1484,(R (R Z5240 u32 32) u96 96),Z1484,Z1484⟩,⟨(R u100 Z2273 100),Z5966,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u62 Z3182 62),Z7222,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3456,Z7428,(R u1 Z42 1)⟩,⟨Z935,Z4527,Z935,Z935⟩,⟨(R u100 Z1792 100),Z5425,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R u121 Z2550 121),Z6405,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 Z329 71),Z3644,Z7660,(R u71 Z329 71)⟩,⟨Z1112,Z4969,Z1112,Z1112⟩,⟨(R u7 Z1984 7),(R (R Z5607 u32 32) u96 96),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z2803 126),Z6892,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u76 Z523 76),Z3825,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u28 Z1299 28),(R (R (R Z5116 u32 32) u84 84) u96 96),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2154,Z5775,Z2154,Z2154⟩,⟨(R u57 Z2943 57),Z7078,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4176 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1566,Z5281,Z1566,Z1566⟩,⟨(R u62 Z2360 62),Z6031,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3244,Z7258,Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3505,Z7469,(R Z164 u36 36)⟩,⟨(R u28 Z972 28),Z4594,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u100 Z1853 100),Z5458,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2632,Z6638,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z361 71),Z3689,Z7701,(R u71 Z361 71)⟩,⟨(R u7 Z1143 7),Z5005,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2021 71),(R (R Z5632 u32 32) u96 96),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2838,Z6925,Z2838,Z2838⟩⟩,⟨⟨(R u76 Z590 76),Z3861,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u28 Z1350 28),(R (R Z5155 u84 84) u124 124),(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨Z2206,(R Z5809 u124 124),Z2206,Z2206⟩,⟨(R (R u121 Z2964 121) u125 125),Z7153,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R (R Z779 u12 12) u32 32),(R (R Z4263 u32 32) u96 96),(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨(R Z1600 u96 96),Z5330,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u109 Z2429 109),Z6086,(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨(R (R Z3315 u96 96) u124 124),Z7286,(R (R Z3315 u96 96) u124 124),(R (R Z3315 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨Z270,Z3545,Z7507,Z270⟩,⟨Z1051,Z4691,Z1051,Z1051⟩,⟨Z1900,(R (R Z5515 u32 32) u96 96),Z1900,Z1900⟩,⟨Z2656,Z6775,Z2656,Z2656⟩⟩,⟨⟨(R u65 Z418 65),Z3750,Z7777,(R u65 Z418 65)⟩,⟨Z1182,Z5038,Z1182,Z1182⟩,⟨(R u100 Z2062 100),(R (R (R Z5648 u32 32) u96 96) u124 124),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨Z2864,Z6960,Z2864,Z2864⟩⟩,⟨⟨(R u109 Z635 109),Z3884,(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R u28 Z1396 28),Z5197,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2236,(R Z5852 u124 124),Z2236,Z2236⟩,⟨(R u57 Z3031 57),Z7187,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u1 Z823 1),Z4399,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1695 65),Z5368,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2455,Z6151,Z2455,Z2455⟩,⟨Z3355,Z7335,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3427,Z7380,(R u65 Z28 65)⟩,⟨Z897,(R (R Z4455 u32 32) u96 96),Z897,Z897⟩,⟨Z1746,Z5402,Z1746,Z1746⟩,⟨(R Z2506 u110 110),Z6354,(R Z2506 u110 110),(R Z2506 u110 110)⟩⟩,⟨⟨(R u7 Z316 7),Z3606,Z7619,(R u7 Z316 7)⟩,⟨Z1087,Z4942,Z1087,Z1087⟩,⟨Z1954,Z5576,Z1954,Z1954⟩,⟨Z2749,Z6838,Z2749,Z2749⟩⟩,⟨⟨(R u76 Z479 76),Z3789,Z7824,(R u76 Z479 76)⟩,⟨(R u121 Z1268 121),(R Z5088 u84 84),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 (R u109 Z2121 109) 121),Z5749,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨Z2912,Z7027,Z2912,Z2912⟩⟩,⟨⟨(R Z699 u94 94),Z4107,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5244 u32 32) u96 96),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u76 Z2281 76),Z5982,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u126 Z3200 126),Z7231,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩⟩,⟨⟨⟨Z88,Z3471,Z7437,Z88⟩,⟨Z942,Z4554,Z942,Z942⟩,⟨(R u100 Z1797 100),(R (R Z5433 u32 32) u96 96),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R (R Z2581 u52 52) u54 54),Z6470,(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩⟩,⟨⟨(R u71 Z333 71),Z3651,Z7668,(R u71 Z333 71)⟩,⟨Z1121,(R Z4977 u124 124),Z1121,Z1121⟩,⟨(R u7 Z1992 7),(R (R Z5612 u32 32) u96 96),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z2812 126),Z6896,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z531,Z3829,Z531,Z531⟩,⟨Z1322,(R (R (R Z5121 u32 32) u84 84) u96 96),Z1322,Z1322⟩,⟨Z2162,(R Z5781 u124 124),Z2162,Z2162⟩,⟨(R u57 Z2947 57),Z7101,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4203 u32 32) u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1574 u32 32),Z5299,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u62 Z2367 62),Z6046,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3254,Z7262,Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3517,Z7478,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u28 Z978 28),(R Z4614 u124 124),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u116 (R u100 Z1858 100) 116),Z5474,(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨(R u116 Z2640 116),Z6670,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u71 Z365 71),Z3696,Z7713,(R u71 Z365 71)⟩,⟨(R u7 Z1149 7),(R Z5010 u124 124),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2030,(R (R (R Z5636 u32 32) u96 96) u124 124),Z2030,Z2030⟩,⟨Z2849,Z6931,Z2849,Z2849⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z3868,(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨Z1378,(R Z5164 u84 84),Z1378,Z1378⟩,⟨Z2217,(R Z5814 u124 124),Z2217,Z2217⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7162,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z788,Z4286,Z788,Z788⟩,⟨(R Z1604 u96 96),(R (R Z5341 u32 32) u96 96),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2433,Z6106,Z2433,Z2433⟩,⟨Z3321,Z7296,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z293,Z3550,Z7514,Z293⟩,⟨Z1058,Z4710,Z1058,Z1058⟩,⟨(R u109 Z1908 109),(R (R (R Z5519 u32 32) u96 96) u124 124),(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨Z2665,Z6800,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z427 65),Z3755,Z7783,(R u65 Z427 65)⟩,⟨(R Z1203 u32 32),(R Z5052 u124 124),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u100 Z2069 100),(R (R (R Z5652 u32 32) u96 96) u124 124),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z2869,Z6975,Z2869,Z2869⟩⟩,⟨⟨Z646,Z3911,Z646,Z646⟩,⟨(R (R u28 (R Z1415 u12 12) 28) u32 32),(R (R Z5209 u32 32) u96 96),(R (R u28 (R Z1415 u12 12) 28) u32 32),(R (R u28 (R Z1415 u12 12) 28) u32 32)⟩,⟨Z2240,(R Z5860 u124 124),Z2240,Z2240⟩,⟨(R u121 Z3055 121),Z7193,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4428 u32 32) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1703 65),Z5373,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2463,Z6166,Z2463,Z2463⟩,⟨Z3373,Z7339,Z3373,Z3373⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3385,Z7348,(R u1 Z7 1)⟩,⟨(R u65 Z853 65),(R (R Z4435 u32 32) u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1730,Z5379,Z1730,Z1730⟩,⟨(R Z2478 u64 64),Z6218,(R Z2478 u64 64),(R Z2478 u64 64)⟩⟩,⟨⟨(R Z298 u66 66),Z3569,Z7567,(R Z298 u66 66)⟩,⟨Z1070,(R Z4910 u84 84),Z1070,Z1070⟩,⟨Z1925,Z5544,Z1925,Z1925⟩,⟨(R (R u116 (R Z2714 u84 84) 116) u124 124),Z6809,(R (R u116 (R Z2714 u84 84) 116) u124 124),(R (R u116 (R Z2714 u84 84) 116) u124 124)⟩⟩,⟨⟨Z440,Z3762,Z7798,Z440⟩,⟨Z1224,(R Z5064 u84 84),Z1224,Z1224⟩,⟨(R u100 Z2074 100),Z5714,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z2876,Z6983,Z2876,Z2876⟩⟩,⟨⟨Z657,Z3959,Z657,Z657⟩,⟨Z1455,(R (R Z5222 u32 32) u96 96),Z1455,Z1455⟩,⟨Z2248,(R Z5869 u124 124),Z2248,Z2248⟩,⟨(R u121 Z3060 121),Z7198,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3445,Z7391,(R u65 Z33 65)⟩,⟨(R (R Z914 u66 66) u84 84),(R (R (R Z4461 u32 32) u96 96) u124 124),(R (R Z914 u66 66) u84 84),(R (R Z914 u66 66) u84 84)⟩,⟨(R Z1763 u66 66),Z5409,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R u121 Z2535 121),Z6374,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 Z321 71),Z3613,Z7635,(R u71 Z321 71)⟩,⟨(R Z1101 u54 54),Z4952,(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R Z1971 u110 110),(R (R Z5599 u32 32) u96 96),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2764,Z6884,Z2764,Z2764⟩⟩,⟨⟨Z506,Z3808,Z7836,Z506⟩,⟨(R u121 Z1277 121),(R Z5104 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2136,Z5768,Z2136,Z2136⟩,⟨(R u116 Z2922 116),Z7042,(R u116 Z2922 116),(R u116 Z2922 116)⟩⟩,⟨⟨Z705,(R Z4124 u84 84),Z705,Z705⟩,⟨(R u62 Z1507 62),(R Z5266 u124 124),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u109 Z2336 109),Z6010,(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3231,Z7240,Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3489,Z7457,(R u71 (R u65 Z115 65) 71)⟩,⟨Z961,Z4566,Z961,Z961⟩,⟨(R u100 Z1846 100),(R (R Z5439 u32 32) u96 96),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u116 Z2598 116),Z6519,(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨(R u7 Z338 7),Z3670,Z7675,(R u7 Z338 7)⟩,⟨(R Z1128 u94 94),(R (R Z4985 u32 32) u96 96),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2007 71),(R (R Z5618 u32 32) u96 96),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2821,Z6909,Z2821,Z2821⟩⟩,⟨⟨(R u76 Z576 76),Z3837,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1341,(R (R (R Z5126 u32 32) u84 84) u96 96),Z1341,Z1341⟩,⟨(R Z2188 u110 110),Z5796,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u121 Z2953 121),Z7124,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z745 71),Z4239,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1590,(R Z5312 u124 124),Z1590,Z1590⟩,⟨Z2409,Z6059,Z2409,Z2409⟩,⟨(R Z3259 u125 125),Z7271,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3525,Z7487,(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z993 u52 52),Z4659,(R Z993 u52 52),(R Z993 u52 52)⟩,⟨(R u116 (R u100 Z1864 100) 116),Z5496,(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨(R u116 Z2646 116),Z6697,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u71 Z370 71),Z3713,Z7724,(R u71 Z370 71)⟩,⟨(R u71 Z1167 71),Z5017,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2052 u36 36),(R (R (R Z5641 u32 32) u96 96) u124 124),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2854,Z6941,Z2854,Z2854⟩⟩,⟨⟨(R Z621 u45 45),Z3877,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1387,(R (R Z5185 u84 84) u124 124),Z1387,Z1387⟩,⟨Z2226,(R Z5841 u124 124),Z2226,Z2226⟩,⟨Z3018,Z7171,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z802 76),Z4310,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u1 Z1672 1),(R (R Z5347 u32 32) u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u109 Z2439 109),Z6122,(R u109 Z2439 109),(R u109 Z2439 109)⟩,⟨Z3333,Z7304,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3412,Z7366,(R u1 Z15 1)⟩,⟨Z864,(R (R Z4443 u32 32) u96 96),Z864,Z864⟩,⟨(R Z1736 u36 36),Z5384,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2488,Z6278,Z2488,Z2488⟩⟩,⟨⟨(R u7 Z306 7),Z3583,Z7587,(R u7 Z306 7)⟩,⟨Z1075,(R (R Z4924 u32 32) u96 96),Z1075,Z1075⟩,⟨Z1935,Z5550,Z1935,Z1935⟩,⟨(R Z2740 u54 54),Z6817,(R Z2740 u54 54),(R Z2740 u54 54)⟩⟩,⟨⟨(R Z464 u12 12),Z3778,Z7809,(R Z464 u12 12)⟩,⟨(R (R Z1233 u84 84) u96 96),(R (R (R Z5075 u32 32) u84 84) u96 96),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨Z2083,Z5734,Z2083,Z2083⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7001,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z675,(R (R Z4071 u32 32) u96 96),Z675,Z675⟩,⟨Z1469,(R (R Z5236 u32 32) u96 96),Z1469,Z1469⟩,⟨Z2269,Z5899,Z2269,Z2269⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7218,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3451,Z7407,(R u1 Z38 1)⟩,⟨Z921,(R (R Z4466 u32 32) u96 96),Z921,Z921⟩,⟨(R Z1789 u36 36),(R Z5415 u124 124),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u121 Z2544 121),Z6386,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u71 Z326 71),Z3635,Z7639,(R u71 Z326 71)⟩,⟨Z1106,Z4959,Z1106,Z1106⟩,⟨(R Z1976 u110 110),(R (R Z5604 u32 32) u96 96),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R Z2770 u125 125),Z6888,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R Z518 u12 12),Z3822,Z7847,(R Z518 u12 12)⟩,⟨(R u28 Z1290 28),(R Z5112 u84 84),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2147,(R Z5772 u124 124),Z2147,Z2147⟩,⟨(R u57 Z2939 57),Z7064,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4139 u32 32) u84 84) u96 96),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u62 Z1519 62),Z5273,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),Z6026,(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,⟨(R Z3235 u64 64),Z7245,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨Z141,Z3500,Z7464,Z141⟩,⟨(R Z968 u84 84),Z4579,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u116 (R u100 Z1850 100) 116),Z5454,(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨Z2613,Z6610,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z342 7),Z3675,Z7697,(R u7 Z342 7)⟩,⟨(R u7 Z1137 7),(R (R (R Z4989 u32 32) u96 96) u124 124),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2016 71),(R (R Z5622 u32 32) u96 96),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2830,Z6919,Z2830,Z2830⟩⟩,⟨⟨(R u76 Z583 76),Z3858,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u28 Z1346 28),(R Z5148 u84 84),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2196,Z5803,Z2196,Z2196⟩,⟨(R u121 Z2961 121),Z7144,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z751 71),Z4254,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1595,Z5320,Z1595,Z1595⟩,⟨Z2426,Z6078,Z2426,Z2426⟩,⟨(R u126 Z3292 126),Z7278,(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩⟩,⟨⟨⟨Z267,Z3531,Z7497,Z267⟩,⟨Z1046,Z4682,Z1046,Z1046⟩,⟨Z1894,(R (R Z5511 u32 32) u96 96),Z1894,Z1894⟩,⟨Z2651,Z6751,Z2651,Z2651⟩⟩,⟨⟨(R u1 Z392 1),Z3719,Z7771,(R u1 Z392 1)⟩,⟨(R u71 Z1174 71),Z5025,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2058,(R (R (R Z5645 u32 32) u96 96) u124 124),Z2058,Z2058⟩,⟨Z2860,Z6950,Z2860,Z2860⟩⟩,⟨⟨(R u109 Z629 109),Z3881,(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R Z1391 u92 92),(R Z5191 u84 84),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2233,(R Z5848 u124 124),Z2233,Z2233⟩,⟨(R u57 Z3022 57),Z7183,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4320 u32 32) u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1689 65),(R (R Z5351 u32 32) u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2446,Z6142,Z2446,Z2446⟩,⟨Z3351,Z7326,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3422,Z7376,(R u65 Z25 65)⟩,⟨Z882,(R (R Z4450 u32 32) u96 96),Z882,Z882⟩,⟨(R u100 Z1741 100),Z5398,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R Z2502 u110 110),Z6334,(R Z2502 u110 110),(R Z2502 u110 110)⟩⟩,⟨⟨(R u7 Z312 7),Z3593,Z7601,(R u7 Z312 7)⟩,⟨Z1079,(R Z4935 u124 124),Z1079,Z1079⟩,⟨(R Z1948 u54 54),Z5571,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z2745,Z6830,Z2745,Z2745⟩⟩,⟨⟨Z472,Z3784,Z7818,Z472⟩,⟨(R u57 Z1242 57),(R Z5082 u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 (R u109 Z2115 109) 121),Z5739,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R u116 Z2909 116),Z7021,(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨Z680,Z4098,Z680,Z680⟩,⟨Z1485,(R (R Z5241 u32 32) u96 96),Z1485,Z1485⟩,⟨(R u76 Z2275 76),Z5970,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u62 Z3183 62),Z7223,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3458,Z7429,(R u1 Z43 1)⟩,⟨Z938,Z4531,Z938,Z938⟩,⟨(R u100 Z1793 100),Z5427,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R u121 Z2551 121),Z6434,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 Z330 71),Z3645,Z7662,(R u71 Z330 71)⟩,⟨Z1114,Z4972,Z1114,Z1114⟩,⟨(R u7 Z1986 7),(R (R Z5608 u32 32) u96 96),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z2806 126),Z6893,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u76 Z525 76),Z3826,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u28 Z1300 28),(R (R (R Z5117 u32 32) u84 84) u96 96),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2157,Z5776,Z2157,Z2157⟩,⟨(R u57 Z2944 57),Z7079,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4179 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1568,(R Z5283 u124 124),Z1568,Z1568⟩,⟨(R u62 Z2362 62),Z6034,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3245,Z7259,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3506,Z7470,(R (R Z165 u12 12) u36 36)⟩,⟨Z973,Z4595,Z973,Z973⟩,⟨(R u116 (R u100 Z1854 100) 116),Z5466,(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨Z2633,Z6654,Z2633,Z2633⟩⟩,⟨⟨(R u71 Z362 71),Z3690,Z7706,(R u71 Z362 71)⟩,⟨(R u7 Z1145 7),Z5007,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2022 71),(R (R Z5633 u32 32) u96 96),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2839,Z6926,Z2839,Z2839⟩⟩,⟨⟨(R (R u76 Z593 76) u92 92),Z3862,(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨(R u28 Z1351 28),(R Z5158 u84 84),(R u28 Z1351 28),(R u28 Z1351 28)⟩,⟨Z2207,Z5810,Z2207,Z2207⟩,⟨Z2965,Z7154,Z2965,Z2965⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z4264 u32 32) u96 96),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1601 u96 96),Z5333,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R u109 Z2430 109),Z6090,(R u109 Z2430 109),(R u109 Z2430 109)⟩,⟨Z3317,Z7287,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z287,Z3546,Z7508,Z287⟩,⟨Z1053,Z4694,Z1053,Z1053⟩,⟨(R u109 Z1902 109),(R (R Z5516 u32 32) u96 96),(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨Z2657,Z6789,Z2657,Z2657⟩⟩,⟨⟨(R u65 Z421 65),Z3752,Z7778,(R u65 Z421 65)⟩,⟨Z1189,(R Z5040 u124 124),Z1189,Z1189⟩,⟨Z2064,(R (R Z5649 u32 32) u96 96),Z2064,Z2064⟩,⟨Z2865,Z6965,Z2865,Z2865⟩⟩,⟨⟨(R u109 Z638 109),Z3885,(R u109 Z638 109),(R u109 Z638 109)⟩,⟨(R u28 Z1398 28),Z5198,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2237,(R Z5855 u124 124),Z2237,Z2237⟩,⟨(R u57 Z3032 57),Z7189,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u1 Z828 1),Z4408,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u65 Z1698 65),Z5369,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2456,Z6154,Z2456,Z2456⟩,⟨Z3357,Z7336,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3428,Z7382,(R u65 Z29 65)⟩,⟨Z899,(R (R Z4456 u32 32) u96 96),Z899,Z899⟩,⟨(R u100 Z1749 100),Z5403,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2507,Z6358,Z2507,Z2507⟩⟩,⟨⟨(R u7 Z317 7),Z3608,Z7623,(R u7 Z317 7)⟩,⟨Z1088,Z4945,Z1088,Z1088⟩,⟨Z1956,(R Z5582 u124 124),Z1956,Z1956⟩,⟨Z2755,Z6848,Z2755,Z2755⟩⟩,⟨⟨(R u76 Z482 76),Z3801,Z7826,(R u76 Z482 76)⟩,⟨(R u121 Z1270 121),(R (R (R Z5089 u32 32) u84 84) u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2123 121),(R Z5750 u124 124),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2914,Z7028,Z2914,Z2914⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z4110,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R (R Z5245 u32 32) u96 96) u124 124),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u100 (R u76 Z2283 76) 100),Z5994,(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,⟨(R u126 Z3201 126),Z7233,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3472,Z7440,(R u7 (R u1 Z89 1) 7)⟩,⟨Z943,Z4556,Z943,Z943⟩,⟨(R u100 Z1799 100),(R (R Z5434 u32 32) u96 96),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R (R Z2582 u52 52) u54 54),Z6474,(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩⟩,⟨⟨Z334,Z3661,Z7669,Z334⟩,⟨(R Z1123 u94 94),(R (R Z4980 u32 32) u96 96),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1993 7),(R (R Z5613 u32 32) u96 96),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z2813 126),Z6897,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z535,Z3830,Z535,Z535⟩,⟨(R (R Z1336 u92 92) u94 94),(R (R (R Z5122 u32 32) u84 84) u96 96),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R Z2183 u110 110),Z5782,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u57 Z2948 57),Z7112,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z736 71),Z4211,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1575 u32 32),(R Z5305 u124 124),(R Z1575 u32 32),(R Z1575 u32 32)⟩,⟨(R u62 Z2368 62),Z6050,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3255,Z7264,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3519,Z7479,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u28 Z981 28),(R Z4616 u124 124),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u100 Z1859 100),Z5475,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u116 Z2642 116),Z6674,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u71 Z366 71),Z3707,Z7714,(R u71 Z366 71)⟩,⟨(R u71 Z1158 71),Z5011,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2038,(R (R Z5637 u32 32) u96 96),Z2038,Z2038⟩,⟨Z2850,Z6934,Z2850,Z2850⟩⟩,⟨⟨(R (R u76 Z597 76) u92 92),Z3873,(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨Z1381,(R (R Z5176 u84 84) u124 124),Z1381,Z1381⟩,⟨Z2220,Z5815,Z2220,Z2220⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7163,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u76 Z791 76),Z4290,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1605,(R (R Z5342 u32 32) u96 96),Z1605,Z1605⟩,⟨Z2434,Z6110,Z2434,Z2434⟩,⟨Z3322,Z7298,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3551,Z7516,(R Z294 u66 66)⟩,⟨Z1060,Z4711,Z1060,Z1060⟩,⟨(R u109 Z1911 109),(R (R Z5520 u32 32) u96 96),(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨(R u116 Z2693 116),Z6801,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u65 Z428 65),Z3756,Z7787,(R u65 Z428 65)⟩,⟨Z1205,Z5053,Z1205,Z1205⟩,⟨Z2070,Z5710,Z2070,Z2070⟩,⟨Z2872,Z6976,Z2872,Z2872⟩⟩,⟨⟨Z652,Z3935,Z652,Z652⟩,⟨(R (R u28 (R Z1417 u12 12) 28) u32 32),Z5211,(R (R u28 (R Z1417 u12 12) 28) u32 32),(R (R u28 (R Z1417 u12 12) 28) u32 32)⟩,⟨Z2241,(R Z5862 u124 124),Z2241,Z2241⟩,⟨(R u121 Z3056 121),Z7194,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4430 u32 32) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1704 65),Z5375,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2469,Z6170,Z2469,Z2469⟩,⟨Z3375,Z7340,Z3375,Z3375⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41861 ok41861)
