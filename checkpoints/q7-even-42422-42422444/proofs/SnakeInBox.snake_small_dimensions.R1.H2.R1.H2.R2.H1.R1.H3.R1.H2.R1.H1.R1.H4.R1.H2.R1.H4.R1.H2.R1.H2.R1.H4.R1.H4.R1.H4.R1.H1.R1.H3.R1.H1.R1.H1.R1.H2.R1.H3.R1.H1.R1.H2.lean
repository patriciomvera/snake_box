import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s30548 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3219847) (lf 57349) (lf 57349)) (node (lf 2885984291) (lf 125351037239350) (lf 2885984291) (lf 2885984291)) (node (lf 125908377182403) (lf 9150666050922397696102) (lf 125908377182403) (lf 125908377182403)) (node (lf 13208400238713586335782) (lf 999873891047030792) (lf 13208400238713586335782) (lf 13208400238713586335782))) (node (node (lf 81000834017446539126980612) (lf 9328918618) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 90067113590792198824411146) (lf 1080966172667363386) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 927853687049044106) (lf 1130507970141470742) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 811091) (lf 6125039689778361270292) (lf 811091) (lf 811091))) (node (node (lf 3557007381) (lf 1080949679992864796) (lf 3557007381) (lf 3557007381)) (node (lf 3691421747) (lf 1144040757645852736) (lf 3691421747) (lf 3691421747)) (node (lf 14430150867) (lf 1130525563669954602) (lf 14430150867) (lf 14430150867)) (node (lf 3293443) (lf 999881587628425238) (lf 3293443) (lf 3293443))) (node (node (lf 837756402512576650) (lf 1026919677798383668) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 34638576050203) (lf 9150548947436481200212) (lf 34638576050203) (lf 34638576050203)) (node (lf 136354006221000) (lf 7010429355525432049672) (lf 136354006221000) (lf 136354006221000)) (node (lf 3350935) (lf 909818391173873702) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597587) (lf 837764098019508268) (lf 1597587) (lf 1597587)) (node (lf 99517413499043) (lf 900822184887844922) (lf 99517413499043) (lf 99517413499043)) (node (lf 14430052547) (lf 1130507969201946632) (lf 14430052547) (lf 14430052547)) (node (lf 7584161893) (lf 666609717644263436) (lf 7584161893) (lf 7584161893))) (node (node (lf 81605370723245044590002182) (lf 837755296490635292) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1351106279510409228) (lf 954875276826345536) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 990906280989769924) (lf 1130525562596212762) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 2007221) (lf 792714905257377812) (lf 2007221) (lf 2007221))) (node (node (lf 954862087519248516) (lf 1116987273641377836) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 101716973740197) (lf 9150548940839411433544) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311307415701) (lf 1103496270263746616) (lf 119311307415701) (lf 119311307415701)) (node (lf 3227927) (lf 7010510433512864399392) (lf 3227927) (lf 3227927))) (node (node (lf 88521223348365) (lf 1116991671688233012) (lf 88521223348365) (lf 88521223348365)) (node (lf 12685107373) (lf 117654858448982) (lf 12685107373) (lf 12685107373)) (node (lf 69825498701911) (lf 7969669054559328321544) (lf 69825498701911) (lf 69825498701911)) (node (lf 3342673) (lf 8781505964177399201848) (lf 3342673) (lf 3342673)))) (node (node (node (lf 10000375941) (lf 9329000502) (lf 10000375941) (lf 10000375941)) (node (lf 88859811120685952352403462) (lf 918836584605384762) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535120437257) (lf 1130493675819008012) (lf 44535120437257) (lf 44535120437257)) (node (lf 69826438324327) (lf 6272613637970259607564) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 5435957261) (lf 900805692213428252) (lf 5435957261) (lf 5435957261)) (node (lf 7449485359) (lf 1080980466318344256) (lf 7449485359) (lf 7449485359)) (node (lf 1695947) (lf 1130494776941264932) (lf 1695947) (lf 1695947)) (node (lf 136905573990584) (lf 6789122477532624715798) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 3825393673) (lf 1080958476085624876) (lf 3825393673) (lf 3825393673)) (node (lf 34638307680295) (lf 1117002666804592712) (lf 34638307680295) (lf 34638307680295)) (node (lf 14564384919) (lf 134703328591940) (lf 14564384919) (lf 14564384919)) (node (lf 3522845) (lf 6789149506826970382372) (lf 3522845) (lf 3522845))) (node (node (lf 6375612447) (lf 109955995140150) (lf 6375612447) (lf 6375612447)) (node (lf 105015844126878) (lf 7114326106) (lf 105015844126878) (lf 105015844126878)) (node (lf 53332690018337) (lf 7010501413119470108680) (lf 53332690018337) (lf 53332690018337)) (lf 3318163))) (node (node (node (lf 109960827576452) (lf 117657073008704) (lf 109960827576452) (lf 109960827576452)) (node (lf 3825606693) (lf 102261024571450) (lf 3825606693) (lf 3825606693)) (node (lf 114912455598217) (lf 1130496974890811412) (lf 114912455598217) (lf 114912455598217)) (node (lf 1144045712428351662) (lf 909804097522712588) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 14027202705) (lf 8486403079600620503068) (lf 14027202705) (lf 14027202705)) (node (lf 16040583343) (lf 136347495645248) (lf 16040583343) (lf 16040583343)) (node (lf 101553901350691461164236816) (lf 1103483074916057126) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 140204511707326) (lf 792716004769005590) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 10330573028833030733832) (lf 1116987273641721900) (lf 10330573028833030733832) (lf 10330573028833030733832)) (node (lf 8120639543) (lf 1144026463994593356) (lf 8120639543) (lf 8120639543)) (node (lf 53332287332425) (lf 5903588682303826657288) (lf 53332287332425) (lf 53332287332425)) (node (lf 3391797) (lf 6789167522324991524902) (lf 3391797) (lf 3391797))) (node (node (lf 14966841503) (lf 112156226453558) (lf 14966841503) (lf 14966841503)) (node (lf 15235326147) (lf 126450951569504) (lf 15235326147) (lf 15235326147)) (node (lf 1876069) (lf 8781442887394336833544) (lf 1876069) (lf 1876069)) (lf 3457387)))) (node (node (node (node (lf 286739) (lf 85771235541020) (lf 286739) (lf 286739)) (node (lf 12013838499) (lf 139646433230902) (lf 12013838499) (lf 12013838499)) (node (lf 117111478853765) (lf 9372063014101892137072) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040911015) (lf 5903624713299868942348) (lf 16040911015) (lf 16040911015))) (node (node (lf 112710479126669) (lf 136348770959456) (lf 112710479126669) (lf 112710479126669)) (node (lf 102816082665643) (lf 9372062984415078187066) (lf 102816082665643) (lf 102816082665643)) (node (lf 44535388921925) (lf 1130525562327777302) (lf 44535388921925) (lf 44535388921925)) (node (lf 2007267) (lf 7010483405318030360596) (lf 2007267) (lf 2007267))) (node (node (lf 99516339626131) (lf 9150611967044938924060) (lf 99516339626131) (lf 99516339626131)) (node (lf 12148170915) (lf 1117024657037197376) (lf 12148170915) (lf 12148170915)) (node (lf 14430134419) (lf 1130507971886301232) (lf 14430134419) (lf 14430134419)) (node (lf 3514795) (lf 6789122479731647971354) (lf 3514795) (lf 3514795))) (node (node (lf 15944730714125) (lf 1144013269854847028) (lf 15944730714125) (lf 15944730714125)) (node (lf 1414162721943142426) (lf 1117009263874228308) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1558297154224275530) (lf 7969660047360073564168) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3547567) (lf 7453313361573549899818) (lf 3547567) (lf 3547567)))) (node (node (node (lf 872488965) (lf 1144008872681259052) (lf 872488965) (lf 872488965)) (node (lf 125906229502117) (lf 102260621705274) (lf 125906229502117) (lf 125906229502117)) (node (lf 14430101699) (lf 1130517864806744072) (lf 14430101699) (lf 14430101699)) (node (lf 8121098345) (lf 7231799293808627335180) (lf 8121098345) (lf 8121098345))) (node (node (lf 1695889) (lf 85767947206684) (lf 1695889) (lf 1695889)) (node (lf 103915728511141) (lf 1026932871938015296) (lf 103915728511141) (lf 103915728511141)) (node (lf 990906280989720716) (lf 1130494776672829472) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 8523800679) (lf 828743702276407316) (lf 8523800679) (lf 8523800679))) (node (node (lf 10604437650) (lf 7527109346167288709164) (lf 10604437650) (lf 10604437650)) (node (lf 103916265447589) (lf 1117002666804461640) (lf 103916265447589) (lf 103916265447589)) (node (lf 9002984002601856041108) (lf 1130534360702631992) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3375385) (lf 792721502327144480) (lf 3375385) (lf 3375385))) (node (node (lf 121506840682637) (lf 900822184887795766) (lf 121506840682637) (lf 121506840682637)) (node (lf 12684992669) (lf 1035945568885276758) (lf 12684992669) (lf 12684992669)) (node (lf 105785658228184424395685918) (lf 6051252706886319079432) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3473749) (lf 7969903268128231079992) (lf 3473749) (lf 3473749)))) (node (node (node (lf 13221666949) (lf 102263910039610) (lf 13221666949) (lf 13221666949)) (node (lf 15436464295) (lf 8855355991966666555450) (lf 15436464295) (lf 15436464295)) (node (lf 57730333810761) (lf 1103483073171226636) (lf 57730333810761) (lf 57730333810761)) (node (lf 110621361578709332299202606) (lf 7010501415318493364236) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 3288604689) (lf 85768349941788) (lf 3288604689) (lf 3288604689)) (node (lf 4228243495) (lf 117654187327552) (lf 4228243495) (lf 4228243495)) (node (lf 1958095) (lf 1130507971080994852) (lf 1958095) (lf 1958095)) (node (lf 2056381) (lf 7010501420816051503126) (lf 2056381) (lf 2056381))) (node (node (lf 3825475605) (lf 900814489917128748) (lf 3825475605) (lf 3825475605)) (node (lf 93696104730989123407855654) (lf 954875277631717452) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 999917878962176150) (lf 1130525565817438282) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3260711) (lf 7010528450110397169700) (lf 3260711) (lf 3260711))) (node (node (lf 4228112407) (lf 6040322102) (lf 4228112407) (lf 4228112407)) (node (lf 139650795946142) (lf 1117018059967332442) (lf 139650795946142) (lf 139650795946142)) (node (lf 6510288977) (lf 6494001586253917896712) (lf 6510288977) (lf 6510288977)) (lf 3424613))) (node (node (node (lf 221195) (lf 131950724382784) (lf 221195) (lf 221195)) (node (lf 7046897701) (lf 1026922976333529146) (lf 7046897701) (lf 7046897701)) (node (lf 1663051) (lf 1130514567077117972) (lf 1663051) (lf 1663051)) (node (lf 7584210993) (lf 6789077440436839301140) (lf 7584210993) (lf 7584210993))) (node (node (lf 1812127763) (lf 9150503880653881835548) (lf 1812127763) (lf 1812127763)) (node (lf 4362477613) (lf 7114326080) (lf 4362477613) (lf 4362477613)) (node (lf 132505178579145) (lf 1130517866820010022) (lf 132505178579145) (lf 132505178579145)) (node (lf 1040497) (lf 8191183113528157863958) (lf 1040497) (lf 1040497))) (node (node (lf 50031738740763) (lf 98960341909556) (lf 50031738740763) (lf 50031738740763)) (node (lf 66524816023605) (lf 1080976068271931468) (lf 66524816023605) (lf 66524816023605)) (node (lf 5973385289) (lf 6493884492663606050824) (lf 5973385289) (lf 5973385289)) (node (lf 3522869) (lf 792724800862027814) (lf 3522869) (lf 3522869))) (node (node (lf 6509830173) (lf 1144026463994478646) (lf 6509830173) (lf 6509830173)) (node (lf 14161633475) (lf 131948912394336) (lf 14161633475) (lf 14161633475)) (node (lf 13134550210374361710628) (lf 7231979435594699227144) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3482023)))) (node (node (node (node (lf 1138821) (lf 954848892238331932) (lf 1138821) (lf 1138821)) (node (lf 15235080355) (lf 1117019159478976566) (lf 15235080355) (lf 15235080355)) (node (lf 125907840311429) (lf 1130488177992351752) (lf 125907840311429) (lf 125907840311429)) (node (lf 57731273498697) (lf 6493920523659648335884) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 112711552966797) (lf 7527046286976412385308) (lf 112711552966797) (lf 112711552966797)) (node (lf 837765199746654346) (lf 109957203165248) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1495239061920104516) (lf 1130493676758532122) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 2056371) (lf 6272631656766815633428) (lf 2056371) (lf 2056371))) (node (node (lf 117108525670533) (lf 1144000075715657756) (lf 117108525670533) (lf 117108525670533)) (node (lf 837768498751226002) (lf 8412634141893413404744) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1531272257522516036) (lf 1130522265537675312) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3244301) (lf 828747000811290650) (lf 3244301) (lf 3244301))) (node (node (lf 1279038238836817932) (lf 9150503893848021368884) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 105015911211163) (lf 1080980466318442580) (lf 105015911211163) (lf 105015911211163)) (node (lf 14832804045) (lf 6051207670890045292552) (lf 14832804045) (lf 14832804045)) (node (lf 3195211) (lf 828759095439196208) (lf 3195211) (lf 3195211)))) (node (node (node (lf 2483134469) (lf 1116991672963498036) (lf 2483134469) (lf 2483134469)) (node (lf 1026919682631049378) (lf 102261695447098) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 117661570236610) (lf 137997836943368) (lf 117661570236610) (lf 117661570236610)) (node (lf 61030076604459) (lf 5903651734897633214476) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1433759) (lf 1144000075715231772) (lf 1433759) (lf 1433759)) (node (lf 792728653582860428) (lf 1117004865827602496) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7449747535) (lf 1130504672277626912) (lf 7449747535) (lf 7449747535)) (node (lf 7986798647) (lf 7453367392674450538516) (lf 7986798647) (lf 7986798647))) (node (node (lf 117658348609682) (lf 9150422824656682041388) (lf 117658348609682) (lf 117658348609682)) (node (lf 9002857885867424759972) (lf 109958277103688) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 52232775720983) (lf 1130522266477199422) (lf 52232775720983) (lf 52232775720983)) (node (lf 3162395) (lf 7969822190140798730272) (lf 3162395) (lf 3162395))) (node (node (lf 8117414157133615939732) (lf 102260621656118) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 69823350956087) (lf 1144031961552781398) (lf 69823350956087) (lf 69823350956087)) (node (lf 139652943757518) (lf 7010483398720960593928) (lf 139652943757518) (lf 139652943757518)) (node (lf 3408215) (lf 882809987549134910) (lf 3408215) (lf 3408215)))) (node (node (node (lf 188423) (lf 102263910301754) (lf 188423) (lf 188423)) (node (lf 2617548809) (lf 954865382027067450) (lf 2617548809) (lf 2617548809)) (node (lf 99135754527527676485861384) (lf 1130525561656688652) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 140203907735759) (lf 7010528436916257636364) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10805715085) (lf 1080949679992602652) (lf 10805715085) (lf 10805715085)) (node (lf 11879702695) (lf 1080981565829988416) (lf 11879702695) (lf 11879702695)) (node (lf 53331750395977) (lf 1130517866685792292) (lf 53331750395977) (lf 53331750395977)) (node (lf 137455329837244) (lf 6789149499130388987926) (lf 137455329837244) (lf 137455329837244))) (node (node (lf 5973155861) (lf 8855392013067104190508) (lf 5973155861) (lf 5973155861)) (node (lf 1515577) (lf 8412679180088710447180) (lf 1515577) (lf 1515577)) (node (lf 66526426882133) (lf 138002668781648) (lf 66526426882133) (lf 66526426882133)) (node (lf 3522857) (lf 8781442902787499622436) (lf 3522857) (lf 3522857))) (node (node (lf 10805829783) (lf 7114063926) (lf 10805829783) (lf 10805829783)) (node (lf 4362592305) (lf 139646433312858) (lf 4362592305) (lf 4362592305)) (node (lf 7181475939) (lf 8191102041038283653128) (lf 7181475939) (lf 7181475939)) (lf 3359079))) (node (node (node (lf 1269899) (lf 1080973871060746312) (lf 1269899) (lf 1269899)) (node (lf 7046832137) (lf 1116994970223116346) (lf 7046832137) (lf 7046832137)) (node (lf 58829979623499) (lf 1130488178931875862) (lf 58829979623499) (lf 58829979623499)) (node (lf 16175186128) (lf 675621314945531924) (lf 16175186128) (lf 16175186128))) (node (node (lf 14161191059) (lf 9150548916650155622428) (lf 14161191059) (lf 14161191059)) (node (lf 132503030849709) (lf 1035953265466703936) (lf 132503030849709) (lf 132503030849709)) (node (lf 1080978823360118984) (lf 1130534359494672422) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 991329) (lf 855766399552307222) (lf 991329) (lf 991329))) (node (node (lf 85232590957989897410068490) (lf 837768493180338228) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 8120705081) (lf 8855464088253328293964) (lf 8120705081) (lf 8120705081)) (node (lf 8120901705) (lf 630578721601978376) (lf 8120901705) (lf 8120901705)) (node (lf 3522871) (lf 7674674288259443916838) (lf 3522871) (lf 3522871))) (node (node (lf 87046201075363972919820304) (lf 1144030862041055286) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 55530505183301) (lf 1144046255204073568) (lf 55530505183301) (lf 55530505183301)) (node (lf 134155788370116) (lf 7674728314962298044424) (lf 134155788370116) (lf 134155788370116)) (lf 3506547)))) (node (node (node (node (lf 1204363) (lf 1026906486276390940) (lf 1204363) (lf 1204363)) (node (lf 3557138469) (lf 139646433312822) (lf 3557138469) (lf 3557138469)) (node (lf 8412634141899923931268) (lf 1130496974085505032) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7584161895) (lf 7453151215494289850380) (lf 7584161895) (lf 7584161895))) (node (node (lf 7527046286980976582794) (lf 9371720694350722990108) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 26941055131685) (lf 109958276907072) (lf 26941055131685) (lf 26941055131685)) (node (lf 121510062301381) (lf 1130504671874973722) (lf 121510062301381) (lf 121510062301381)) (node (lf 1126034062429536434) (lf 6789149498030877360148) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 954848892909928580) (lf 837764092583657516) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11363446580124630417428) (lf 9150539933640156676168) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 121510599237843) (lf 1103486374658949176) (lf 121510599237843) (lf 121510599237843)) (node (lf 3244303) (lf 8191093047033168429088) (lf 3244303) (lf 3244303))) (node (node (lf 121506840682651) (lf 98962489688116) (lf 121506840682651) (lf 121506840682651)) (node (lf 9224227824150619963546) (lf 9150621005030519259220) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1826911) (lf 7010438362724686807048) (lf 1826911) (lf 1826911)) (node (lf 3178833) (lf 7674701319752812838968) (lf 3178833) (lf 3178833)))) (node (node (node (lf 9463472261) (lf 112159514787894) (lf 9463472261) (lf 9463472261)) (node (lf 1026919682631049348) (lf 900822186095870010) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 126458200178882) (lf 1130485979237498892) (lf 126458200178882) (lf 126458200178882)) (node (lf 1957999) (lf 6789095450437302304780) (lf 1957999) (lf 1957999))) (node (node (lf 1187857) (lf 837755299040804892) (lf 1187857) (lf 1187857)) (node (lf 1433647) (lf 116554675683392) (lf 1433647) (lf 1433647)) (node (lf 14027448523) (lf 1130517866417356832) (lf 14027448523) (lf 14027448523)) (node (lf 8120901689) (lf 5903651740395191353366) (lf 8120901689) (lf 8120901689))) (node (node (lf 5972877333) (lf 954857684640202796) (lf 5972877333) (lf 5972877333)) (node (lf 9002857885867424645268) (lf 8486529204579442917448) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 122610110882003) (lf 1130534361105285182) (lf 122610110882003) (lf 122610110882003)) (node (lf 3293467) (lf 855771897110446112) (lf 3293467) (lf 3293467))) (node (node (lf 1302559) (lf 102261695397942) (lf 1302559) (lf 1302559)) (node (lf 96114251527134608856825886) (lf 9150666042126304673878) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1144036915261587614) (lf 6125057697579801018376) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 3440987) (lf 7969930296323065118788) (lf 3440987) (lf 3440987)))) (node (node (node (lf 4899086345) (lf 1116994971498381370) (lf 4899086345) (lf 4899086345)) (node (lf 7046832167) (lf 963872580879171642) (lf 7046832167) (lf 7046832167)) (node (lf 14564335817) (lf 1130488178797658132) (lf 14564335817) (lf 14564335817)) (node (lf 1144046262788341966) (lf 7231952416195958210572) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 11879456905) (lf 7896107269240841109532) (lf 11879456905) (lf 11879456905)) (node (lf 12819226795) (lf 125351037190208) (lf 12819226795) (lf 12819226795)) (node (lf 101553310987325458780586000) (lf 137999715991588) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8523604031) (lf 7969741119849947774998) (lf 8523604031) (lf 8523604031))) (node (node (lf 5973155849) (lf 1116987273641672748) (lf 5973155849) (lf 5973155849)) (node (lf 66524279136309) (lf 112156629221452) (lf 66524279136309) (lf 66524279136309)) (node (lf 6510288983) (lf 1130534363252768862) (lf 6510288983) (lf 6510288983)) (node (lf 3309867) (lf 855774096133701668) (lf 3309867) (lf 3309867))) (node (node (lf 12819095707) (lf 109957605818422) (lf 12819095707) (lf 12819095707)) (node (lf 5033730115) (lf 125351439925344) (lf 5033730115) (lf 5033730115)) (node (lf 15369789603) (lf 6789194527430081380360) (lf 15369789603) (lf 15369789603)) (lf 3228009))) (node (node (node (lf 24740152582149) (lf 116557561462868) (lf 24740152582149) (lf 24740152582149)) (node (lf 10920940896786848202760) (lf 1035930175990972474) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 99740291179273090748661770) (lf 1130496975025029142) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16174940336) (lf 6272586620770541846548) (lf 16174940336) (lf 16174940336))) (node (node (lf 12013756563) (lf 1144000075715526684) (lf 12013756563) (lf 12013756563)) (node (lf 1080961229026328720) (lf 1144039658134208576) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1728595) (lf 1130511270018580522) (lf 1728595) (lf 1728595)) (node (lf 794689) (lf 7674755344256643710998) (lf 794689) (lf 794689))) (node (node (lf 6862900449933387776138) (lf 954862082686713908) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 16644513972) (lf 9150666036628746534988) (lf 16644513972) (lf 16644513972)) (node (lf 136903762026697) (lf 6051198663690790535176) (lf 136903762026697) (lf 136903762026697)) (node (lf 3506491) (lf 8781478932684030279718) (lf 3506491) (lf 3506491))) (node (node (lf 88521290514576) (lf 1144031961552699446) (lf 88521290514576) (lf 88521290514576)) (node (lf 117111478853827) (lf 1117018059967381604) (lf 117111478853827) (lf 117111478853827)) (node (lf 1892455) (lf 909801898499457032) (lf 1892455) (lf 1892455)) (lf 3449251))))) (node (node (node (node (node (lf 548869) (lf 3416479) (lf 548869) (lf 548869)) (node (lf 2886000675) (lf 7114326070) (lf 2886000675) (lf 2886000675)) (node (lf 117111747322053) (lf 9372063008604333998182) (lf 117111747322053) (lf 117111747322053)) (node (lf 16040911075) (lf 1071931485487693832) (lf 16040911075) (lf 16040911075))) (node (node (lf 81000834017453136398098442) (lf 9329000538) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 90068884478223274941366282) (lf 1116994970223198266) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 113263389532298) (lf 1130514567211335702) (lf 113263389532298) (lf 113263389532298)) (node (lf 811059) (lf 6272613642368306118676) (lf 811059) (lf 811059))) (node (node (lf 5704491029) (lf 1116978477548699676) (lf 5704491029) (lf 5704491029)) (node (lf 3959857203) (lf 131948912394304) (lf 3959857203) (lf 3959857203)) (node (lf 14295916739) (lf 138000118644778) (lf 14295916739) (lf 14295916739)) (node (lf 3318163) (lf 6051252716781923729434) (lf 3318163) (lf 3318163))) (node (node (lf 1286173) (lf 98963160563764) (lf 1286173) (lf 1286173)) (node (lf 32439015923739) (lf 9371909876321398472788) (lf 32439015923739) (lf 32439015923739)) (node (lf 136354006204616) (lf 7231790284410349322248) (lf 136354006204616) (lf 136354006204616)) (node (lf 3375425) (lf 972868785957175334) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1597603) (lf 94567328645164) (lf 1597603) (lf 1597603)) (node (lf 125905692565667) (lf 918836583665762362) (lf 125905692565667) (lf 125905692565667)) (node (lf 15503794371) (lf 1103489669972656136) (lf 15503794371) (lf 15503794371)) (node (lf 66527500738633) (lf 8781316788803793485836) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1187979) (lf 85766202376220) (lf 1187979) (lf 1187979)) (node (lf 97318390292645) (lf 963882476215304256) (lf 97318390292645) (lf 97318390292645)) (node (lf 936861435992506508) (lf 137999044902938) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 8121147495) (lf 7010591491709087449108) (lf 8121147495) (lf 8121147495))) (node (node (lf 1237015) (lf 1144008871808253996) (lf 1237015) (lf 1237015)) (node (lf 101716973740181) (lf 9371909869724328706120) (lf 101716973740181) (lf 101716973740181)) (node (lf 121510330671253) (lf 1103500668310323256) (lf 121510330671253) (lf 121510330671253)) (node (lf 3277079) (lf 8191102054232423186464) (lf 3277079) (lf 3277079))) (node (node (lf 103914654638229) (lf 9150611980239078457396) (lf 103914654638229) (lf 103914654638229)) (node (lf 12685107357) (lf 1117010363385856086) (lf 12685107357) (lf 12685107357)) (node (lf 69825364451415) (lf 675614717875765256) (lf 69825364451415) (lf 69825364451415)) (node (lf 3375445) (lf 7453367412465659838520) (lf 3375445) (lf 3375445)))) (node (node (node (lf 11074117765) (lf 131950724382774) (lf 11074117765) (lf 11074117765)) (node (lf 11678310562) (lf 918836585008037946) (lf 11678310562) (lf 11678310562)) (node (lf 57730333745221) (lf 1130494775330652172) (lf 57730333745221) (lf 57730333745221)) (node (lf 69826438324303) (lf 6789122472035066576908) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 2214731785) (lf 954848888547180572) (lf 2214731785) (lf 2214731785)) (node (lf 3154468903) (lf 1117009263874179136) (lf 3154468903) (lf 3154468903)) (node (lf 14966972619) (lf 1130496975964553252) (lf 14966972619) (lf 14966972619)) (node (lf 2089211) (lf 7010483406417541988374) (lf 2089211) (lf 2089211))) (node (node (lf 5972877321) (lf 1116987273641459756) (lf 5972877321) (lf 5972877321)) (node (lf 34638307581975) (lf 9150666034429723279432) (lf 34638307581975) (lf 34638307581975)) (node (lf 14967038163) (lf 1130534361507938372) (lf 14967038163) (lf 14967038163)) (node (lf 3178785) (lf 7453232293481722200100) (lf 3178785) (lf 3178785))) (node (node (lf 2080595991) (lf 112155286831158) (lf 2080595991) (lf 2080595991)) (node (lf 139650796044462) (lf 131948912312410) (lf 139650796044462) (lf 139650796044462)) (node (lf 6510338129) (lf 7453223270889304653832) (lf 6510338129) (lf 6510338129)) (lf 3514795))) (node (node (node (lf 13422895236) (lf 9328918592) (lf 13422895236) (lf 13422895236)) (node (lf 3288637449) (lf 102261695660090) (lf 3288637449) (lf 3288637449)) (node (lf 119310502109321) (lf 1130500273425743892) (lf 119310502109321) (lf 119310502109321)) (node (lf 1974385) (lf 5682272796012252938260) (lf 1974385) (lf 1974385))) (node (node (lf 7674638256168252833928) (lf 900805694495195164) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8781505959783715651750) (lf 139646433181760) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912858317001) (lf 1130504672680280102) (lf 114912858317001) (lf 114912858317001)) (node (lf 140204511576254) (lf 7010591492808599076886) (lf 140204511576254) (lf 140204511576254))) (node (node (lf 1269787) (lf 1144008871808598060) (lf 1269787) (lf 1269787)) (node (lf 8120639543) (lf 1026932871938179148) (lf 8120639543) (lf 8120639543)) (node (lf 66526963769429) (lf 6051162634893771505672) (lf 66526963769429) (lf 66526963769429)) (node (lf 3424565) (lf 6789194543922755797030) (lf 3424565) (lf 3424565))) (node (node (lf 8191210140627843104918) (lf 112156629106742) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1663171) (lf 1080990361923141728) (lf 1663171) (lf 1663171)) (node (lf 57731139018789) (lf 7010591485112017682440) (lf 57731139018789) (lf 57731139018789)) (lf 3285391)))) (node (node (node (node (lf 548883) (lf 837755301926486044) (lf 548883) (lf 548883)) (node (lf 15235063971) (lf 1117018059967332406) (lf 15235063971) (lf 15235063971)) (node (lf 125907571875973) (lf 1130480481410842632) (lf 125907571875973) (lf 125907571875973)) (node (lf 130857387704486) (lf 6051198665889813790732) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 112711552868493) (lf 139647305891936) (lf 112711552868493) (lf 112711552868493)) (node (lf 102815948431523) (lf 918844280247222336) (lf 102815948431523) (lf 102815948431523)) (node (lf 44535388921869) (lf 137998776467478) (lf 44535388921869) (lf 44535388921869)) (node (lf 2007219) (lf 7453205263087864905748) (lf 2007219) (lf 2007219))) (node (node (lf 117108525670547) (lf 9150620974244193681436) (lf 117108525670547) (lf 117108525670547)) (node (lf 12148170899) (lf 1144046255204073536) (lf 12148170899) (lf 12148170899)) (node (lf 963886882651390098) (lf 1130511270421233712) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 3547567) (lf 7010483408616565243930) (lf 3547567) (lf 3547567))) (node (node (lf 18143888187405) (lf 900818887963639860) (lf 18143888187405) (lf 18143888187405)) (node (lf 105016045559979) (lf 1026937269984690260) (lf 105016045559979) (lf 105016045559979)) (node (lf 1558297154224275482) (lf 8191020976244990836744) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3227973) (lf 828755796904312874) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1409359877) (lf 98965375156276) (lf 1409359877) (lf 1409359877)) (node (lf 125905692565637) (lf 102261024358458) (lf 125905692565637) (lf 125905692565637)) (node (lf 15503843523) (lf 1130522262853320712) (lf 15503843523) (lf 15503843523)) (node (lf 7584161865) (lf 7453160222693544607756) (lf 7584161865) (lf 7584161865))) (node (node (lf 1302667) (lf 85768349859868) (lf 1302667) (lf 1302667)) (node (lf 97318390243469) (lf 1035940071326974016) (lf 97318390243469) (lf 97318390243469)) (node (lf 1695823) (lf 1130496975696117792) (lf 1695823) (lf 1695823)) (node (lf 8523800663) (lf 7231979442191768993812) (lf 8523800663) (lf 8523800663))) (node (node (lf 117658348609682) (lf 837764094731173932) (lf 117658348609682) (lf 117658348609682)) (node (lf 103916265447573) (lf 1144024264971337800) (lf 103916265447573) (lf 103916265447573)) (node (lf 9003002017000365523092) (lf 1130511271360757822) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3408153) (lf 7010591498306157215776) (lf 3408153) (lf 3408153))) (node (node (lf 121506572181645) (lf 918836583665713206) (lf 121506572181645) (lf 121506572181645)) (node (lf 1564735) (lf 117654858498134) (lf 1564735) (lf 1564735)) (node (lf 105785658223678075989245982) (lf 6125039683181291503624) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3490133) (lf 909828286778523704) (lf 3490133) (lf 3490133)))) (node (node (node (lf 13221798021) (lf 918836587893719098) (lf 13221798021) (lf 13221798021)) (node (lf 126455515504802) (lf 9150503897146556252218) (lf 126455515504802) (lf 126455515504802)) (node (lf 48933703852041) (lf 1130507969470382092) (lf 48933703852041) (lf 48933703852041)) (node (lf 140203907735783) (lf 6494001588452941152268) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 5436088337) (lf 1026906483658850332) (lf 5436088337) (lf 5436088337)) (node (lf 7449468967) (lf 1026938369496236096) (lf 7449468967) (lf 7449468967)) (node (lf 16040845519) (lf 1103489671851704356) (lf 16040845519) (lf 16040845519)) (node (lf 2007261) (lf 7453223278585886048278) (lf 2007261) (lf 2007261))) (node (node (lf 5972959253) (lf 918828888023990316) (lf 5972959253) (lf 5972959253)) (node (lf 93696104730989123407855638) (lf 8412670172889455689804) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1777753) (lf 138002266128458) (lf 1777753) (lf 1777753)) (node (lf 3309863) (lf 6789194542823244169252) (lf 3309863) (lf 3309863))) (node (node (lf 6375596055) (lf 6442975286) (lf 6375596055) (lf 6375596055)) (node (lf 1144019321196232862) (lf 1080990361923141722) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 53332287299617) (lf 6789149491433807593480) (lf 53332287299617) (lf 53332287299617)) (lf 3457381))) (node (node (node (lf 352267) (lf 136348770959424) (lf 352267) (lf 352267)) (node (lf 7046733833) (lf 1035930175722487866) (lf 7046733833) (lf 7046733833)) (node (lf 50033081294923) (lf 1130517865612050452) (lf 50033081294923) (lf 50033081294923)) (node (lf 62129856716849) (lf 7010438369321756573716) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10134659219) (lf 954848889352650780) (lf 10134659219) (lf 10134659219)) (node (lf 7583703085) (lf 131948912312384) (lf 7583703085) (lf 7583703085)) (node (lf 114912724066449) (lf 1130522264866586662) (lf 114912724066449) (lf 114912724066449)) (node (lf 1040481) (lf 828744801788035094) (lf 1040481) (lf 1040481))) (node (node (lf 85231410240267290920763402) (lf 900818886352879668) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 466997) (lf 1117004865827766348) (lf 466997) (lf 466997)) (node (lf 8120901717) (lf 7231754255613330292744) (lf 8120901717) (lf 8120901717)) (node (lf 3359031) (lf 7010591501604692099110) (lf 3359031) (lf 3359031))) (node (node (lf 53330676293661) (lf 116554675683382) (lf 53330676293661) (lf 53330676293661)) (node (lf 15235375299) (lf 136347495776352) (lf 15235375299) (lf 15235375299)) (node (lf 1603336999258325028) (lf 8191210127429340741640) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3359091)))) (node (node (node (node (lf 1204357) (lf 963856091493089308) (lf 1204357) (lf 1204357)) (node (lf 12013887651) (lf 1144040757645852726) (lf 12013887651) (lf 12013887651)) (node (lf 125908377182341) (lf 1130491476527284232) (lf 125908377182341) (lf 125908377182341)) (node (lf 7047274597) (lf 6789068428839538032652) (lf 7047274597) (lf 7047274597))) (node (node (lf 6346382602072256233604) (lf 7822194192156302082076) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 837764100167843978) (lf 109957605818432) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1495237412451287052) (lf 1130494776270176282) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1859795) (lf 6493992585651732906004) (lf 1859795) (lf 1859795))) (node (node (lf 117110136348821) (lf 9372026939125384740892) (lf 117110136348821) (lf 117110136348821)) (node (lf 1482805) (lf 918844282260521032) (lf 1482805) (lf 1482805)) (node (lf 1531272257522515988) (lf 1130525564072607792) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3326221) (lf 6125057710773940551712) (lf 3326221) (lf 3326221))) (node (node (lf 1279039888305586188) (lf 954862083492184116) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 102816351084699) (lf 1117009263874277460) (lf 102816351084699) (lf 102816351084699)) (node (lf 14832803997) (lf 6124994647185017716744) (lf 14832803997) (lf 14832803997)) (node (lf 3375437) (lf 855780693203468336) (lf 3375437) (lf 3375437)))) (node (node (node (lf 4630618117) (lf 102258474139655) (lf 4630618117) (lf 4630618117)) (node (lf 1026915284114751620) (lf 1080966172667019322) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 126457663258818) (lf 1130534357481406472) (lf 126457663258818) (lf 126457663258818)) (node (lf 1630363545429098570) (lf 6051225687487578062860) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1695903) (lf 837755296893321244) (lf 1695903) (lf 1695903)) (node (lf 846773498580123788) (lf 1144026463994478656) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 6375989323) (lf 1130507970812559392) (lf 6375989323) (lf 6375989323)) (node (lf 7986667575) (lf 7674728321559367811092) (lf 7986667575) (lf 7986667575))) (node (node (lf 2214780949) (lf 9371783753541599313964) (lf 2214780949) (lf 2214780949)) (node (lf 9002857885867424759956) (lf 1080973869248675912) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12618104422856315822162) (lf 1130525565012131902) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 3195163) (lf 828750299346173984) (lf 3195163) (lf 3195163))) (node (node (lf 8117414157133615939724) (lf 102261024309302) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 69823216705591) (lf 9150611998930776129622) (lf 69823216705591) (lf 69823216705591)) (node (lf 122609909481630) (lf 7969714090555602108424) (lf 122609909481630) (lf 122609909481630)) (node (lf 3424599) (lf 972881980096708670) (lf 3424599) (lf 3424599)))) (node (node (node (lf 319495) (lf 1026922978950807610) (lf 319495) (lf 319495)) (node (lf 7046750245) (lf 8855392020763685584954) (lf 7046750245) (lf 7046750245)) (node (lf 14027399365) (lf 137998105378828) (lf 14027399365) (lf 14027399365)) (node (lf 140203907735727) (lf 7010555458514021908492) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 11879456909) (lf 1116978477548437532) (lf 11879456909) (lf 11879456909)) (node (lf 12819243183) (lf 1117010363385823296) (lf 12819243183) (lf 12819243183)) (node (lf 62127843418185) (lf 1103500666968145956) (lf 62127843418185) (lf 62127843418185)) (node (lf 2089087) (lf 7010510428015306260502) (lf 2089087) (lf 2089087))) (node (node (lf 3825475593) (lf 963864884700430380) (lf 3825475593) (lf 3825475593)) (node (lf 35737953558581) (lf 8855401037858544992332) (lf 35737953558581) (lf 35737953558581)) (node (lf 5973401685) (lf 1130534362313244752) (lf 5973401685) (lf 5973401685)) (node (lf 3195179) (lf 7010591500505180471332) (lf 3195179) (lf 3195179))) (node (node (lf 12819112095) (lf 131948912050230) (lf 12819112095) (lf 12819112095)) (node (lf 4362592289) (lf 1144046255204073562) (lf 4362592289) (lf 4362592289)) (node (lf 7181492323) (lf 747672311913824264) (lf 7181492323) (lf 7181492323)) (lf 3408231))) (node (node (node (lf 1400971) (lf 112159514902604) (lf 1400971) (lf 1400971)) (node (lf 7046897673) (lf 1144016568389992506) (lf 7046897673) (lf 7046897673)) (node (lf 58829979639883) (lf 1130491477466808342) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175186096) (lf 5903651739295679725588) (lf 16175186096) (lf 16175186096))) (node (node (lf 10403111059) (lf 85768350154780) (lf 10403111059) (lf 10403111059)) (node (lf 132503030833297) (lf 125351439925312) (lf 132503030833297) (lf 132503030833297)) (node (lf 941365585509941392) (lf 1130500274902138922) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 991297) (lf 7453367393773962166294) (lf 991297) (lf 991297))) (node (node (lf 87421711769747) (lf 9150422829054728552500) (lf 87421711769747) (lf 87421711769747)) (node (lf 1515700) (lf 9150611993433217990732) (lf 1515700) (lf 1515700)) (node (lf 119311441764553) (lf 5534689829625983565832) (lf 119311441764553) (lf 119311441764553)) (node (lf 3359035) (lf 7969822193439333613606) (lf 3359035) (lf 3359035))) (node (node (lf 88521290514576) (lf 117654187327542) (lf 88521290514576) (lf 88521290514576)) (node (lf 55531042054213) (lf 1144050653250650208) (lf 55531042054213) (lf 55531042054213)) (node (lf 134155788370084) (lf 7969876220142187741192) (lf 134155788370084) (lf 134155788370084)) (lf 3539315)))) (node (node (node (node (lf 1335435) (lf 1116978478823964700) (lf 1335435) (lf 1335435)) (node (lf 6778363941) (lf 1117024657037197366) (lf 6778363941) (lf 6778363941)) (node (lf 8412670170696942895236) (lf 1130500272620437512) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8121032807) (lf 7674512144379207122956) (lf 8121032807) (lf 8121032807))) (node (node (lf 7527046286980775231620) (lf 810733699129049116) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 26941055131661) (lf 1080973869248479296) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724033677) (lf 1130507970409906202) (lf 114912724033677) (lf 114912724033677)) (node (lf 2040053) (lf 7010510426915794632724) (lf 2040053) (lf 2040053))) (node (node (lf 954862087519248530) (lf 94562295398444) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1387137825643986964) (lf 963880277460566088) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 119311307530437) (lf 1130507972423172152) (lf 119311307530437) (lf 119311307530437)) (node (lf 3260687) (lf 738678306798600224) (lf 3260687) (lf 3260687))) (node (node (lf 86322065875085) (lf 1116991671688183860) (lf 86322065875085) (lf 86322065875085)) (node (lf 9224218816401005428890) (lf 1080980466318524500) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 53332690034775) (lf 7231799291609604079624) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211601) (lf 7969849224932702535736) (lf 3211601) (lf 3211601)))) (node (node (node (lf 10000343173) (lf 9328869430) (lf 10000343173) (lf 10000343173)) (node (lf 1368103) (lf 900822186498523194) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 1130488178260787212) (lf 1646665) (lf 1646665)) (node (lf 62129856929895) (lf 7010456379322219577356) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1140957193) (lf 837755299711893532) (lf 1140957193) (lf 1140957193)) (node (lf 3288719403) (lf 1026937269984591936) (lf 3288719403) (lf 3288719403)) (node (lf 1712335) (lf 1130525562998865952) (lf 1712335) (lf 1712335)) (node (lf 13872496543862660726840) (lf 693636812966674454) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 2214780937) (lf 94564040310828) (lf 2214780937) (lf 2214780937)) (node (lf 34638441930791) (lf 8855464086054305038408) (lf 34638441930791) (lf 34638441930791)) (node (lf 14564384979) (lf 1130514570298343492) (lf 14564384979) (lf 14564384979)) (node (lf 3375389) (lf 972865487422292000) (lf 3375389) (lf 3375389))) (node (node (lf 2214846491) (lf 1080966172666970166) (lf 2214846491) (lf 2214846491)) (node (lf 96114251522628260181950494) (lf 9372062999808240975958) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1144036915261587614) (lf 6272631650169745866760) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 3473755) (lf 936856481612562500) (lf 3473755) (lf 3473755)))) (node (node (node (lf 598025) (lf 1144016569262653498) (lf 598025) (lf 598025)) (node (lf 3825524745) (lf 963872581281824826) (lf 3825524745) (lf 3825524745)) (node (lf 14027399305) (lf 1130491477332590612) (lf 14027399305) (lf 14027399305)) (node (lf 1144046262788341934) (lf 7453313345080875483148) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 14026940553) (lf 900805693421453340) (lf 14026940553) (lf 14026940553)) (node (lf 16040452267) (lf 126450683035712) (lf 16040452267) (lf 16040452267)) (node (lf 101553901283135817486237712) (lf 1130534359360454692) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 69826438225983) (lf 8191102048734865047574) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10330573028833030750228) (lf 1026915279752134700) (lf 10330573028833030750228) (lf 10330573028833030750228)) (node (lf 4362543159) (lf 1026932871938129996) (lf 4362543159) (lf 4362543159)) (node (lf 66526426882121) (lf 138004682096744) (lf 66526426882121) (lf 66526426882121)) (node (lf 3375405) (lf 7453367401470543560740) (lf 3375405) (lf 3375405))) (node (node (lf 14966579355) (lf 1026930672914726966) (lf 14966579355) (lf 14966579355)) (node (lf 1614019) (lf 1080989262411497568) (lf 1614019) (lf 1614019)) (node (lf 15504007363) (lf 7010555456314998652936) (lf 15504007363) (lf 15504007363)) (lf 3359083))) (node (node (node (lf 42334217805837) (lf 117657073041494) (lf 42334217805837) (lf 42334217805837)) (node (lf 10920940896786848186376) (lf 8855473085556978401338) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 99740291233317385855918090) (lf 1130500273559961622) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 974947) (lf 6789095454835348815892) (lf 974947) (lf 974947))) (node (node (lf 14161240211) (lf 1026906483659112476) (lf 14161240211) (lf 14161240211)) (node (lf 131953275027600) (lf 126450951569472) (lf 131953275027600) (lf 131953275027600)) (node (lf 5839167571) (lf 1130514568553513002) (lf 5839167571) (lf 5839167571)) (node (lf 3195139) (lf 909809595080851478) (lf 3195139) (lf 3195139))) (node (node (lf 711654513434574986) (lf 963869282075672628) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 2031801) (lf 9372026965513663807564) (lf 2031801) (lf 2031801)) (node (lf 1117012018962530504) (lf 6124985639985762959368) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3522875) (lf 8191210143922015158310) (lf 3522875) (lf 3522875))) (node (node (lf 10805821584) (lf 6443188278) (lf 10805821584) (lf 10805821584)) (node (lf 125907571876035) (lf 9150666049822886068324) (lf 125907571876035) (lf 125907571876035)) (node (lf 61029942616103) (lf 7969930263337716285448) (lf 61029942616103) (lf 61029942616103)) (lf 3473785))))) (node (node (node (node (node (lf 155659) (lf 3383707) (lf 155659) (lf 155659)) (node (lf 11208532131) (lf 131948912312374) (lf 11208532131) (lf 11208532131)) (node (lf 125907840344261) (lf 1117024657037197418) (lf 125907840344261) (lf 125907840344261)) (node (lf 131407143526567) (lf 5534689831825006821388) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 95117487743109) (lf 139647305891930) (lf 95117487743109) (lf 95117487743109)) (node (lf 90068884532267570048622602) (lf 1144016568390074426) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 113263322349706) (lf 1130517865746268182) (lf 113263322349706) (lf 113263322349706)) (node (lf 1666396739890462770) (lf 6493974571253223391252) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 5704687637) (lf 1144000075715575836) (lf 5704687637) (lf 5704687637)) (node (lf 3959873587) (lf 136347495776320) (lf 3959873587) (lf 3959873587)) (node (lf 14295916691) (lf 1130534359763107882) (lf 14295916691) (lf 14295916691)) (node (lf 3350935) (lf 6125039693076896153626) (lf 3350935) (lf 3350935))) (node (node (lf 18143888236565) (lf 1080962874132135988) (lf 18143888236565) (lf 18143888236565)) (node (lf 1414164371814629418) (lf 116554675732564) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 52232909840411) (lf 7453151213295266594824) (lf 52232909840411) (lf 52232909840411)) (node (lf 3440961) (lf 1071947978162110502) (lf 3440961) (lf 3440961)))) (node (node (node (lf 873787397950750852) (lf 94567328907308) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 125906229436579) (lf 954865381221597242) (lf 125906229436579) (lf 125906229436579)) (node (lf 15503843529) (lf 1130511267736879112) (lf 15503843529) (lf 15503843529)) (node (lf 8121032805) (lf 5682272791614206427148) (lf 8121032805) (lf 8121032805))) (node (node (lf 1302673) (lf 900805692213346332) (lf 1302673) (lf 1302673)) (node (lf 97318390292621) (lf 112156226453568) (lf 97318390292621) (lf 97318390292621)) (node (lf 990906280989769868) (lf 1130534358689366042) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 8121147479) (lf 7969822183543728963604) (lf 8121147479) (lf 8121147479))) (node (node (lf 5838921751) (lf 837764092986343468) (lf 5838921751) (lf 5838921751)) (node (lf 103915996995733) (lf 109957605965896) (lf 103915996995733) (lf 103915996995733)) (node (lf 9003002018649834406084) (lf 1103503966845255736) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3293463) (lf 747685506053357600) (lf 3293463) (lf 3293463))) (node (node (lf 121506840682645) (lf 9372062981116543303732) (lf 121506840682645) (lf 121506840682645)) (node (lf 12685058221) (lf 1144031961552732246) (lf 12685058221) (lf 12685058221)) (node (lf 69825364451407) (lf 5903651732698609958920) (lf 69825364451407) (lf 69825364451407)) (node (lf 3391829) (lf 7674728341350577111096) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13221601413) (lf 136348770959414) (lf 13221601413) (lf 13221601413)) (node (lf 126455515504802) (lf 8486421110491804434490) (lf 126455515504802) (lf 126455515504802)) (node (lf 48933166948361) (lf 1130496974353940492) (lf 48933166948361) (lf 48933166948361)) (node (lf 69826438291535) (lf 7010483400919983849484) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 3288473609) (lf 963856087936139292) (lf 3288473609) (lf 3288473609)) (node (lf 4228243499) (lf 1144030862041055296) (lf 4228243499) (lf 4228243499)) (node (lf 16040714443) (lf 1130500274499485732) (lf 16040714443) (lf 16040714443)) (node (lf 2056379) (lf 7969714098252183502870) (lf 2056379) (lf 2056379))) (node (node (lf 5973155863) (lf 1144008871808335916) (lf 5973155863) (lf 5973155863)) (node (lf 65425170161703) (lf 9372026963314640552008) (lf 65425170161703) (lf 65425170161703)) (node (lf 14430134423) (lf 1130517869235929162) (lf 14430134423) (lf 14430134423)) (node (lf 3277089) (lf 747687705076613156) (lf 3277089) (lf 3277089))) (node (node (lf 4228112411) (lf 116553870213174) (lf 4228112411) (lf 4228112411)) (node (lf 139650796044446) (lf 136347495694426) (lf 139650796044446) (lf 139650796044446)) (node (lf 53332689952801) (lf 738665112659066888) (lf 53332689952801) (lf 53332689952801)) (lf 3375461))) (node (node (node (lf 13422952585) (lf 7114063879) (lf 13422952585) (lf 13422952585)) (node (lf 7046832165) (lf 1080966172667232314) (lf 7046832165) (lf 7046832165)) (node (lf 119311039013001) (lf 1103483073708097556) (lf 119311039013001) (lf 119311039013001)) (node (lf 62129856913489) (lf 5903633724897170210836) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1204243) (lf 918820092333621276) (lf 1204243) (lf 1204243)) (node (lf 1450033) (lf 125351037239360) (lf 1450033) (lf 1450033)) (node (lf 132505178595533) (lf 1130507971215212582) (lf 132505178595533) (lf 132505178595533)) (node (lf 1148555359906676926) (lf 7453313350578433622038) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 50029725442067) (lf 9150611975841031946284) (lf 50029725442067) (lf 50029725442067)) (node (lf 4362543157) (lf 1035940071327137868) (lf 4362543157) (lf 4362543157)) (node (lf 6510288981) (lf 6124949611188743929864) (lf 6510288981) (lf 6510288981)) (node (lf 3473717) (lf 7010555472807673069606) (lf 3473717) (lf 3473717))) (node (node (lf 1318945) (lf 1035940071326974006) (lf 1318945) (lf 1318945)) (node (lf 1728707) (lf 1117019159478976608) (lf 1728707) (lf 1728707)) (node (lf 1603338648727339076) (lf 7969822176946659196936) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3309935)))) (node (node (node (node (lf 548899) (lf 85771235622940) (lf 548899) (lf 548899)) (node (lf 11476983971) (lf 1144039658134208566) (lf 11476983971) (lf 11476983971)) (node (lf 125908377247941) (lf 1130484879457419272) (lf 125908377247941) (lf 125908377247941)) (node (lf 62129454243941) (lf 6124985642184786214924) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 95118293049477) (lf 136348770959466) (lf 95118293049477) (lf 95118293049477)) (node (lf 6862972516324592599178) (lf 954873077803057216) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 42336231399437) (lf 1130534358420930582) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056419) (lf 7969714097152671875092) (lf 2056419) (lf 2056419))) (node (node (lf 117110136283283) (lf 9371981903129110954012) (lf 117110136283283) (lf 117110136283283)) (node (lf 12550824099) (lf 1144050653250650176) (lf 12550824099) (lf 12550824099)) (node (lf 1744981) (lf 1130514568956166192) (lf 1744981) (lf 1744981)) (node (lf 3178765) (lf 6789149501329412243482) (lf 3178765) (lf 3178765))) (node (node (lf 1279039888305635348) (lf 8412616116499787612212) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 105015911276715) (lf 1035944469373648980) (lf 105015911276715) (lf 105015911276715)) (node (lf 1558297154224209946) (lf 666607518621007880) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3408201) (lf 7010591507102250238000) (lf 3408201) (lf 3408201)))) (node (node (node (lf 2483101701) (lf 954862086377865268) (lf 2483101701) (lf 2483101701)) (node (lf 125906229436549) (lf 1026922976333267002) (lf 125906229436549) (lf 125906229436549)) (node (lf 15503909059) (lf 1130525561388253192) (lf 15503909059) (lf 15503909059)) (node (lf 8121032777) (lf 7674521151578461880332) (lf 8121032777) (lf 8121032777))) (node (node (lf 1433739) (lf 85769020948508) (lf 1433739) (lf 1433739)) (node (lf 103915460010125) (lf 112157300195392) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436465227) (lf 1130500274231050272) (lf 5436465227) (lf 5436465227)) (node (lf 8523800631) (lf 8191210134026410508308) (lf 8523800631) (lf 8523800631))) (node (node (lf 14362534034) (lf 837764095133827116) (lf 14362534034) (lf 14362534034)) (node (lf 101716973625493) (lf 1026930672914923592) (lf 101716973625493) (lf 101716973625493)) (node (lf 9003002018649834291348) (lf 1130514569895690302) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3490073) (lf 7453313356075991760928) (lf 3490073) (lf 3490073))) (node (node (lf 6936696433977169445004) (lf 954865381221548086) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 35738356244535) (lf 1080981565830070358) (lf 35738356244535) (lf 35738356244535)) (node (lf 140202699579599) (lf 6493974564656153624584) (lf 140202699579599) (lf 140202699579599)) (node (lf 3539285) (lf 972878681561825336) (lf 3539285) (lf 3539285)))) (node (node (node (lf 7231862348606289805445) (lf 963872584167505978) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3288653861) (lf 9371864826031473524794) (lf 3288653861) (lf 3288653861)) (node (lf 57729796874249) (lf 1130514566540247052) (lf 57729796874249) (lf 57729796874249)) (node (lf 132507192058063) (lf 6789149493632830849036) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 5436219409) (lf 1035913683047809052) (lf 5436219409) (lf 5436219409)) (node (lf 7449600047) (lf 1035945568885194816) (lf 7449600047) (lf 7449600047)) (node (lf 1712209) (lf 1130514568150859812) (lf 1712209) (lf 1712209)) (node (lf 2007229) (lf 738672809240461334) (lf 2007229) (lf 2007229))) (node (node (lf 3825377289) (lf 918828888426643500) (lf 3825377289) (lf 3825377289)) (node (lf 93696104703966975552176150) (lf 9150539935839179931724) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 53332287348821) (lf 1130534361910591562) (lf 53332287348821) (lf 53332287348821)) (node (lf 3408169) (lf 7010555471708161441828) (lf 3408169) (lf 3408169))) (node (node (lf 6375858207) (lf 125351036977206) (lf 6375858207) (lf 6375858207)) (node (lf 35738356228145) (lf 1144040757645852762) (lf 35738356228145) (lf 35738356228145)) (node (lf 1859683) (lf 7010510420318724866056) (lf 1859683) (lf 1859683)) (lf 3506533))) (node (node (node (lf 614411) (lf 139646432968711) (lf 614411) (lf 614411)) (node (lf 3825606665) (lf 102261695709242) (lf 3825606665) (lf 3825606665)) (node (lf 50032947060803) (lf 1130525562193559572) (lf 50032947060803) (lf 50032947060803)) (node (lf 62129454063665) (lf 7674521155976508391444) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10403094675) (lf 9150539909450900865052) (lf 10403094675) (lf 10403094675)) (node (lf 7583834161) (lf 136347495694400) (lf 7583834161) (lf 7583834161)) (node (lf 132505178579089) (lf 1130525563401519142) (lf 132505178579089) (lf 132505178579089)) (node (lf 1040449) (lf 7231979443291280621590) (lf 1040449) (lf 1040449))) (node (node (lf 85232590831888008332066826) (lf 1116991671687888948) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8120639541) (lf 1144026463994642508) (lf 8120639541) (lf 8120639541)) (node (lf 6510288969) (lf 7453115184498247565320) (lf 6510288969) (lf 6510288969)) (node (lf 3408183) (lf 7231952430489609371686) (lf 3408183) (lf 3408183))) (node (node (lf 4362346513) (lf 1080980466318344246) (lf 4362346513) (lf 4362346513)) (node (lf 1613893) (lf 139646433312864) (lf 1613893) (lf 1613893)) (node (lf 1603338648727093284) (lf 855758702970912776) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3391859)))) (node (node (node (node (lf 1335429) (lf 85771235835932) (lf 1335429) (lf 1335429)) (node (lf 15235113123) (lf 131948912394294) (lf 15235113123) (lf 15235113123)) (node (lf 8412670172896167502018) (lf 1130493675550572552) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 66528037642343) (lf 7010429357724455305228) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 7526974222789667537028) (lf 774704904928591900) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 837765199679471754) (lf 1026930672914726976) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1495239061920055308) (lf 1130496975293464602) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1859763) (lf 7010501419716539875348) (lf 1859763) (lf 1859763))) (node (node (lf 117110136283269) (lf 7379508371979579588652) (lf 117110136283269) (lf 117110136283269)) (node (lf 1387139475112869924) (lf 9150503904843137646664) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1531270608053633044) (lf 138000521297968) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3162383) (lf 6493992592248802672672) (lf 3162383) (lf 3162383))) (node (node (lf 88521223397525) (lf 9150539922645040398388) (lf 88521223397525) (lf 88521223397525)) (node (lf 9224227824150620029098) (lf 1144030862041153620) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14832738461) (lf 6493929528659879837704) (lf 14832738461) (lf 14832738461)) (node (lf 3457357) (lf 7453367408067613327408) (lf 3457357) (lf 3457357)))) (node (node (node (lf 4630683653) (lf 102263909990454) (lf 4630683653) (lf 4630683653)) (node (lf 1026919682161262724) (lf 1116994970222854202) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 126458200129730) (lf 1103463281961631756) (lf 126458200129730) (lf 126458200129730)) (node (lf 1630363545429098538) (lf 6125012663782550487052) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1695919) (lf 7527109337371195686940) (lf 1695919) (lf 1695919)) (node (lf 846771849111306380) (lf 963886874261880896) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 7449731147) (lf 1130511269347491872) (lf 7449731147) (lf 7449731147)) (node (lf 2039929) (lf 7674755343157132083220) (lf 2039929) (lf 2039929))) (node (node (lf 1543675913) (lf 900814488306450476) (lf 1543675913) (lf 1543675913)) (node (lf 9002839869819446395028) (lf 1117002666804510792) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103367511432038939215151126) (lf 138001460822078) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3244315) (lf 7231979448788838760480) (lf 3244315) (lf 3244315))) (node (node (lf 8117414155484147122316) (lf 1026922976333217846) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 69823216705567) (lf 9150621006130030886998) (lf 69823216705567) (lf 69823216705567)) (node (lf 139652943757470) (lf 8191075019440519381000) (lf 139652943757470) (lf 139652943757470)) (node (lf 3359067) (lf 999903577860980798) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1122313) (lf 102263910383674) (lf 1122313) (lf 1122313)) (node (lf 3825606695) (lf 9150539925943575281722) (lf 3825606695) (lf 3825606695)) (node (lf 14564270277) (lf 1130534357749841932) (lf 14564270277) (lf 14564270277)) (node (lf 140203773452495) (lf 792710507210866700) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 14026940557) (lf 1144000075715313692) (lf 14026940557) (lf 14026940557)) (node (lf 16040468655) (lf 1144031961552699456) (lf 16040468655) (lf 16040468655)) (node (lf 62128917192781) (lf 1130525563267301412) (lf 62128917192781) (lf 62128917192781)) (node (lf 8523735135) (lf 7453232285785140805654) (lf 8523735135) (lf 8523735135))) (node (node (lf 5972959241) (lf 9371909854331165917228) (lf 5972959241) (lf 5972959241)) (node (lf 3825655861) (lf 9150548943038434689100) (lf 3825655861) (lf 3825655861)) (node (lf 53332287348809) (lf 1130525566756962392) (lf 53332287348809) (lf 53332287348809)) (node (lf 3244331) (lf 7453313358275015016484) (lf 3244331) (lf 3244331))) (node (node (lf 14966595743) (lf 136347495432246) (lf 14966595743) (lf 14966595743)) (node (lf 11806208975238511067168) (lf 1144050653250650202) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 15504023779) (lf 8781397851398063046664) (lf 15504023779) (lf 15504023779)) (lf 3457383))) (node (node (node (lf 1663115) (lf 112159514951756) (lf 1663115) (lf 1663115)) (node (lf 10920940896786848202788) (lf 9150611983537613340730) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 58829979607107) (lf 1130493676490096662) (lf 58829979607107) (lf 58829979607107)) (node (lf 132507124760752) (lf 6051225691885624573972) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 12013723795) (lf 85769021243420) (lf 12013723795) (lf 12013723795)) (node (lf 97318457409680) (lf 1080989262411497536) (lf 97318457409680) (lf 97318457409680)) (node (lf 1080978823360086160) (lf 1130504672948715562) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 925793) (lf 7674728322658879438870) (lf 925793) (lf 925793))) (node (node (lf 102815008792731) (lf 900818886352961588) (lf 102815008792731) (lf 102815008792731)) (node (lf 16644513972) (lf 8855473095452583051340) (lf 16644513972) (lf 16644513972)) (node (lf 136903762043093) (lf 5682263782215928414216) (lf 136903762043093) (lf 136903762043093)) (node (lf 3391803) (lf 8191183122324250886182) (lf 3391803) (lf 3391803))) (node (node (lf 88521290514576) (lf 1035945568885194806) (lf 88521290514576) (lf 88521290514576)) (node (lf 55531042086981) (lf 8855473108646722584676) (lf 55531042086981) (lf 55531042086981)) (node (lf 1099004218327990436) (lf 882780300735184904) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3252619)))) (node (node (node (node (lf 1597579) (lf 1144000076588236828) (lf 1597579) (lf 1597579)) (node (lf 6778429477) (lf 1144046255204073526) (lf 6778429477) (lf 6778429477)) (node (lf 8412670172895966150788) (lf 1103483072902791176) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047274569) (lf 7969660049559096819724) (lf 7047274569) (lf 7047274569))) (node (node (lf 385041) (lf 810733701276532764) (lf 385041) (lf 385041)) (node (lf 24741897609229) (lf 1117002666804314176) (lf 24741897609229) (lf 24741897609229)) (node (lf 121510062301325) (lf 1130514567479771162) (lf 121510062301325) (lf 121510062301325)) (node (lf 2007269) (lf 747678908983590932) (lf 2007269) (lf 2007269))) (node (node (lf 954862087049461892) (lf 900814488306368556) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1387139475112755220) (lf 963880277863219272) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 119311307530389) (lf 1103489673193881656) (lf 119311307530389) (lf 119311307530389)) (node (lf 3293455) (lf 6494001599448057430048) (lf 3293455) (lf 3293455))) (node (node (lf 121506572230805) (lf 1026919677798645812) (lf 121506572230805) (lf 121506572230805)) (node (lf 9224227823600260169882) (lf 117654187360342) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332690034767) (lf 7453160220494521352200) (lf 53332690034767) (lf 53332690034767)) (node (lf 3244369) (lf 8191210153817619808312) (lf 3244369) (lf 3244369)))) (node (node (node (lf 11074084997) (lf 9328918582) (lf 11074084997) (lf 11074084997)) (node (lf 3691307043) (lf 900822187169611834) (lf 3691307043) (lf 3691307043)) (node (lf 48933703852101) (lf 1130491476795719692) (lf 48933703852101) (lf 48933703852101)) (node (lf 69826572574827) (lf 6051252709085342334988) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 2214731789) (lf 9150422815860589019164) (lf 2214731789) (lf 2214731789)) (node (lf 3288719399) (lf 1035944469373550656) (lf 3288719399) (lf 3288719399)) (node (lf 14966989007) (lf 137999447556128) (lf 14966989007) (lf 14966989007)) (node (lf 16712106200) (lf 6125039690877872898070) (lf 16712106200) (lf 16712106200))) (node (node (lf 3825475607) (lf 94564442964012) (lf 3825475607) (lf 3825475607)) (node (lf 34638441930775) (lf 9150611991234194735176) (lf 34638441930775) (lf 34638441930775)) (node (lf 14967054551) (lf 1103496271069052996) (lf 14967054551) (lf 14967054551)) (node (lf 3440925) (lf 999887085186564128) (lf 3440925) (lf 3440925))) (node (node (lf 2214846487) (lf 1116994970222805046) (lf 2214846487) (lf 2214846487)) (node (lf 140200551866543) (lf 125351037239386) (lf 140200551866543) (lf 140200551866543)) (node (lf 53332690018385) (lf 6493992579054663139336) (lf 53332690018385) (lf 53332690018385)) (node (lf 3490139) (lf 972885278631592004) (lf 3490139) (lf 3490139)))) (node (node (node (lf 9664798852) (lf 109960491499584) (lf 9664798852) (lf 9664798852)) (node (lf 7046897703) (lf 9150548933142830039098) (lf 7046897703) (lf 7046897703)) (node (lf 14564270217) (lf 1103472078591655956) (lf 14564270217) (lf 14564270217)) (node (lf 1080995317645164718) (lf 7674674273965792755724) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 11879587985) (lf 900805693824106524) (lf 11879587985) (lf 11879587985)) (node (lf 12819226791) (lf 7114276928) (lf 12819226791) (lf 12819226791)) (node (lf 101553901350691461298487312) (lf 1130496976098770982) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 140203773386943) (lf 747680008495218710) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10330573028832359645192) (lf 94565114314796) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 4362543159) (lf 1080976068271882316) (lf 4362543159) (lf 4362543159)) (node (lf 5973401673) (lf 5460866824533992112136) (lf 5973401673) (lf 5973401673)) (node (lf 3309873) (lf 882795693897973796) (lf 3309873) (lf 3309873))) (node (node (lf 12819095703) (lf 1117002666804314166) (lf 12819095703) (lf 12819095703)) (node (lf 13624713411) (lf 1117018059967332448) (lf 13624713411) (lf 13624713411)) (node (lf 15504007331) (lf 8191147077034557440008) (lf 15504007331) (lf 15504007331)) (lf 3391851))) (node (node (node (lf 80999653353768227677749252) (lf 117657073090646) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1400875) (lf 9150620990736868098106) (lf 1400875) (lf 1400875)) (node (lf 99740291233317385788735498) (lf 1103483073842315286) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 974931) (lf 7010456383720266088468) (lf 974931) (lf 974931))) (node (node (lf 7748434236364146507923) (lf 1035913683048071196) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 131953275011216) (lf 1080990361923141696) (lf 131953275011216) (lf 131953275011216)) (node (lf 6107603027) (lf 1130517867088445482) (lf 6107603027) (lf 6107603027)) (node (lf 3227907) (lf 936831192845123606) (lf 3227907) (lf 3227907))) (node (node (lf 837756402579759242) (lf 98962086821940) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 16644513972) (lf 963886874932985940) (lf 16644513972) (lf 16644513972)) (node (lf 119311374647496) (lf 6493920521460625080328) (lf 119311374647496) (lf 119311374647496)) (node (lf 3244351) (lf 855775195645329446) (lf 3244351) (lf 3244351))) (node (node (lf 10805805200) (lf 126450683035702) (lf 10805805200) (lf 10805805200)) (node (lf 117111747289283) (lf 9372026978707803340900) (lf 117111747289283) (lf 117111747289283)) (node (lf 13208400242012188368994) (lf 936823496263729160) (lf 13208400242012188368994) (lf 13208400242012188368994)) (lf 3539321))))) (node (node (node (node (node (lf 286731) (lf 810733704162213916) (lf 286731) (lf 286731)) (node (lf 11476967587) (lf 136347495694390) (lf 11476967587) (lf 11476967587)) (node (lf 125908377215173) (lf 1144050653250650218) (lf 125908377215173) (lf 125908377215173)) (node (lf 15504007335) (lf 5682263784414951669772) (lf 15504007335) (lf 15504007335))) (node (node (lf 95118293082253) (lf 125353654517856) (lf 95118293082253) (lf 95118293082253)) (node (lf 90068884532267569981440010) (lf 9372026955618059157562) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1679437) (lf 1130522263792844822) (lf 1679437) (lf 1679437)) (node (lf 2056437) (lf 6789122476433113088020) (lf 2056437) (lf 2056437))) (node (node (lf 46732801187861) (lf 1026906484061798428) (lf 46732801187861) (lf 46732801187861)) (node (lf 12550840499) (lf 139646433312832) (lf 12550840499) (lf 12550840499)) (node (lf 14430134467) (lf 1103483075587145776) (lf 14430134467) (lf 14430134467)) (node (lf 3449251) (lf 6272613645666841002010) (lf 3449251) (lf 3449251))) (node (node (lf 18143888236557) (lf 1116991671687970868) (lf 18143888236557) (lf 18143888236557)) (node (lf 1414164371814629402) (lf 1080980466318393428) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 50033349713947) (lf 7674512142180183867400) (lf 50033349713947) (lf 50033349713947)) (node (lf 3522881) (lf 7010555475006696325162) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1089541) (lf 1080958477897957420) (lf 1089541) (lf 1089541)) (node (lf 99517413499013) (lf 963872580610555962) (lf 99517413499013) (lf 99517413499013)) (node (lf 15503909065) (lf 1130514566271811592) (lf 15503909065) (lf 15503909065)) (node (lf 7047258185) (lf 6124994649384040972300) (lf 7047258185) (lf 7047258185))) (node (node (lf 1433745) (lf 918820090991263772) (lf 1433745) (lf 1433745)) (node (lf 95119232770189) (lf 112156629106752) (lf 95119232770189) (lf 95119232770189)) (node (lf 990904631520952460) (lf 1130493677161185312) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8121147447) (lf 8191183112428646236180) (lf 8121147447) (lf 8121147447))) (node (node (lf 84023517546408279781031942) (lf 7379535393577343860780) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 99517816152213) (lf 109958277054536) (lf 99517816152213) (lf 99517816152213)) (node (lf 9003002018649834406036) (lf 134702523285560) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3326231) (lf 7010555469509138186272) (lf 3326231) (lf 3326231))) (node (node (lf 103914654638221) (lf 102258876825654) (lf 103914654638221) (lf 103914654638221)) (node (lf 12685058205) (lf 1026938369496318038) (lf 12685058205) (lf 12685058205)) (node (lf 105785658228184424664121374) (lf 693629116385280008) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3424597) (lf 7674755362948341383224) (lf 3424597) (lf 3424597)))) (node (node (node (lf 11074183301) (lf 139646432886795) (lf 11074183301) (lf 11074183301)) (node (lf 15436406946) (lf 918836585679126586) (lf 15436406946) (lf 15436406946)) (node (lf 57729259970569) (lf 1130500272888872972) (lf 57729259970569) (lf 57729259970569)) (node (lf 110621361578709332567638062) (lf 7453205258689818394636) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 5435957257) (lf 85767947288604) (lf 5435957257) (lf 5435957257)) (node (lf 7449468971) (lf 117653784674368) (lf 7449468971) (lf 7449468971)) (node (lf 1827023) (lf 1103483074781839396) (lf 1827023) (lf 1827023)) (node (lf 2056413) (lf 720658410730946582) (lf 2056413) (lf 2056413))) (node (node (lf 2214764553) (lf 7896107278036934131756) (lf 2214764553) (lf 2214764553)) (node (lf 93694038668630720082395158) (lf 9372062992111659581512) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14967038103) (lf 1130522267282505802) (lf 14967038103) (lf 14967038103)) (node (lf 3227943) (lf 8781397866791225835556) (lf 3227943) (lf 3227943))) (node (node (lf 6375596059) (lf 117653516058678) (lf 6375596059) (lf 6375596059)) (node (lf 1144019321196232862) (lf 139646433230938) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 6510338081) (lf 8781388844198808289288) (lf 6510338081) (lf 6510338081)) (lf 3391845))) (node (node (node (lf 106507) (lf 9329000512) (lf 106507) (lf 106507)) (node (lf 3825508361) (lf 1144016568389943354) (lf 3825508361) (lf 3825508361)) (node (lf 972891882211803272) (lf 1130507970007253012) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 62129856913457) (lf 6493929535256949604372) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1812111379) (lf 918820093004709916) (lf 1812111379) (lf 1812111379)) (node (lf 35737416622125) (lf 126450683084864) (lf 35737416622125) (lf 35737416622125)) (node (lf 132505178595529) (lf 1130514568285077542) (lf 132505178595529) (lf 132505178595529)) (node (lf 1040505) (lf 7969822184643240591382) (lf 1040505) (lf 1040505))) (node (node (lf 50031738724379) (lf 1116987273641803820) (lf 50031738724379) (lf 50031738724379)) (node (lf 4362543157) (lf 112157300359244) (lf 4362543157) (lf 4362543157)) (node (lf 66526426865737) (lf 6272523563778688778248) (lf 66526426865737) (lf 66526426865737)) (node (lf 3506485) (lf 8191147093527231856678) (lf 3506485) (lf 3506485))) (node (node (lf 4362346525) (lf 1117004865827602486) (lf 4362346525) (lf 4362346525)) (node (lf 1859779) (lf 1144040757645852768) (lf 1859779) (lf 1859779)) (node (lf 1603338648727339044) (lf 828737105206640648) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3342703)))) (node (node (node (node (lf 77978150488493595035746308) (lf 900805696709787676) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12013854883) (lf 126450951569462) (lf 12013854883) (lf 12013854883)) (node (lf 117111747289221) (lf 1130485978969063432) (lf 117111747289221) (lf 117111747289221)) (node (lf 66527500755045) (lf 6272559594774731063308) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 112711552835717) (lf 7379472334386467536924) (lf 112711552835717) (lf 112711552835717)) (node (lf 783720904639398026) (lf 963880277192015936) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 44535388872717) (lf 1130491477735243802) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056403) (lf 720657311219318804) (lf 2056403) (lf 2056403))) (node (node (lf 99516339626117) (lf 1116978477548781596) (lf 99516339626117) (lf 99516339626117)) (node (lf 12550824083) (lf 918844281589432392) (lf 12550824083) (lf 12550824083)) (node (lf 48933972254741) (lf 1130517867491098672) (lf 48933972254741) (lf 48933972254741)) (node (lf 3195149) (lf 7969759136447480545306) (lf 3195149) (lf 3195149))) (node (node (lf 1279039888305635340) (lf 8412634130898297126964) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 105015911276699) (lf 116555346870356) (lf 105015911276699) (lf 105015911276699)) (node (lf 1558295504352788506) (lf 5903633718300100444168) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3490121) (lf 7969822198936891752496) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1409392645) (lf 98965375418420) (lf 1409392645) (lf 1409392645)) (node (lf 810742502000967812) (lf 1035930175722225722) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 15503909071) (lf 134699302060040) (lf 15503909071) (lf 15503909071)) (node (lf 108807751488355205487820872) (lf 675616916899020812) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 1695883) (lf 1116978477548355612) (lf 1695883) (lf 1695883)) (node (lf 846773498580123812) (lf 1080976068271767616) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 6376005711) (lf 1103483074513403936) (lf 6376005711) (lf 6376005711)) (node (lf 7986798679) (lf 855765300040679444) (lf 7986798679) (lf 7986798679))) (node (node (lf 14362591383) (lf 837764095804915756) (lf 14362591383) (lf 14362591383)) (node (lf 103915996881045) (lf 1035937872303882312) (lf 103915996881045) (lf 103915996881045)) (node (lf 1761367) (lf 1130517868430622782) (lf 1761367) (lf 1761367)) (node (lf 3522841) (lf 7674674284960909033504) (lf 3522841) (lf 3522841))) (node (node (lf 8117288054694580748428) (lf 963872580610506806) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 69823350956091) (lf 1117010363385905238) (lf 69823350956091) (lf 69823350956091)) (node (lf 140202699579551) (lf 6789122469836043321352) (lf 140202699579551) (lf 140202699579551)) (node (lf 3359063) (lf 1071957873766760504) (lf 3359063) (lf 3359063)))) (node (node (node (lf 73735) (lf 102263910252602) (lf 73735) (lf 73735)) (node (lf 3825524773) (lf 954865381624414266) (lf 3825524773) (lf 3825524773)) (node (lf 57730333745161) (lf 1130517865075179532) (lf 57730333745161) (lf 57730333745161)) (node (lf 132507192058031) (lf 747674510937079820) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 9731940489) (lf 85769021030428) (lf 9731940489) (lf 9731940489)) (node (lf 11879702699) (lf 117654858416192) (lf 11879702699) (lf 11879702699)) (node (lf 44535523156041) (lf 1103496268921569316) (lf 44535523156041) (lf 44535523156041)) (node (lf 1810621) (lf 6494001593950499291158) (lf 1810621) (lf 1810621))) (node (node (lf 5972860937) (lf 954857685445673004) (lf 5972860937) (lf 5972860937)) (node (lf 93696104730989123407757334) (lf 963882476886474828) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 48934106603593) (lf 1130525566220091472) (lf 48934106603593) (lf 48934106603593)) (node (lf 3457321) (lf 792723701350400036) (lf 3457321) (lf 3457321))) (node (node (lf 10805829787) (lf 126450682822710) (lf 10805829787) (lf 10805829787)) (node (lf 35738356162593) (lf 131948912394330) (lf 35738356162593) (lf 35738356162593)) (node (lf 6913040483) (lf 7453232278088559411208) (lf 6913040483) (lf 6913040483)) (lf 3539301))) (node (node (node (lf 1155211) (lf 109960491696200) (lf 1155211) (lf 1155211)) (node (lf 7046897713) (lf 1080966172667281466) (lf 7046897713) (lf 7046897713)) (node (lf 58829040083011) (lf 1130534358286712852) (lf 58829040083011) (lf 58829040083011)) (node (lf 132507191877809) (lf 7969669061156398088212) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12013707411) (lf 963856088607408156) (lf 12013707411) (lf 12013707411)) (node (lf 91882494649641645491191824) (lf 139646433230912) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 132505178546321) (lf 137999850209318) (lf 132505178546321) (lf 132505178546321)) (node (lf 991345) (lf 8191210135125922136086) (lf 991345) (lf 991345))) (node (node (lf 85232590957989897477251082) (lf 837768491032854580) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 532537) (lf 8486529206778466173004) (lf 532537) (lf 532537)) (node (lf 8120967257) (lf 7674476113383164837896) (lf 8120967257) (lf 8120967257)) (node (lf 3473719) (lf 7453313359374526644262) (lf 3473719) (lf 3473719))) (node (node (lf 6510092321) (lf 1117009263874179126) (lf 6510092321) (lf 6510092321)) (node (lf 46734412161093) (lf 1117024657037197408) (lf 46734412161093) (lf 46734412161093)) (node (lf 125909316706469) (lf 7453367386077380771848) (lf 125909316706469) (lf 125909316706469)) (lf 3424627)))) (node (node (node (node (lf 1597573) (lf 85771235885084) (lf 1597573) (lf 1597573)) (node (lf 1351717) (lf 136347495776310) (lf 1351717) (lf 1351717)) (node (lf 7822338331541218279556) (lf 1130494775062216712) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 62129454243913) (lf 7231790286609372577804) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 7527046280383705464964) (lf 9150359765465805717532) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1417261) (lf 1035937872303685696) (lf 1417261) (lf 1417261)) (node (lf 114912724082829) (lf 1130500273828397082) (lf 114912724082829) (lf 114912724082829)) (node (lf 1728691) (lf 6494001592850987663380) (lf 1728691) (lf 1728691))) (node (node (lf 810733704834072708) (lf 9150395803058917769260) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1387139475112869908) (lf 954873078608461896) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1531272257522401300) (lf 1130534360165761072) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3211535) (lf 6789140497428692369440) (lf 3211535) (lf 3211535))) (node (node (lf 88521223397517) (lf 9150548929844295155764) (lf 88521223397517) (lf 88521223397517)) (node (lf 9224227824150620029082) (lf 9150611997831264501844) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 121510263619740) (lf 6789077433839769534472) (lf 121510263619740) (lf 121510263619740)) (node (lf 3490125) (lf 1071953475720249392) (lf 3490125) (lf 3490125)))) (node (node (node (lf 4630814725) (lf 9328656438) (lf 4630814725) (lf 4630814725)) (node (lf 8412526040113556504708) (lf 1144016568389730362) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 126458200178888) (lf 1130484879725854732) (lf 126458200178888) (lf 126458200178888)) (node (lf 1630361895557480490) (lf 6272586616372495335436) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 927837191354318986) (lf 837755298638151708) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 846773498580074636) (lf 116554273030208) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 7449862223) (lf 1130514567882424352) (lf 7449862223) (lf 7449862223)) (node (lf 8121032793) (lf 999880488116797460) (lf 8121032793) (lf 8121032793))) (node (node (lf 3825393685) (lf 918828887084367916) (lf 3825393685) (lf 3825393685)) (node (lf 9002857884217955877012) (lf 1144024264971386952) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12618104419557713788950) (lf 1103512763341062206) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3277083) (lf 8191210140623480274976) (lf 3277083) (lf 3277083))) (node (node (lf 8117414157133615890572) (lf 1035930175722176566) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 96111964126363120197550110) (lf 1117010363385987158) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 139652943691934) (lf 720650714149552136) (lf 139652943691934) (lf 139652943691934)) (node (lf 3391835) (lf 909834883848290372) (lf 3391835) (lf 3391835)))) (node (node (node (lf 139273) (lf 1080966174479351866) (lf 139273) (lf 139273)) (node (lf 3288653833) (lf 9371900854828492554298) (lf 3288653833) (lf 3288653833)) (node (lf 13490495625) (lf 1130485979774369812) (lf 13490495625) (lf 13490495625)) (node (lf 140203773452463) (lf 7010591487311040937996) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10805715081) (lf 7527172387765978988572) (lf 10805715081) (lf 10805715081)) (node (lf 11745452199) (lf 6443188288) (lf 11745452199) (lf 11745452199)) (node (lf 62128917192777) (lf 134701181108260) (lf 62128917192777) (lf 62128917192777)) (node (lf 8523735103) (lf 7674593214670058078230) (lf 8523735103) (lf 8523735103))) (node (node (lf 5973155873) (lf 94564443177004) (lf 5973155873) (lf 5973155873)) (node (lf 3825655861) (lf 9371909871923351961676) (lf 3825655861) (lf 3825655861)) (node (lf 66526963769431) (lf 138003608305758) (lf 66526963769431) (lf 66526963769431)) (node (lf 3260715) (lf 828752498369429540) (lf 3260715) (lf 3260715))) (node (node (lf 10671579287) (lf 139646432968758) (lf 10671579287) (lf 10671579287)) (node (lf 1597507) (lf 1035953265466703968) (lf 1597507) (lf 1597507)) (node (lf 15369789635) (lf 6494019600652427411464) (lf 15369789635) (lf 15369789635)) (lf 3539303))) (node (node (node (lf 1155085) (lf 963886877818667092) (lf 1155085) (lf 1155085)) (node (lf 10920940896786177097736) (lf 9371972912422530613306) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 99739700883462732043010058) (lf 1130494776001740822) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 132507124760752) (lf 6125012668180596998164) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 14161207443) (lf 1116978477548650524) (lf 14161207443) (lf 14161207443)) (node (lf 131953275027628) (lf 1117018059967332416) (lf 131953275027628) (lf 131953275027628)) (node (lf 1080978823225868432) (lf 1130507971483648042) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 925761) (lf 882787997316579350) (lf 925761) (lf 925761))) (node (node (lf 102814874558611) (lf 918833285130879028) (lf 102814874558611) (lf 102814874558611)) (node (lf 16644513972) (lf 9150621000632472748108) (lf 16644513972) (lf 16644513972)) (node (lf 136903762043081) (lf 5903624711100845686792) (lf 136903762043081) (lf 136903762043081)) (node (lf 3473723) (lf 828753597881057318) (lf 3473723) (lf 3473723))) (node (node (lf 10805821596) (lf 1117010363385823286) (lf 10805821596) (lf 10805821596)) (node (lf 97926681115943860034904068) (lf 9150621013826612281444) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 134155788124324) (lf 7674755336560062316552) (lf 134155788124324) (lf 134155788124324)) (lf 3408249)))) (node (node (node (node (lf 1335443) (lf 837764092583575559) (lf 1335443) (lf 1335443)) (node (lf 55528894341157) (lf 1144050653250650166) (lf 55528894341157) (lf 55528894341157)) (node (lf 8412670172896167501956) (lf 1130504670667014152) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 66528037642341) (lf 8191020978444014092300) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 647215) (lf 9150395794262824747036) (lf 647215) (lf 647215)) (node (lf 26941055082509) (lf 1144024264971190336) (lf 26941055082509) (lf 26941055082509)) (node (lf 121509793800333) (lf 1130517866014703642) (lf 121509793800333) (lf 121509793800333)) (node (lf 2007253) (lf 6494019607249497178132) (lf 2007253) (lf 2007253))) (node (node (lf 7822230220957683957892) (lf 94564040228908) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 103916265447603) (lf 8412679177889687191624) (lf 103916265447603) (lf 103916265447603)) (node (lf 121510599237781) (lf 1130514569493037112) (lf 121510599237781) (lf 121510599237781)) (node (lf 3326223) (lf 6789149504627947126816) (lf 3326223) (lf 3326223))) (node (node (lf 121506572230797) (lf 98963160825908) (lf 121506572230797) (lf 121506572230797)) (node (lf 12685107381) (lf 1026938369496268886) (lf 12685107381) (lf 12685107381)) (node (lf 69825498701915) (lf 7674521149379438624776) (lf 69825498701915) (lf 69825498701915)) (node (lf 3260753) (lf 855785091249979448) (lf 3260753) (lf 3260753)))) (node (node (node (lf 13221568645) (lf 125353654517814) (lf 13221568645) (lf 13221568645)) (node (lf 6912663591) (lf 9371846811632964010042) (lf 6912663591) (lf 6912663591)) (node (lf 57729796874309) (lf 1103472078054785036) (lf 57729796874309) (lf 57729796874309)) (node (lf 69826572574823) (lf 6125039685380314759180) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 3288473613) (lf 9371783744745506291740) (lf 3288473613) (lf 3288473613)) (node (lf 4228259887) (lf 116555346772032) (lf 4228259887) (lf 4228259887)) (node (lf 16040730831) (lf 1130534359092019232) (lf 16040730831) (lf 16040730831)) (node (lf 16712106168) (lf 6493974572352735019030) (lf 16712106168) (lf 16712106168))) (node (node (lf 5972959255) (lf 1035922479140831276) (lf 5972959255) (lf 5972959255)) (node (lf 31339772698647) (lf 9150620998433449492552) (lf 31339772698647) (lf 31339772698647)) (node (lf 122610110881943) (lf 1130525565414785092) (lf 122610110881943) (lf 122610110881943)) (node (lf 3490077) (lf 6494001601647080685604) (lf 3490077) (lf 3490077))) (node (node (lf 4228128799) (lf 1144016568389681206) (lf 4228128799) (lf 4228128799)) (node (lf 140200551866527) (lf 126450683084890) (lf 140200551866527) (lf 140200551866527)) (node (lf 6510338137) (lf 6789140484234552836104) (lf 6510338137) (lf 6510338137)) (node (lf 3277151) (lf 972891875701358672) (lf 3277151) (lf 3277151)))) (node (node (node (lf 109960827576452) (lf 116557561364544) (lf 109960827576452) (lf 109960827576452)) (node (lf 7046750217) (lf 9371909862027747311674) (lf 7046750217) (lf 7046750217)) (node (lf 119311039013061) (lf 1130494775867523092) (lf 119311039013061) (lf 119311039013061)) (node (lf 1144046262788145326) (lf 828739304229896204) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 14027071633) (lf 8412616103305648078876) (lf 14027071633) (lf 14027071633)) (node (lf 16040452263) (lf 131948912263232) (lf 16040452263) (lf 16040452263)) (node (lf 101553901350691461298454544) (lf 1130500274633703462) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 140204511707358) (lf 7453277321781414592534) (lf 140204511707358) (lf 140204511707358))) (node (node (lf 10330573028833030750216) (lf 1080958476085887020) (lf 10330573028833030750216) (lf 10330573028833030750216)) (node (lf 466999) (lf 1117004865827717196) (lf 466999) (lf 466999)) (node (lf 8120901719) (lf 5682227753418909384712) (lf 8120901719) (lf 8120901719)) (node (lf 3375413) (lf 1071946878650482724) (lf 3375413) (lf 3375413))) (node (node (lf 14966579351) (lf 1144024264971190326) (lf 14966579351) (lf 14966579351)) (node (lf 14161584323) (lf 1144039658134208608) (lf 14161584323) (lf 14161584323)) (node (lf 1035953273856082082) (lf 792708308187611144) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3441003))) (node (node (node (lf 81000833945388945089052676) (lf 1080981567642140758) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 58827831877675) (lf 9371981919621785370682) (lf 58827831877675) (lf 58827831877675)) (node (lf 927853687049044106) (lf 1130504671606538262) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 974899) (lf 6051252713483388846100) (lf 974899) (lf 974899))) (node (node (lf 1220629) (lf 85769021292572) (lf 1220629) (lf 1220629)) (node (lf 1466419) (lf 1117019159478976576) (lf 1466419) (lf 1466419)) (node (lf 6107619411) (lf 1130522265135022122) (lf 6107619411) (lf 6107619411)) (node (lf 3260675) (lf 972859989864153110) (lf 3260675) (lf 3260675))) (node (node (lf 837755303000948874) (lf 98962489475124) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 1531963) (lf 8855401042256591503444) (lf 1531963) (lf 1531963)) (node (lf 136354006221012) (lf 6789068426640514777096) (lf 136354006221012) (lf 136354006221012)) (node (lf 3277119) (lf 882796793409601574) (lf 3277119) (lf 3277119))) (node (node (lf 1335331) (lf 139646433181750) (lf 1335331) (lf 1335331)) (node (lf 125907840311491) (lf 1117019159479009382) (lf 125907840311491) (lf 125907840311491)) (node (lf 108203214782563847118798886) (lf 972852293282758664) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3187075))))))
set_option maxRecDepth 524288 in
private def p30548 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x40ae36486870d220cdc82591072205219e88589d122161b0c362830510ce085c1e1911106a2444c8158982a2274444881832d220f441c633511186be346a887c2ab036d219e88586c90d0e1a448878867066d443634886c90d0e0cdc3628c9b199201c4076817f2072043c052805d184209ac69a48678d861b141e18867221a326a887d10b0d0e1a3436186c50786260c664821d0be62bca3dbc8030f6d441e8838135007a3082886c6c501da438c0bf90392206065408780a51966017409d8c2099331b2434386911a3632648718332a2171b0c884c6ed0df22fb2883c133026a32cc7f68c20a20b1c74050510399364154640507da0ea41f23d2c8030f4944061818316a1f70c0c1c34fe581b2424a50cc6c5143243ec7f250fd8d8a43f287fc66b150143f65188a198d8628641d683b3160d28663618a19075e274287dc3b1137143e61818314a1ef187c69650f59a5a12d469c50f380e21b141498291003e02c481c505583ae41520cdc0710d8a03b40cd817ea10f034484350f1992a18c464e4fdd9fba3042877c4bf016d43b626585b6a1d709c467750e98966430a873c2631981439606790aaa1c703b48335051814a02ac8284c59a1c6316461b8185187531660c5818718b1438e62d8c8f031230f2870c0c91879437e33c865ea1bb0cb411750cb8d8a0f1a3a4c0d703e51916029871b0e9202843228240a173432c85c8c44a1b709646a550d98c3e351486bc0db08b6019286ac61f19f5434e3fa8746a1a331e463081351831433e06280bf1815433612682571829432e14f829b198543261268ca6a18f187c61350c58076117403150c38c3e339a847c0510142423c09350c1819a0282815c31520560e1a3b9c8050ee542fe06f81faa17b03240628c12a177074c0fd4ba18a622e8285cc299188128563618a19142a18fc50750b790021c3a82fc68520be1f1236ac6d517a142d606a90b38086024a858c8010ea5428626390a0a15f06ec0c380a100fe42b638a87ff0e1942ae0378039012542a636286c314fe18f453c50a780be429636486c7007200ec0da505d89724172382c0a10e0a1c7a851c71901414176037905ca1431b0c84d509f803e0a5284ed07f1959426e2a385baa13312d484bc61f1a1941560389054a12b035c8304703819a12c438142ef85de02823aec75d096230a2849c03b00b942463fa8720a11f1c843fa8718a113116c030475d858242246148703814219ac177c71d05de1c0c3ae508d8c62320a845c06900d63252844c0cd018a30a2843c06f03424142842c61f196d1cde16e8242892f1f8c39b4037840201ac24d84971a86353401b83d9001d420e01c8060a10302c4822507f832e41c283ec6c90d8a0acc15b807305b241e283dc2b720f3081c14a50778e66200438b507583a61b14361907385a60f1a838c6c520df01c40be5053a0a6061c0378c54a0db1b1436181d3078d41ae12b8cf0a0d3033c02e506783b240e2832c0eb0251418e39187e30e91418601e805ca0bf20143f5505d892e120a7fec0751ff9416e2c2904ca0b300e402e47dd90061f7282ac6c520a908e636185b6846308c400a8238a0af118c031505581e60602829c183030a061c6378c5520a30104049504f8966413630f8d4ca0971b1436183c2a093411466d503f814a40fa823c2dd208b0814121504383ba04a2820c205048940fe05383c6a07b00fc030503b807e3f5281cc6c5206f01c40c043c5898e16da1e1c3c501620f0a370c64b0dc11dc634f84030b221492385c70b0ee140ae8158772a06b083c1088698a0671a6c2bc86bc81130224254503182ce06323b0c8030ec140be8008024a05b1a6c28085750226149a3b5c8050ed540ae402875ea05313f42895027824a0d2a3f7c7ef0d091ef639e87a78ff21e9a396c6c30dc11afe34d86be8e131c2439647798f7a1f0c3bc50258f461ed640287b4a047037417a50218d361af2383c7b30b121c1c3dc501f8b16407634287b90ff21fba3d7c8050f5d406e362839707320c3414750198e7a1d8e3fc8762a02f085416d828ea02b1acc2ac9013824a14d227bc591081a1282278c4f1015213da808c4fb0a21403e0098021082d403610482072011402e1cb900900e6081c16c828e96df131c5b745438a8e150c07e4b7781b201725bac32701de045a5b8c3e308fd2dbe29e8ff28c3f01d426083e30909185630a8b6f0c1a187c5bb4b6f96f2183c5ba461596e62dc430a8b6e87371b141d0839aa0131b141cd5007815202cc0fa5005873e0c1c1985003815e0092800c20904161a627ffc4c108613ff626184849ff7037c7fcc46500bd3fde338867905aa132c05b4ff581e2142a7f9c1d50b653fc625684dc9fdf035c0e881f49fdb035c02e4feb81ae118c02f41fd81d604620fbc1fd014a07da7f4c943074228d2360c69b0d813f9e05881f89fcb1b0c3628a849fc703640304fe181ba0bea7efc7ff0f3111fe03a84c108fd3f76613858518593f6e25d84530b6b0f6c21945b18b6a02cc2d84fd983aa12f42db4fd78976116c2194fd581b6118402f4fd38976116c2184fd1845a08940124fcf8b2a0ea43684fcd8b2a1b427e5c7f70f8f200c3e34fc988e2163a07dc0fb02f53f1e281850500493f1618283ad07093f0e10682d704953f062cd84ff0b1109d611f835b04e9134e26984d716d5) (ReplayFast.packedGroup 6 0xa4415282971962312a620c3b703a206e4059868d0b56169c29785c10b8a310467f8cfd08b246363058436988308f405886c90d8e1b0c152913d036623e40c382511881462e36486c70d8633946738cdd0db6161415281b31886061c47c5189816602c405586c508d21214011829521a9461e25b91670372013c03480a10e361f8c3bf83b703a2077430f81b90d861fb48c190c31a59460e36d838107a60ee23f6c6c50fda32ca8b7c63114c5459e1db81d103ba42f411e80b10d8a030c06280bb018e323c6598cbb197e32b461e8cb9054a417465587ed996e0e04318858514c50ede1db87eca187161436ac6310da942f61db81df0fdb31dc12f8c8a89eb12d484243b78276430c27a83b70fd9191614b8290876f08f412f8ca304be094412b8343059206e405980b1009e1b0c362806922de32b48b3916904060e044df83b70efa1dfc3fa87e30e8e191412090bd197d45be1a181d518b61b0c8ba89d70b3e272a8b2c63119ed200e0ea81e1196513d627a87eda18604ec058825f1a6a41b465e459d90061fb434244f5a18604ec27a859d18b7097c6ab4847852e0a022cec1d504be32f227aca19068645bc16486c50b3a13d41d7916489eb1b0c27a859b141113d636188470b32048c11e81b9009e1b1c34789f90a92187c64e84b308e227a427a80a1211e1c6400487f50e8e090462d85f9094e3f6c25244f58c3e08f405980a50162031405d80c7192e30ec64f82a508b243c427a866f19491676091859922de06e4361868f00d203a42c29183075e28242cd859d13f2423c2a480c700b2187c4ef84591a89460e36186c5137e45962cf89b2a18704ec11e80b1192632a483681d519ca33b48b290c322f31b0c362916f075a0ec45335165827632a40ea8ced016241b4672823d192602cc05586c522ca337414a8023090a339c2c291758d861b144e48ae3076628a28b2c13b1952075467680b120da339411e8c930d8a0e0451490c38b0a430a898c58515c543ae8758cdea24f095c12f8d14a2430e041db50dd998209ac6774cb1805232c285ec5f90cc132c60c3807c98bf341489e8cda98b708f4058825704a2448464b423d839e08f48b28c5f016602c43619143230632c48bc8c5a996301ac03690d498b7450c8b281cf18b604ec6554c5ba2ca073c0ec9055037202ac02786c5217a0504893813b196232cc8ba8c5b058a00a407680a102fe1c540c187ff0e1a01f414b829d21ba329a85ec1cf00aa030c85e80bb226232b28c2c2c5057634228bacc3d0336316a898c16310ce073c05980b10d86030c0638cb9187a41748ba8cb6a1bb081489890dca30745940e781db230304ec65d517da2fa45fe30f8d48a2fb02cc05886c3096a441c6ac517b8c62352262fc13b195100ae014802b1886066c62f5179896e441c8275177859a34128bac631221632fa67accf7067a33d2661d1432102330a8b9ccc304d6340a824c0b12091459611e816310ce415463b914318f2187c6418631191a458605980b122bf1b0c883c6090cc111be2e284de847b058c43381cf03b6076482a81b9016602c4055804f0d861b1411e916518e6320464480c30592457c8b99161220e028461c87150e2e1c6401487ff10021fd438686fb0e8e094463a913d18f2080c237824102fe17e40c1866100fa323413f86db137d45ce82a916504ae31ea8b8c4b7209d45be36186c513fe0ebc4d8516584be45928b6d13d1a0545ae3f1877ea2d332ac89e8ca6a2cf030c65e5165839e04ec65e423d83b208f41a1916384be34d211ec1d920aa08f412b9158847b41548838c390052076c644915f03b2320416481cf18e6030c0dc804f01624584050871710021bec38a87ff0e1a058c43380a501561b1411e846f02fe060c03e829705e911be82a81cf18e602cc055802101ca03b4242800f18ae320c237818b00fd441e82a819b04a231d488390b2a2c301ac0338c79054a30e28afc4b30c3e320a8aec4b30141456e25990f6a2b334241a18c7aa20f41548838c74a2af286451847598e3a0a043e08758a0f31b146628cf300e641e28aac2d50cc1453e8a78ca4a27b081c89e5153890a33328a8c1df0a7e04aa8a7c3811a091e2e3fa878aa29b0b3c66e42a580de1b141528290a29742b405051498e2e028283bc381014241dc0b54fdf8142137c7ef8714a28f0b54338514599e60e04684514380e6445a8a0c0d305e944fe1fd8fd0a27b1b1403982a30525449e09a9126a27703ac821513987020a0289bc6f1166d44d627f859b0b1505f603886c90d8e1b1416882f5014a034c0be903901da06da899c14f0286315a898c0710d921b1c3628013008e010c0bf8181039e06da897c64d097619c2896c2d105e944ae36486c5056e0ad4894c2cf0529445e36291168eeb200c3ba5127828e31ca892c03b1fd9448e3d087810e254486648911f81a60aac17a50b380de034c15590b2a23b03740fd47058e0a1e8288dcc9304be328a88cc03f00c5445e10682d70529219e4338a1921f91c063ac800f0f821c0288ac2d104851d3e3f4874ea227004c01c9111836e05fa887c7e30e3544360529092a21719bc32f502b85a2411264cc2631921219e3628867137232641af904b06e6346a64cc6c510ce26e48158c9906b628c2883c6c90d8e02c405281cf221e0bd2815c6c50d8640ac19683c32219)) (q (ReplayFast.packedGroup 6 0x1164279505383720294055818318da32648298cb30c3e06140c38d2d18ce312c318804108f6121c04a50538d861b141c08a6714c6187c824c6db22f5326665f8d3920a60e0414b817100120a02636ccf71956340468286db03d2169a38fc71f014100de11e83b72286422c0dc80b30162013c01b81d303aa467c235919d20a2028438d871d0fc61f043bf87e51882187c04f83811006352436d83b90dee09242fc864890070e0436186c520911bf664485851905027e82d8d58806f0edc05980b118da07840ef846b006e187c8af84f50276027a27acc8d096a320a235c46b058a0b1c8af8d3888d7450c67b915f210900de01b8c6d03be08f41db9143211606e405980b1009e028438b88010e661d4c30f915f050a11ac0b5800901d20a1c8468c8c88d731b414281e10b320e048c98cb2850b0edc8a190c3195500de63681df1006310401b809f89ea32fa01bc3b7228645cc64c823d211602940278037096a187c8bb4037830e027c0b281670d8a41348298c55095a11cc23582970556354c523828519b600dc3aa87f50df945ce86a84b51a09200e63681e1076e450c6208803108f42148cc480398da07846208167030608f41db9143211606e405280ab009e028438b88010e661d4c3c890bd0c3e211c65f8803196e330c3188479050a121c03d8297013230f2423c1670306077c64c823d076e450c8458185030e04ec62b8c392166211a85ec3b72286326467b90d51a0a42f4859917298db31b48be9181191145f663685850c3e32dc8bbc13b190531b61db90512286467411e908b0372013c0ee919f07020b140508c6d0e2e2004399875322ed414605980b122be45c48be4c6d83060edc8a1919d03ba467c1628381047a422c0dc804f01421c5c38d88010fc61d4c3bf8c412342356465d861f030a061c6a48c6d18a218c48288297050946868cf82c50702161482686db0772079c30f87eca33f34cc30f85851a59467686a85851a01466e3188d2ca33333dc1638d38a32704ec8c95177a2ee05aa630ccab030a31828bbc00922ed211e63c8c3918ea41441008846a2ef0a0414b8c9922a7029405882f4a20f0edc8a1823d21bb219c8788ca488fb18c423e50c3876e450c8cc50bd876e450c655823d192a1b243638c450366061c8cd88f98d861b6c2c288f8a10b0b148bb5081823231627efc5c51fbd326664c908120963422840c3b722863264679823d192e0e0405980b10d861b1430f8d0d22be345c824c6310dae2a12661c2c50702002c006817108ea0a1a64cc3b7016602c43619107217a08f41db91430d86412c64c8803193634e467b8d33218643da64cd0dd076e450c85e823d0d861b1482484f51932323c6558381146e28c4318908489eb12d427a4c9983aa0edc8248c990db642041318cd4993308f41db91432116412c68a81b9009e028438d87e30efe43741dc8c9904c6330a64cc23d076e0e048408c98a0930edc1319048a1bb08f41db90bd20960f4486e50858db645fc0ea908489eb13d425b9152a32f0a64499515383aa45fa86ed1430d86200c64d8d3919ee34cc87b86310b0a1bb45e850bd816602c436190dd0cbe412c8cb90bd079e34e43338d34a17b43741db80b30d8602c432f904b0d92465c1759143047a1b1485e9153194a341487482af040a0edc0588242a2a70edc05980b10156098c1218cc321fa008c102863122a5465e1db80b30d8602c486e865f2096450c362919705d22c2c5198b0304fe341467b86db233734048ccc1df027631e28cbc3b7228602cc36180b121ba197c8258d15047a06e4027919721161b0c36282ef161628cc5818643229e34e28cbc3cf217b0edc13190bca32b04ec64051939a66077c64051918e2a02828b0d05d1a5943a61e78381124943766208672a17b42046644d15a30a0afc67b4c41a2c20ede68a90eb076e074468a8ca9018608f4649806921ba06e402790bd19da43a405087150ffe1e6405986c30162310432f86630cde33bc67485c5089a137a8c4c61f095a352268acd15217a316a8b3c0c5018e32b43378cb89a2b459c62083b703a208f412b825104be32f46518d1501661b0c058865f0d8a19bc66c8d510c3e44f42e28d4b1a0616148c3c38114c1459e1db81dd22c543761db81dd21ba0b248b150dd876e077467282c5057e337466f913d21b931061db81dd1882413e82782cb059a3392827ccf1059234e2620d167076e07440ee90bd016202ac3628c4119e232fc69c8d59209e341414a820704a2336a827c23d194a01a40dc804f209e028438b88010ea61ccc052838104060a0414b905320b605ba620d167076e077485e823d188233b46998ca1230e34041c09189231f12d48bf5189a30e3404101823d194201a40dc804f01421c5c4008753050e18c48bf5187816202ac36282952263081c1288cd498830edc0e881dd0d8631048c3918f231246446548ce519ce337c36d9130a32302c412b907984a241e2898c3cf2261463e11e918aa30f310411e91872317324c12b8c96988308f462088671926462c30f90f0a31708f4658d13d04a23242620c3b703a2461c6208ca904a245a2620c4b722ce06e402780690142461c8c4871b0fc61efc38a87ff0e1a0edc0e881dd047a02c405586c52316463c36d8c410b0a33ec14882a5052e32c4626518f80d202c405586c519ee) (ReplayFast.packedGroup 6 0x1f043f286690c91016602c809d0b0a35348b881c700d200dc0278c5b19f60b1c64c885b1a5a1fb406180c509ea32da42dccfb0d861b141c086db10b602dc0708ca6993312ec02c4c5b8b0a05a202cc09d0b0a45c40e38069006e013c6a280c700b20ae4050871b0fc61dfc64c8cfb18b632d669682dd05a60a1262dc0a70b0a316c6a64c99815a445c167828480b316146a280c7013a35348b881c700d2013c02c816919f60b1c3f6c0a10e361f8c3bf87ec950f351436186c5196e171453947ed806e1b0c36287ed058e071c36186c507021b6c8c1885b077232dc05b80dd07a234320b4c6c502d101662c2809d006e1b0c36280a900b233ec54383c7233d2a1e2c28d4d1a8a0e0436d86710d861b14543866b05f6343262dc1c7058e16148c181fb196d016605785850d8a016204ec09d18b60b5416f8d1304ae33b262dc4c9013a457c62d8cec97431b1488b8ba0876f031405d8c46813b027416f82d50b0a187c142cd0d04ae339a04ec585006e1b0c362809d076e12fc32f82850fd90ede01b86c70d86132432f8c9900ea120c1db848499331b0c04e8c989043171442844f5a0ea34321dbc3dd076e02da04ec585013a00dc36486c30d8a13d425f865f0cde08f41428cfb1a1a329c05b806f189a0acc14d8820994f343467d86c90d8a037c06a8cb7174b31341598701853643a211ec6c90d8a01cc1488295016e081c11e44f5806e1b1c36184f500ea13142418485016e197c1ee83b7876e12a227ac5850992457c673825f1a9505a60398059a22e0a541038058813b02740b482e1174a34ca0b4c0370d861b145d283c71a6502760b3816900d2013c04e8701099a329c15c82d505c20b6c27a8cf722b6342405d80290536452c03e4ca78e0212fc01b86c30cbe329c142c075050a120a653c6c3013a32662c280370d8a1fb61e38d2c8e03027438082e1233d1c063f68075098a120c363848507ba1c0425447ed813a161401b86c30d8a1fb46964ba58d8a0e046808073222e0b6c5d0c295226233b2593c5f9099219823f6c2e1078d1c0601b86c30cbe02dc1dbc0d30cf10a1627680b6813b16143628381233a01cc88b82db052a081c04e8058847b035415b409d8d8a01cc16d829500461314242405999ce094466640378d8602c4059823d006e031405d80c700b2325c61d8c9f20ba442c8834059876e02cc05886c5013a074c0ea861f050a457c38080591a6635246ac838122dd016638082850c3e02740e986c30d8a1fb45318a6700b21b6c8cd40598d860a1436287ed14ce016451eca590b42298202cc3b7050a02740e880b1016600dc063915f1aa60754362868f0a92116402c8a388fdb1c0405880b3076e457c142861f013a07540e981d10d1e0e046408d391a5a18c43f68549174234c23f6c09d03a602c405983b7006e031c8af8701070234e405d861f1a5a18c46258d2f050a029422c8b2709e6126c69584471a691c0605880b3076e00dc063915f050a02740ea81d303a2450c3618cf718f234046828cfd0db61c045d2853119fe1164595843107b633e42238d028e0302c405983b7006e031c8af91431a0a02740e98cf703aa340436d81d119fa0a14361868f0a92116402c8b2a850b00dc05d80c70166187c04e81d503a607441db914301621b0c362868f233e4674142838122be027c3808d490db61fb42a48d470a62297a3f6c09d03aa02c405983b7006e02ec063915f013e074c8cf861f0e02352436d8c4d1a8a450c8ce8381014a1b0c3628459147e13cc24d8d3b088e352a380c09d03aa02c405983b7006e02ec063915f013e450c8ce81d3233e0e040e882850b0a18c438081431aa91c0601b80c703aa353c05d8c51016602943628459147a13cc24d8d3f088e355a27acd331a5e312c2c29160850b1bf461c905d190902768258037018602ec61e80c71972417465b83b7228632ac1428cbf0c621b14659809d07020f645318cb508da126c523409d806e030c05d8c3d018e32e482e8cb7076e450c6558285197e18c40628cad013a08f48458cb30fda0e0465d81df18e603a427a902b194d13d6027802d04021c041434285806e030c05980b10d86459c32f4037876e02cc05880370c3e457c8834037847a0edc8a1908b037202cc058804f006e0a140e881d303aa11ac82880a10e2e1c6c40087e30e661d4c3c887bf22be187c3618c9909ea430c07481710702423669990538daa34b227acc8d09ea34e264cc6c319ee340468286db0b4e310637c8ae289eb03a41c08170850b00dc11e83b72286422c0dc80b30162013c36186c520a607840ef846b1882326430f8285211a1ccc400871709ea0282846c16d02de03a41c08c809933310482981df03c200dc36186c50306423464c861f09eb13d487a838114ce298c321813b197d32660c1908d188202c405983b720a6078423581df006e08f48a1908b0372029402780a10e2e200439987530f22326430f90c301d205c41c0813b1965430e6408c83217b330c23e508d9882414c0f090bca0a70edc05980b120a6412c235505398820edc8288037047a450c84581b9009e0284825871b0fc61efc38b88010f221d4c399908b037202cc052905302de05b4005905b070234e430f847d1a59416e38d87e30f7e1c5c400879119ee43546558d011a0a11dc36d84870b4e17142e08cfd19fe))) (q (q (ReplayFast.packedGroup 6 0x3846294557838a34c402c80370d1a1b0c36d917d110a169c2979169016e0b3c67e8557087646322abc0590d862cac22c8cff2042155c5ea516982c61b2436380e101a603748748cb90366459e0c388f899871a341eb860b087129e60e28069009e028438b88010f221d4c39980590d8a354c53c904d01c20e041018cc308ee213c0b78281090e01ec0c1829701323152698c6c305aa197c3378d3119d1458e00180590d861b1426484bb1a9e33a46a986db14ce0e0467e913d04a233426aac38119f31b645334a3990021e42001c003006e1b0c51c85b698a701cc16780b6974301d42414a39898e000e26b800322c6339226bc4af2311000e0e2800300b201a401b804f0d861b1426b904f01421c6c3f187bf147233b467886db14ce22142d383810b8a337465482cf01ba02da51cc069038a013c050805b147129662a0812a9473187c38b88010f221ccc0e2805900d21b0c3628a3914b20e04533816f03062e8423e9180974300dc5d0917294b3187c38d87e30f7e1c5c4008791038a016403480370d8629e46aa86db0b4e2cac2de8a59059e05a48bd847709aa2f4a52cd0d519fe11dc22a848919f128e638b88010e661c543ff8799038a01640348037001605c40b682510702060c53c8ba122d1135e0e2805900d200dc02786c30d8a0b5432f86610c3e198c8bd84d718a633b46778cdd089a0b141c080a114ce28e438a84270ffe29643cc85a109bd314e0e2805900d200dc02786c50592028438b88010f2233642268d4b1a0611dc245838118a6213c06980b699b3013c05087150ffe1e6426d825f04a2352c66c848b223e314a26bc1c500d2013c00584d719da33bc2268cdd22ce0b14050517b8d8a01cc148916d85e602da8b3c05900d200dc38a87170ffe20043cc873308de05b46548183174303740fa44d7838a01a402782c901421c5c12f82511002352c66c87330ea6330c8b6400380b201a402786c3015e02d425584d71a66071c30f84c91a5a413c3f680a10e2a1c5c3ff88010e1a1e445d0800322ce1b5636a8cf6a2cf1b14152829118960a5c2458080974311f423b8cf709160a9462544d789560164034804f0d861b140e284c9209e028438b871b10021f8c3c887bf0c3e45ec5d08d4309ae459c1c0847d14ce460636d8d48a2cf133436386c31aaa1b6c2d384d108ee2d8486a82a5094935566a48d0108ee0a942458c5089af013c02c84c9095601a40e2904f0142350c01b871710021ccc38d87e30f7e45ec5d0844b08761c743e087e50e321fd43a386c307ae002c00681710702355429784350bf209041d9864909ae2f1a6aac1c5095602d405786c5013a45f46448d011aaa0a542a091669a871c5c40087530e660714034904d14f2330c6a1517b838a12ac67685c319e12e8630f871b0fc61efc38b88010f220714255805922f6350c5d085c38db6170c2d34ba1895602d4057805900d22e826a1c71710021e4439981c5095602a4057805900d2413453c84770702121c244848b02de350c62a8183008a02525d0cba11a9211f4680517d8db616aa8bdc71710021ccc38a87ff0f32071425580a900b201a401b800b02e205b41288381030629e40f991698d8645a40f48bc7178218f426f517799ba0a94621517380b21b146ac8cbf14f217148c35167803e04aa8b0c0a903f5456e2458b5898c304ac0e280b5015e01a4362801f01ca03ac14a817102da0e0463050df8d860b8486f50a98d8634bc7ec8cb2950b1b0c36281bb079632ca53dc0750909291e33186c30d8a2a1431f86c5215229ea522c6c700ee122c25286c30d8a291c5268641148944c61a191078c6226e287ac2d1016d43a662782a519f9417668282a518a9414616f90de9aa30b7c8af4d3f879e28c269cc6c3006e12ac2db409d838a01a404e4d318d86197c337825f1aa133ae05480b505e932d601b86c32142131c63b85bb0a7a050c6754ca79a22050c63d4c99816a16da02cc05918bf00dc62dc6c3078929e66828073222e33c41288c5e922700dc0b2446d857e0b2466f423d8d860b6c32f823d0cf1059636190ec813b03a41a1908e80b3187c04e80591ab200dc6a481650172030c06280bb018e32ec6898c511a9e41d40378d33054a3404318838108da0b4437dc4bb016d11b66ac8ced08da17ec6ab446d8d1a1b143058a78854b0b3c152416580b235240b2904b1a65059604e80591ab205948a188031a01059604e80591ab212d403481c5009e0b34050871710021d4c67681651a0218c41c08203050d059602c8ced013a356425a8069038a013c16680a102ca095c689416580e61c5c40086fb0e2a1ffc386805900d2013c36282cf054a0a4414a8c51052e07fc01483d100fa11b40b2800e922302a417d485b80ea216a486c3dd01a612a242dc4b901c202da3f6d04b1a710b1e36182c680b3187c02c43d180520202163c913122218ec48640598b0a016465a8585058e33ec02c82b9013a35348b881c700d2013c1c086db0fda0b4468680c501421c6c3f1877f07a20ee23f6c09d0b0a35341638cfb00b20ae48b881c700d200dc02784f500ae028227ac58519ce1b6c1c081c70e361f8c3bf87bf07760ee41a186fd0df216a4297812e858f02748b88069038e016415c804f0b0a0b3c68680c5015a445c6738d4d05b234b436d82c70bf6352a163c0a10e3a) (ReplayFast.packedGroup 6 0x12ac6a885c320e601645e5446b853624aa0b7c009000605bc8b881bb078e12d469c917e878f3414039911720d508f6004917108d634e46a741bba132345a0b7c009000600dc0b790d50966244c680416f895608f2004d04b110611ac001805900d200dc02781bb108e450c68a80a10e2e200439987530f2229945e680091a5e1fb430f8d2d18be18c423e847b00160034243816d0506060c14b829b1896035404c40099a2a06ec03486c50702213c0b8816f078e002407380e903060a0414b829b0532187c53c90c320ea42846a14a7998de315466d804714f10f1e36186c514ce298c33a83c71aa52f36532846b037601a402788830006211c8a18d1501421c6c3f187bf00b200dc3618d0519ee155c5e685bb1a861b6c3398d030cce2f4a5e6cd0500b214bc67f917d1a852f2e8bc917494cb11ac0dd8069009e220c001884722863454050871710021d4c3998bcb179a29946974bcd88d6000c02c80690d8a0e04427817102de0024073818305020a5c14d829914ca31ac6278cd1179e011c05480929797450c67e8a65897e3542423c88320e629940018059179633c465a884719d92f2e12b888294f303540494a6588d606ec441800317964614532907300d2013c050871710021d4c399888300b21b141c0884f02e205bc004818305020a5c14d829904ae29e25e5c4c91106000c8298bca837707140dd90a9047129e662190b519812996441846b04ae33a2441d04b08d6000c687805900d2013c68481c50b86345c16680a10e2e200439987530f22425c4419143217a33ca441c4bb1a12345c02c8ca71a26211e36d86730d862f443468bd30c76182c5e645c388d6000c68784bf1a12016401b86c30d8a08f4653914519f2344a235c46b096212b426b8913209911de1c08343136111ae82584cd000634c433a8059006e1b0c362846b0b86330c8a18a79108e19ac23b8a651a860e0467f85ba908f34c46619143108e01a40278059099a000c33a846b14f20714050871710021d4c39981631105330e23590731a6211ac26680030cea0164661847704ae32d46764cc39a6241ac23545c388d613340018d310cea01646619143108e29e40e285c294f31fb467b866b0c3e29e22e1c069009e028438d87e30f7e1c5c40087530e66450c26680031a6219d402c8163098e350c2e188839a0a453c4414cc388d641cc02c8d31099a000c33a84c704ae33c467684778d8619ac36d8bd288d713340018d310cea01643618d091a2e11ac30f8073222e34348288ca71a261b6c8248476994f00dc36185bb0a8e14f46534477838a01a402782cd01421c743e087e50e361f8c3df871710021e44698805922fa1b6c29785a70c9213546618476a0a3000c039911719be09f405a9078a0932f4431d8bd29a6313340018d310992437a698c4cd000634c42648bce9a6300dc36184c9209207140e18d30a0934124828907384ae3392828c4cd000619e482847d38b3a1f4a829c03704794146034804f20920afc050871710021d4c39990510702220a828c6c32092132432f82db1795412600184c91aa2449c66f4bcf8d8641425e5c25719b929e66968631179d220e02c80690d8a05c4532800905d60a02235c6c30d8a451468b8a6314ce0f1e31e8a6482d31b0c5e98bcf0c822f2a001c059006e1b0c001914305a20f1c255816922be45c453c87ed08d6038405b88850c86220a53cd17100b234e46a1446b8d8616dc6a743c780060b4401b86c30d8a0f1c235800305a2450c02c80370aae457c829904914f241ca829cd2f0fda038442d9053016d29e6362838120ea213c53c50738d86341467b8cfd0db6038444280b68aaf131c2648a8520e6155c6a190758d861b141c086db14cd41ce26484bb1aa52a1625d8cfc94f302dc0708d5288d7000c16880370d8629e423581c503862a1483a8d318472426c640446b9a6229e4001803708d635448248c5b1a65414e62f8d2ca093450c02c80370d8616dc6a14cff8a8e14f463c814319fd350e3628d011ab2187c1c0916f1a9111ae034804f14f2000c168846b0142450c02c86c32092350c67b87ed0c3e414a824ca791aa2000a6a1ca7900060b448a1805902c600dc36186c51a86037405b884f110a1b6c8a74d438e361f8c3df85990006450c02c86c30d8a45cc36d8a670b4e0e042e28caa90e7122c4394a7980060b4401b86c30d8a0f1c53c4d31800600dc36182d1219528f636186c5147a299a53cca79098e08e253cc0032286132402c86c314f233dc3f6861f098e423253cc003228613244238069009e028438d87e30f7e133402c86c30d8a350c2e186d50702298c533863d0ce2299236ac4c71a0108e60e281c71a65000e01b86c30d8a41cc0014169895608e426b4003800605a401b86d51a6642a485091948dab000c0b48d2f01c2016401b86c314f2314c3f6861f1a5a317c05b82cf0da9317e03991651105314e36182d5221529e600181690aaf12ec6974169800600dc3618169095616dc2ab9171231e35622abc4ab0d860b5432f861f0cde353c2598d4482d3317c0018059006e1b0c36291631a6205a46768ce919e21b6c0708a67110a02dc1c0914c82d30714034804f0006458c698904f01421c6c3f187bf00b21b0c362861f14f205a41c08a632092299a0b4c61f006e314c2ab90d5059e05a2629cd4f1a02)) (q (ReplayFast.packedGroup 6 0x305c60791311865210606290dd001633dc66e8c791a0a0d0c62d84f49077128441cc45700c113d63618d01233a08f636d89fe818b002c00186c705aa11ec11e8867193632746088c9318e2327c06c8343099202dc03780c5122508f6005823d0992316c23d82d50d8e0f1c06c80b700de129427a8d2d233e34bc4398c4a89eb1b141c08835109e215442586fd08e20d0c673447798ee0cec63f43c780061b1460b8c0f18423f7423b423d88f60b5400186c7183233dc67d8cdd18f203641a184c9016e01bc420883b018b129423888388017002c11e90dd078e03640fd800b047a437485083c701b200b427a8d2d1966467c3f6863110ea116c85380c511ea061c62548759a6632cc69785c5178113d685090dd21160e0443a880319ce32dc8bf805322e21b6c83a8a8709ea116c05080c5017a313243ac381214203643628cbf013e121422d90a7018a22dc423c18718a912162428d589043429402e4485890a354a36ac631148e2a022abc4bb0aae34b46a48d4d07021b6c54345578aae34cc2d5c8031ab1155e2c28557090a32cc3f685c50c622f02242c6c5070241d453085c5197d0f1e00186c51842309c61983810c62298c8508fdc847b447411e42858b0a000c36186c51aaa308211ec47b05aa000c363823d10ce32746088c9f191e036426480b7214201bc4898ca1094a11c42e28874847b0b5400580030992428411e8c2d01b202dc008800300ba30b211ec47b21420b5400186c5047a3f748cf858501b20e046a28cb7104202da11ec47b05aa000c11e8381184234bc65980d90b8a220405b423d88f60b5400186c5109e298451e80b70a82036461585bd185101666a280cb196d00ae0018c13019630a2005c00b000630647f690a51fdd002e67d80591a0a12d466e80530006306406c8c95005a422c655802b0016028405e90591889031601c8fe28017428438d87e30f7e1c5c40087331a0a12d40018c1901b234042c28c6d02da002c82d402b995633ec68284b519ba014c016802b0142032c542402b9a0a1b5438d87e30f7e1c5c4008733096a33dc36d8585005616aa02cc0031832036436182d50992198405b80110032017c213812a806f00e4834402d805a0b141618ce4805b220c67b402b8a5e3182001d04b000600ac8818c9b0d8a01c401b818101da04d4633402b8c3e08f40159143179a1b140388037030203b482a8a79047a00ac8a18bcd0d8a01c401b818101da00b482a800310ce0edc00188672286015402c863121a1030e05a843080b309c46ad402b805a000c01b86c30d8a03140389055030203b401581c900b2131c2dd853d2266321a015c02d050a08f4827802d018a121413e802b037612d41e3402ba1e60a5c03686c500e200dc0c080ed20e2060c0619055009e028438a87ff0e1a211c12b802b00fa310c15390e6908f31ec09a8c62890b29945e94483839201648508c7088fb11f464643b79a1a33cc3188d16847b13246a8802d21d600b489340c58006462a061c0370186031484e83b682df461468a8cf2805b000c433823d005a1fb40b7863121ed05be016816f059e33da016c23d006e1b1c0168a6722860b444238b45179a133403a8483090a243487a4a678c3e08f4016803717a2299c4234bd399e2097c6ad4a67859e1b140388037030203b482a8a6714f229963628071006e060407690550006219c3188a6494cf1b140388037030203b482a8a6697a3000c6498cb11799211e36486c70d8a211a5e6c00321b92d160018867006e327c652885b21e100b6001802d016a02bc11e80370d8a2f3425d8c9e805b02d4057823d000600dc36284c700b22f448a19085005a41540c0801f01da091430f85f9228642140018059018e12ac433804f084a2d1403580a10e3a1f043f28a670c6245fc6a586db0cca19225a2c4cd0ce21b0c6828d011a061b6c332844d16892f4600184c700b208f482780b5015e00dc362802d179b41540c0801f01da0a5430f800310ce2994533863114f3320c09a8c6894cf323409a8c6e94cb0154868402d818e12ac05a80af0006219c02786c5194a187c8788c9d227a0a94148806d192230ec14b80a1005a122c856808088fb18c463c423d800600dc36486c70d8a0b5423e823d1795244e363807100de01d461d84a510e63272441c2c919b908f616a8003006e1b2436386c5047a11f664d807120e2060407684c908f908f623d82d5000600dc36486c70d8a132411e8c9f108f01c4838818101da11f623e80b6847b13246a88003047a01c488d423d88f6211c264861f0d860b5432f8663047a0b140358003006e013c62d80b700b2135c06e80a10e2a1ffc3cc888319ce352c2268cd89107198c23d88470006219c2388ff109b611346ab85c51979211e0018037018602ec0638cb9189e41fc64f423d88f6000c01b86c90d8e1b1411e9143192a01c4838818101da132487a847d81a603740db447b897e314a0b7c003006e1b1464d8cf700e205ba11ec23d05aa000c01b86c30992197c30f866322f6435467e8cdd1a0601b425682c9089a316c02c8cd8847b02ec06390e882df427c0c040598392073464490551941002667d913d1999000e02b904b0012000c02c86c30d8a05bc23d9171037608f423e838114c6299c3218d591fb232fc2e1c3cf145111f6004847b22e234e4699447b8012) (ReplayFast.packedGroup 6 0x312c25281b30916061c4734009801234d467280031842094c6648027807a2dda005c03916ed0026013802d19ce002c641834300f200246a540799a9a1a3436186c5070226fc4dc86410c1626da005c027005a35340018c27001602c405586c503a2077c6a486db00f20e040e18cfa80f335240018c27150e133486c402d804e413c00580b101561b24363868d0d8a00b403c81d502d244f415282950366008c062848500d2000c60b8c0f1866304c60a8c0b00a60d0c25a8031030e02f445690af08e222a2062c6c5001602c40558169052a008c00f801505220a5c36486c700f2075415281b3227a09f4016802700d206e405986870d1a1a3c06284a50ce2182c2f9843308ba115c35e852503c61c841638239068633a45229176858f1b2436381b30766420416341e38ce2354c62a8d5b091618520b4c00b00f207540168027014a1bec0b4845b21061bec36486c70d8a06cc0f1838109ea18c445d910d18b113d63628cf1197e31546468343047b061c45041e38d86341466e8c4518f232ac1a181870dae22c20b4c6fb03aa1a3436281e30ce2182c39a83810daa1a3430586710d8e1b146788c8d1ab60d0c4db87571376128430b8457135101e60168027001602c4055868d0d8a01e413e82a5052a008c0b4823d090b182c7eb423d80061b0c60b8c0f18663f746168343047905a6346860b02d101e6242838100f216aa242cd0519ba31e41a184f4805b009c00580a5016202ac36281d103be00b4241845b214e121400a8039052a027a242c0a500c1027e36284850702027c6a19075116e211c65f409f8d8a161404f8cbb18a218c40c388ba8b571b144dc89b109af18c404f44859a0a311465591671a01120e00186c90d8e30cc7ee8c2d182641d460c82a5036611d68b38c0a805b002c0ef81d1004e02c405586c5005a070c43985ab00b3161483a8484805b000c3618c331fba30b46148c130db617145e3402780d2002c0dc80b301621b0c23d86610cbe17e4331802719ce352c02982c9005a320c074834300120e041018059048235243a5874703aa1f043fa8cb70e721df40b581e722410026129800880b30d0c07482c900a61b0c3628381040626c44df82410b4611d43a5402d9a8a06e405981d103be32dc02c8d4909ae028438a87ff0f3211bc21d843f089234ec6a383db0a8210c2013c00b016211ec05280ab00061b2436386c50906009c89e82a5052a129400a8bcb005a07540d986fd1066017460b48338686322c1298c748dfb2f2c3ab81670df900b62c28cd519da094c6ab40278906002c23d80690372029405580030d8e00b401381d503c61cd41c0883318ee305c6748ca900a203a401c84ad0196028438b88010e6605ac0c1883b012920ce0ea80a5000620cc1a19059181d20ce1018053016202cc36186610bf211ec0dc86c70d8a1d5c4dc89b104821284239874b008a1f0438e80a10056115c7f14735814a000c82c8c1883c71b2436386c5094a06cc0f183810eae08e41a18ce9195220cc62142398d8a31cc64288331871078e67e8cab19ba311463c848b030e0d0c4534027890611ec00580b300061b1c34781e304722f2c7ee919d004e00e41c087570942115c1ed8feb0a9210c211cc6c70472129439a838100f21d5a39accfd19ba31148ce848b06862782241c00b016211ec05280ab0d8a07440ef8735227a0a9414a801500ba01a40018c17181630b46148c130056305402982c90966122c24147358016077c23d81d10e6a21cc1c08821014a4162439c6c30d8a33f4655919d1a0221062e289fb178e0ecc530473583be11ec36381d101661b0c0588661014a1b2425281b30e6a0e0441088350b0a28f42138064906b1b146288cbb1a9e20ce0c3848b1169208600186c51fba30b46148c130b8a29823abc6c5137226c423889aa8e6b33f46558c45233a34042e2915a8e4b0e0488346fb800630641c08872890700c4857400b8016000c3928c108017002c00187251841002e03484830d8a002c03982cf05220a5c152913d038a1bec392873482d319c436384a504721d5c3908027068605a4674866519dd1c863618721142a190431d8a1c8eaf33c41a18d5320ba027c24589e08e6b000c0628c268df7038437d4725801601cc36282cf0387070c14a40c5800630cc25a8c1700a60312390c9fd141e11c44f246fd8d861b1445888a1075e228a2abc0e1097a02da0e1c0d90385120e00584c9059e1b0c8bd865e84731b1c25286c30d8a1bf46428c39091629045b083b313c1070e00a805c818b000c60b8c29182a302c164803109160304007d14b0101002e005800f0906326a007c1c5038608e48508c808017422c00186c30016031486e8841001e308469687ed01b218c439085570b6e1c8e0018c21233e21d422d8061007600e48528c5911e9155e26385568e43036437fc82103e5003e01686c30d8a0e040078ce719063534029820301d20d0c4df89b90db619046a48241098e16ec3a5852f08eb1f043928126801f00b41c0887301b2003c44183431006323203ccbcb004f161437e834319d9003e1c086c30d8a20cc41a89b1137211cc2c2847d0c6211d40748cf11ab2131c10185bb0a5e027409387230e421f8c3fa86ff0eae1cd4007828102d6009c03c82970306024c62a490d91420ec44594883900633c2439c0030d8a)))) (q (q (q (ReplayFast.packedGroup 6 0x1e436280c503be06ec14883c7054e0b1c65490c919590b1e14b8bcb08da071403482c7079e032487e8473076e11d463b80510cd20bba23ad0fd0d86014c177863d049a275c1a18c74876f33c41268cda858f337c68b915907a61b0c2d541bb88da1b140dd82c7195232ac65f8c7306861c92163cbcb038a01a436183cf019243f4239847d00a2028438d87e30efe0b1c31885c319b90b1e0e28cf11a0a0d0c89041bb8d8a0edc8a29156818b002403c80c508ea337c65681bb1a2e344c02982c6847b1b1451484d714610276004807908da071403486c3013a339c6868d4d196e014c1e780c9047a0b8c6a484cf0b4e16da171c003184e32dc6a681c500d21b2436386c30d8a45c436d80a115c628dc38a81670ffe23543a190a5036607c406785c50b8235147fc8d46847b343465b83cf0006309c6a686c30d8a0b8c67d8285070201bc0678a31146e11ac05b863d097a19d4519409d801201e411e809d18b611d22e1c3430b571b5c4eb45a780a601cc36280b5097a0a4414b82a70e06093466844cf8d8632641e34475801201e423a803700061b0c6198c131fba30b41e786db15c511d636486c70d8606cc1e380a708ea0f3c2d384cf00a621b436d8cec88eb1b2436381b308ea32fc65d88f9212631622d3c6c3079e133c25a82c718a216960c386d711a9133e6ac8c550b0a061c4634475800630cc6098475185902762368cdf195a06ec68b8053058e344c2d586c3188e02f41e380b50b7614bc04e90a118f50f1e03986c90d8a41ec14842c788da071403486c30b0a1b6c57181ef03da169c050910f0f7d08f662d80c484731bac46a41e380061b146198c19182618c41c08d3e838733cc4018d1680f308f4364800900f201cc16d86c505220a5410382b70386034401180150d861a3c05981d103aa197c11c81e30cf23fec2a48fd2847b1b24004807900e60b6c3628291052a081c15b81c301a2132405b41c380f21b1416d8073052a081c00481c319ce34341268ccc8387002403c807305b61b1414a8207002a1b0c0e180a50166197c11c85a503c508e600a80030b4a306a0e1c6c900e60b6c3628291052a081c15b80150006070c26580b7019e078c60d41c3838641a40f1c003219a305a0e1c0030d861b1460d8cad1a26033c2c280b7097e21046874079801201e467390db1a1901e63618079016602c432f80a5001208f40e881d5038608e42e183c6838700240e182c7078e185c0f141c38d920acc0018c1919e633746808c790b0a0d0c0e1891e847b1b0c03c80b30162197c0528009018a077c11e87350702133c2e1c0390b4b422433c44cf80061b1460b8c1b1826303c1e78343134d08f6364800900f202cc36180b10cc203140ef8bcb0bf211b40e280690d8e1b1415981b304720e0411e84cf19521c0462144cf80a6080c267824104b20d0c64544cf8406014c3a587470f821fd438e8755050e0a04239829b21c2028211ec6c519be32b48ac823d188d08e66798cdd04b2340a03cc00908da0714034800300f2309c6738cfb00a6080c1c085c3047233ec6868003184e1b2436386c30d8a0acc626829b017e24ac14089330ea6200438b80a10b4a35247ec8d45094a24a4267848f124e115c69d45c399f60e0468686c3196e0f3c876846b8d8a28a43618a371a92167c515428599f6343436486c5174901e600486c300f2170c7ec86150c2e0b1c11c86c31fb2000c1428c2c858f0e04004846d038a01a436486c5056611ac163829b017e24ac40f892f0b0a11cc67680a104061d62235c0030d8a3f742358c0a8c2f0e0406f86c31fb2000c36486c50d1e306c6898585109e42541578cc512560a746238039012e421c02f8fd51ff61dc46318d0b1a22143c52746158006306406f86fe8b8701e425f86c30b6e03122d5c003006e306a242cfd5094d059638d80a0818b002406280370d921b1c36282b3036605941c084850b56161465d870118a116ae3628a2912560f3c14d8c3c890b1b146568c471a26061c2c288b682cb33cc6228cab1a02061c1e78585118d031600186c51832306c6098fdd0702170a03cc00900f2031466e838102ca08e466f8cdd19d21b2436386c505661294621848b053624a20b2c0c519ba0e040048cdf0d861b1465483cf145216148768cec818b002403c80c502ca121227ac4ad218112160f1823980723fb20b5c0e702d5078e36486c70d8a0acc25281e307020b1c11c8d0f1a9e0a6c2c2892a858f1b2415986c5188e31442c281c3125508e6362848b1252290414d85851a25078e36482b319e631146808cfd0b0a122c4a581c3a12a42e2062c00900f211b436180c521da014c0e2806902d20e0410181e30e2e20043a98281052e070a0f1c1e31a1e32e46a780c922b9078e25680a1019a032c65641c38072033c03786c72156025c8538457094105a66798cab1a0233f41e785850b8a2b5a062c6c900121b1c36184a5036643b436482b30d8a03141c088350b0a22dc5208a61145224ac03d81eb187903166798c451956340467e848b079e1714553407988da07140348003182e30a460c8c1b00a6033425683810406028438b88010e661d4c140829705360a646058c1500de010c03c908701a2303404980e7030605aa03cc3810d8643b441040098012328c64980031822094c0138c90805b34bc69686c90d8e) (ReplayFast.packedGroup 6 0x303415f8051039200bc03c807d0e1e200438b84f5014230a42598fd9185901e60018297053643cc60c400d8012000c03c800b001a450c004802b013d05f68a18865037611f204fd0550006306c6078c13079e027c0998c0c813f000c60c8c1b0d921b0c0cd80ed18160acc81c829b03b6251436c8c2c80f300ac610400d8012002c006802b805607fc36486c700ba41a405281e2805703b48869038801b41540018c171836303c60990cd0266303419683728017002c00480710d8a00340e78181003e4452006c00900060a04004807900160b448a1800920aa000c3618c271826303c60c806d037e014416281bb186612d4318800d01c200ac61686db05f62c1c33186470fca1f0438e81ed014100ae03881db0aad00360019143183218c425a82c520aa303c0288c13037e01b41688c290056028438b88010ea61e440be8297050600341008479182a122c88f8c0a8017002403886c50016073c0c0801f013e1b14894409f8d8a0024038800b039e060400980dd0006027c02e8c20813f1b1403881cf0302004c83f816310ce415404f41c383862f2a0b4c16908ed027e06e805d1796000c3638c17184e303c60c834308e218c404f8c3308f61292005c0090016000c140c079184107fe01d80710d921b1c362911283c706dc838400b801600220e1c471013d05a619e834319c5027e1e389c28017002c03cc0d900e21b2436386c500ba4164009803b2221002e0b1886720aa01c400186c30d8a305c6138c13181e014c164806d037e0d0c0058c33096a18c460c90f3227a0a941678295052e3054605801f017a00c4007903908e2076c4ff86db1859002e036805300061b1416a847b185200ac25680a10e321fd43a3800b048207fc10182951831002e16a86c3164d00260049143001606ec86e400b80f20024005809f1a12000c61080d7228633dc69686c90d8e425402e8cc9055e00ec01c90a5007e0a646338c4b02d234aa04fc0031842035c04f4079801601e406b805d214a07da03cc079001600248a181bb0006306c61386c318660bbc7ec8675058d05a62538189091a224203cc00b0012450c36480dd038605a40f1909500f2037489641e38006309c4018c3282d3002c06e80092286000c60c90590012002c00191431832425406e82d10d92016204fd05901ba0b448a186c9212a016615a82f4805b074405b400b8012450c00186c9001601646108d2d1a1233dc0dd87ed0c6200b406d809f00c200ec01e8039214a0abc85c8c591129027e001845b184100b602c8d2d0012450c67b81bb0fda18c46598003184200dc016409d978e1bb456b4059801600248a180030d861b1402c8c271a1a32dc67d8285079e0e0451b8a3108d602746a6863d0ce628ca04ec0390996027c5e740598012002c04e81c300b205a41c081e3013d08f6102823282d3036c8a18cf31a0a32ac1e7845b210632ac36486c70d8606cc2d28c4480b30024005809d2286070c0b4838103c6016402e86c3014a02a42db41698cea1b0c6798d05195633f41e7866b0dae2c2a02cc16900b20e046898cbb079e08f20f1c6c70d8a00ec01c90a5007e316425388b7117611c445a409f81b6017204ed1430006306c0dd81e28017000c005809f18420b8c04f80090386000c04e8c20813f002c001809f184e0b8c04f8003184e00240e1809c813f002400581c3013e0a04171c4bd01b21b1c22d8061007200fc25384f2850300240e1809f013b19c404e409fa286000c61988031831002e00491430006002c6108d2d19ee03640dd87ed0c621c8a005c0092286027c6a48cfb07020a046a686db0012450c67d8cb70006309c36486c70d86002c0138c4d03660ad46668187053a2262140c003184e03646a48cb70d8a11ec6a285c500ba00ec01c90a518b222e204fc0090386120c8a186c90d8e002c0d9809e838700240ddc4c91aa10276364802701b20b448a182f900f3416415a4009801201e46498c9704b2328a03cc07900120274672416b85b61982064c03d00c1017e00a805e813b342412c8d3480f3000c04e81bb03aa01e461380c581ae07ea03cc069038a002403c809d0d8606ec7ec867503aa05ac0e180c501920a043618fd9000630a433582e301a207540fd42e3800630a436386c30d8a302c252848b14920ebc5bd40c981920b8a1e3c6c30eae0ebc4f441c3801201e404e81bb03861b0c7ec867503aa05ac163828181ae1bfa0b5c46d038a01a468b8cf11aa6014c25680cd01421c5c40087330ea605ac00180c9186505ae0018c3301ae07140348d05229e080c1408297053631548559087030605ac63742e380e6000c3628c1700a61d7414b8293040e4332163c0030d8a306461483810c6243fa0ddc09d00f2002400182c7184e35346a486db0192000c613909503750b1e04e800305c60b1c61680c981ae01cc3629095019201721dbc0d103f50b8e03c82e3058e34041c08631143208f2177c00318323f7483a8c2c85c73564163c58517950a460e881fa8377333468686c90d861b1467d82af0702465a062c07300061b1460d80d7212a0314064c015007244ac14940c58006017460d409d80f2002423681c500d21b0c362809d015602c40628ce71a1a353465b8053079e03241718d4903be320c87e8343134e275c1c086430c7a33ec32282ee818b027405880ab0012)) (q (ReplayFast.packedGroup 6 0x15d481048119022040c080882c9023201c0828810934f1acc813494b89f6154c289492f8ba209fc495c4710c6d24a627e8565020a144c493c317123f17043d6474180de006400880710e8201f2489c8f90686398c75c818b1c491cc6055873091f301bc0388f051cee062c71a48f58f020ad23bbc5250eed239e26785e49177086c3f948b780de01cc0388e371e0e062c73c48b584fe3c3a441c06f00e219ee33d8882915b123428a467b8cf63a240c48e4491531dd43b6488391063c2a453c6f110c5228643586f91111225637c8850910739f40c58e3a8cf706140c38e148a6719ec340853290eb1dcc1c248738426085434c486d8d32085480445bd8a8a0f9421c45a98b7a16a2433c0dd03a602da432c0dd03aa02da423c4c9086d09b61368ddf04b63da2136c26f04aa09b46e948419082211c37486ed1611211e60486f71619210637786e70de62c2a41dc5d10bd520d602587029007200c05b8071201120ce24584891c2d19fe70e81431c090d3e2648338868f0d1c33f834e904714f41f383390c0610ca410c0470239207e304824a900b208c37c8824900701cc16c80b6900303e481b47ff8096009202fc0b50152017c12241d783ae03cc09847f98a7a0bf6263843685ef0bf405382f68feb165404881b68fe7173c2f3448389f61534289412189061f1208dc1210026046a3f8c2d907911fbe2f285f70fbd1e4e2ec82230739107e3c98492882b105400b841e8fdb170418a47eb8d2a0b1a3f4c30720111f9e3d287c70bca1a0428847e584520cda3f1c50105490f7e349839d05de012c1ef84168fc3140419847db881a0b1a3c9c4850f251f662ec80248fab17642eb80248fa70bc48b647d187421b423e5c653016d1f2608983368f87041c0c847c18ee61cea3dfc4d70f751ece103828e831f07ac0c747ab8ba218da3d0c4fd0b1d1e5e03780d1016d1e56009822e8f231b3c250478f87b6115421847898fa617fa3c3c04501290eee1c083ba8f031a8434e82348eff00e404a477d85aa19bc25f865c8ef7075c094476984620e9c118823306120a02040c0c10066123c040475d88ca01923acc6030d311d5e2ef86988eab02c40fd47538b261b423a8c3e707ca1a623a5c1a103ed1d1e03582c520ed1d161d381fe8e8712ec2194741823a164c0d9473f8c2e1ee42c447398ca20ce239ac4c708711cce25785f28e630064094472f83ba02da392c1df02511c8e0ee872185a60f0238ec2d505e91c6e0e9911c8e3307841e0471785a607842ab47158232048407781fe8e1f15cc28087708e070f8420d4701891e01fa37fc4bb08611bf625d84f28df703540d5849d01291b961ed84168dc7400411946e18d361b422e1c5c308e51b7e1ed84388db314bc2fc84388daf164436845b5899216d236ac46b0ebd1af61e082e106711a3e27486788d0f1c2c239468587b6106a334c1a703521b421f0c3e107be1a6206fc0df09e5191e035913888df12bc2374645896e45f2321c6c520150f4603383d08103019c040416d80d205b20b8c06902e111e603684788483014c120412780a2049a03fc06700fd020e0338082850f01ac14340798d3601e230bc7f90fdd18563fc87b28bef1fe43e445f58fea1f622f9c7ff232117c63c487868b871e243bd45c18f121da22d5c7890ea1169e3c487408b4b1e24397452d8f861eaa295c7c30f2d14a63e1878e8a4f1f0c39f45258fd21f8227ac7e90fa9135e3f48794899f1fa43e5446b900a11aa242c8050fb5120e40287d089031e043f3447d8f021e8223dc7c10fc911de3f187be88eb1f8c3a244738fe61a12236c7f10d0911ae3f58684879f164c81643cd8d861b821e3c073202d0ed60238b74813701bc04d409780de025a1cec69d0be50cd63508334866f1a8419b439980ea120214ac07305290a36039828c851f01cc147429380e60a4a1cbc6c30dc90e56362839686731b0c36f43338d861b8a198c69f0a4d02560378094812701bc049409980de0262177c69d0be10b8e34e85f6858f1a742fa42ad8d3e14b2152c69f0a510a1634f852485071a7c29542818d420cca100c6a1067107fe350833083db1b141ce41e38d8a0e620e1c6c5072903ee03880fa82f701c40bd417980e205e20bfc07102fd06fe234800e8377000c86341af8d4240120d6c3e31ffd066e01e8fe2830300fc7f5417d800630a20b7c003184d05a60018c24817f000c61040a1800630c204fc2ad0da101f60d786cf035901e62bb86bc805700ac0c381851c3100ae72381891d15003e8258008801b13a4250400b8e1a1ffc3984009801600340048d0d1a3e09bc6a540098012058c433800f0056450c67b863103761fb2015c00f19ca00340078d1b00160954684400f80124154005800d0056073c83f9071032a058c4338bcb08e611c403e914302de003c03c86c500e20604009801f013e090c0e182df067a33d43188d28801f1b248a182b300da1b0c3628c7f18f6315c61c8c79079a00bc05f829b02fa251449283b5001d01f6004816320aa0034433800b005601e40e7907f0d8e05a40e184a52076129a015c00900160034015807c813f1b1c24284a480fb01c40018c211836307c04f911704aa305a006c00b001201c400186c5001a073c0c080131fda309c610807980da073c8388195030641fc82a80030d86306c60790cf1816) (ReplayFast.packedGroup 6 0x35561aa83149aa70c041a983149aa30c041a9821f0629353e31c86708a5714ac5934d4d86a21afa6a5c0430135352606c82f49a8f1be44824c0b86020d6418a43e987d2302a1f5c023002e0faa63ac0b5015231d26a2c5d30c8218ca6a1c0e105e934fe27c8512995732ac1474c7585ea12e21f5c3eb07ba31d269dc2ef046934e66958d358de21bcc4644d33941e0c6a698c6330c720ce2697c52d0a2d34b660a8cb58de232d2695c9030df2234a694c5c90921335655886f916d512e625c8cd49a3f08743f94d1787ea40425cfc4fd09f62e7a672cce505291f4636287d09a2b1b0c34c4d138b461622688ca7b097212a2687c1e91195343605983c89a1716845cf43898ef20e22684ccad19711bbe37786f70de61be45f746ef9a121bc43778aea9a132c2437a8aec9a033404682c6f10de6340e3738aee9a03340437686f917e5340658686eb15d933fe2a59020982b2c1437c8bea934b26943798c14934b2694376898699fb33f437886f312fd33f64d086f9130d33ee167829499f3036c0304cf7802e08d267ac4eb016d33ce283802499e30df46634cef87d629ea676c52d0f9933a653d8ce787d60f741774ce5842a081c1ce4cdf81c20bea66ec025061e336e284869899b313f43d090250a213356262867499570b3c6554cd199a21bb437c8bde99a32be43758ae4999b28dc3758a2a99931f4c15b4bf197e2331637686f917292fc655c86eb15892c2e58586f70df22fc2585cb0b0dd61ba45754b0b96161bd45774cc395aa1bac56449858dea2612660d10919822ba25f4ccc30df21bdc5f44cc395d21bd4581499f93061be44cf4cc18dd62c1a65fc41104560b1a65ec6170fbd32ee3768a2a99732e4c3798ab8996f2cd43798a92996b1bcc5744cb3972a1bb455c4bf197e21bb45754cb198e2145a656c6f90de22b0a655c2db0ce532a610682d70529158e2b085630a9a2c82619c69d0da1305637389888e8f07143a34a6581ae01924f0cc33182926fe4f089be8b53186c53243bb895e16a2162c2c50775308612d8c20981b071c606470181821c02433c2d310cd191e0ea85b88c8b0b14323446f819611ba0e6c1cd0c89083e107824698cf1654633460d8c1a1fca3bdc2df103d0f46079877a817702ec1e84c9d860e3272531c3a514c5329e0ed80fa8df7010437d43cb8d8a0f2a652c28f05b60b3c33b4ca3898e14f43c74ca1a042182c16e84c70a7a1e3c82282c6929704144a54c9f8ae60a1264ec39f038522ee30988ba99370b441244c998c26086c13b87f3192f1f1c3a64c95803e004c11a4c93840a091a648c307073e0e5236ec0d5013116de26581e10dba16da5e9c20317a5323e7d58faf0c623e2a646c3f51075322e0a88d729913036417d4c87a0120a8c3214c858c5618a459e477f819e1dfa641c2070465307e2ee80248dff0f6c37f465b874a307a32cc659016a196a640cd89028239ba63fc5530ab2157c5c94c7b80ca018c0548017086131e62c8828298ef13f42884c75845e0b1a01ac5930fc1002e01a800a8e0b1a4c14144dd8e0a1372639c27f1f8931c63d685c1063931be10f831d037f283c2f6416f94f606fc0b74c6d9bee12346b74c6b8baa0e72625cc4b1ba530ee3508c3a98d31d8418e4c67812212a2631cc611aee35740c38d7498c331846b081891b4931860c581851abd317e3b1831498b7173c2f24c59820a145a62bc6d5062931566c781451b5d314e09e8d7298a304cc6cb4c4f989e054c09d81471cd1313e6278e8702823992627c135029a3b02120c24120c6049a626cd9f0266361a625c24d1bbd1fd61d487f4988f1d8418b4c458276051c7364c4384b236f261ec39f0da130ee1d38fcc987336ac12c8dac9867097c1388f1c98633c8c6da825f1e7930b615182f49857041488087670a5a252a614cea11afa097c74b4c27923e4402612c05b1b5d308612b82511e95307e11487eb03fd23d636688f481cf0e841ca400b8182071c0c485850e02002c0734c1b823a045c2c98284979f00e45e7403f807e415a60cd0030865305e2648432982b3ca412b8f24982702cc8b0416d87ba0e62073c0e7031205b2608d0350485303e1d18fcc981b16140b84c0b87d61a625e9c2c30481151607b854502612f460e48126979f033c0304bcd8a261e163d38784979714943dd4ba58de21bbc3798aea96f70c140b3901e96ef192c19c4b758076018a5b0c3f30a2e1ea43d684cf0b8217ac3418318968b0fcc593c5d10bc92a1e1f886230bc92a162ea82ee8a5714ac3e647ef8ba21fbc3194a818616043419b4a798ba21f14242863288170fec205802494cf011404d4a6586c208fc7bb47ed8ba2179c3f687ce94c701bc03982290569293e09288849493040c4a54a4787561cb2522c0ff0a25222e2bb86c0910b221471684891c512216245848d1de90cfe7ce8eef067e3dea440c88b11021684442488b8b36168c4454a418036090a236c46d147b14b42884a1d8a5a11b250cce871cf6061c7094a158d3e1b42441c8b711060e044894a0f899e1d924ffc30102020c5a4fec301062d279673f81871c15244e03780711226220a4f0c29d0532394a4dfce4905363d324ddc21b137317442f348b780e622dc4dc818703123a0a4dcc8b700de01cc70781851c810f2e05680ab00ea1b0c1e580089363174413f8634905b))) (q (q (ReplayFast.packedGroup 6 0x42e63d090b5979618ca857c0230a1542b61de872d05b63272855c51519da2c9a854c30106ae24a2698cd3120fd32c6238849096272aa454a908715e51f9e5458937138615841f9878d820a0d5c65844519626159454c8aad2152134402d87e70f1a1142294c4d107e2426c2b685eb00b6189c3e6852908a142a63138a9887bf174418383a3214e164c08983cf066e413410b83df02c632744ee90470f8a17ac1f683f105061a4c28186131fa62a5a853c627151938ee2e883070746164c0898337209a085c0b185e713ba1f1266cc47107ea31dc66c87a902c6149471d9008a14b15847314cb1843e32c2850c3731115427e4e28ab51f5f13fc7d7509d95e62b3c1fa8d312269426e10d893aa12f1b147459009003e425a551c9c315463ebe2cd8faf226942663a88438a12f008c285887293bb1ed424289dca11b0fd463b8ced0bd941ce1fa8e6487bf0e44103872d05b60a3a1e2c3c50a9108be55386ed16d906761d183df045e0c1c3628c3320e60674844c37b0501421666a90838de62a9a1efc3df1f8941ee56486f7175941d65b486f7154d2f0e56b86f7178541a60828cb0a0bb270c1808928a05b27244be90750602249e08289269fbb25d484389769f8b0dcc35f43c78d8a0f1a1efcfdd1f8a0f7a80ac56d16310fae05984f287bf0e8c183907302ee415c36283eb07bd32862ea8ca09ff718e42cc83389ff303dc09643eb87460c1c82b8df7205a0fac177839d02ee44fa6fbc10f045a0cda1efc69d0dc206741ef83370d32175c7e84d619efe00fc6e94d318f721e9c63b4d298b320eac1994c5f89fe166c80a49dd88e23f242c686810d711fc680487f10729259e0828d60845f08bc67e46b98b3234c2117c22f06d33c1c37886f315ad08be7e2822f06d21ae437c8fdd074632b466a8d2d13aa21ac27e83eb08e20c040b18fc90f76135c4b383ed1a5233624b3ca8512ce1ac457f46b9940e0c044b088891fba0e8c7ff83eb02c6317c83d43eba0e637dc186830f08150da61b486b90d6e1bc46968fc50de61bbc55383eb08e20dd47d543699a5a3f144ee84fd0de61bc41d189cb06d22a9c18086a708e2259c1f6905c9a8b1944273867093bb1bcc3788fdd1571259e6fb82ef02c6173480e8fc88fb3081c7fd43598baa0b1a117ccfd1f8a422411786f11e0e1bc41ac87d920d613f437c86f112ce11c48418a9c92cf0c045a0896707de14443d685c1043235523ecc4fd142e2774834908486b31bc466a422fa1123f147ee8359140e2dac59a905b178a2fac18083ef045e1f648358c7698bf1ee410c8c5e8fb32dac23887a90f46135c3da84910b12134c2cc8bef16ee1f645f2422f96d611c45f986ad1a8a2a14635804b07be3f8c1174d4597ca3fe46a243598de62b5c3798aa713960c041ac856b0de634b4238905d21170fbc549505d874631dc66c87ad02c6170482e8315042e0e72844cfdd195a3f7465c508789fa11c42b0908387de1344841508587de134423890838a22420624884d70f5141fe27e858aa0f72dac82d8bc51f922faa83cccad172541de00a8023082d41d654883ef154941ce82e8643073941c61ff82c692d30d8c1b88968a0d715942b48b34a0d3281c2b089dca05b17642eb902ca0bb1a542ec8e8aa0b72f1427e8b92a0b314545c945678b522b9a2b1c3691ffd156e03890488aa3407c0e1454f8a9e158c2b78c7f1701153e2ad85510a9d156e5be8b930ab62c5a2a8c5510ace2c7282bc07100363a2a82ac36d200b0d9c802454f966a153c5d75053905e40b2722cba10987130c72250518a06413e2828fd0a09b0e8c1db83952097074c0d85049872a078c039901ea07301c403981e28e83028c05581fb0e8140b61d1901f004a05dc74550278abe15c458e5025815216ca80fc30d061e009280bc07100de06d2805c1fb036540161aa89d4876f06c41db81b49a233444253500385da27527ffca0706a62bb27fdc2cf051d3f2e0ed8fca8d830dcc3604ff98ba632f27f8c2db0e593fbe0ed8feb8b66132c3964fe7816a16ca1e3c1c3078e1a627f1c69d0d8a0c342ec86989fbb164c1d1869d0d8a1b427ecc1631f9137de1778df705c53f56280857505090da61ac836913953f4e3058fcd899210c27e5c0b103c2406a7e2c69d181d344e27f8d129f5f1ee430a90149e470f7423f4f0f8c2a1ee2673cce707311fce50787f29a17167c6854f0b85a219ca6c3cd8715d93c1e5e28ef58df22b82777c5a30b3e2eba75cc05b02c13a2e804839505b20a3a73ec5a3174d39ee7e586ba9cf31be44814d4597e635145f24e6f808e0a0a736c6f91725315e1808c569ccb28f45934e6387e62d1451eca3d0f99394e27d8ba29c932f7437c8af6811316540444d598de21bcc572449389ae14946468d59092531066208bc696270fd41f98b129c8f04142894c0f8d8a303a5a3cb470dd62cd263ac3f50fcd0fae1f58c7514f5391626283389c831bcc378893c9c7709f43d54927924e145a71bc4fb08d534be69787cc8fb3174c358846a88230b8c1ce84110fb138b618083149c53451c33c4e25a2aa19e26fbc6950c8536966808d478afa408211ccd47047223226a3c6ed1a8d362606e8fe705e9361e5038d5112c135be37589ca9ac3249c4a54d5f8f5a16940b04d5b824a1eb42d2815a8c47188c5a24d59853a1eaa6abc4e90ce1) (ReplayFast.packedGroup 6 0xa847834491854216fc150855509221bd437c8987160a2754584821f06021d6c4dc86150f9d1d6e43586d50c262bfa36ac64b16ee19cc38b867089231bc424845c98ba22b84607872d156218e485c45bf8df2250a248c3070d420a841d18d2d0df23c1c60784fd1562336423883f50b7e172424885888d5b281c36a8d868c2b170480283148aab0a8465645338f8e1e944dc90d90a250f7e35983de8a1b0dec0d744518d5a1acc5d843df824a1e321e7c4fb0ba211b21a9c47108a10d2e6768c8c854306741d186c521b60d2c15083cf1fa90a8615083df033a1b141d190db16c62f641a58bbd08e201e45968cd11c8a256c5c5841507de0d4c4ce823104323d6a1a9c2a107be0674572834b00f22cb436283a321b62d8c5c583ef082a2f645de847119a239144ad90ad05d2016c7ca8d491bdd0d2e15083df033a1b141d190db16c633445008887174e14342c98533133a2ef47e583ab09fe0c040ce8ae506a61acc4438bd9024a0d2c3b687610f6e0c5c8678fc88a670a841ef819d19a22b942869033165a2e9c36283a321b62d8c500895b17b242b486e812505d2016c5de8e4508e23b7c6a48d9c8a1b0a841ef819d174e2b945008b8b0a1a26741a9830112cd14360ce82a119a20e8c1ef88871f960ef41d586c515ca436c5b18bd9177a11c47228ba7171613ec34d8a0112b60c1c84b90dd19fe058c1ae812505d2277476f87830f460bd406c83d50a26051c6ce43df833a0a841d186c50df2436c1ef85331faa1432299c19d05421be44e683df13020c0436283a321b62aa45798acb0eb640cc54a855515b211c42cd8fc108a21ee430a85328eb7067437c82a107be26044e68abb21522b621efc6c507460a840ce86f921b60f7c1e7850d80f22b645898aba87bf0a840ce86f9139a2b2c2ac86b3024a0f7c8268ad902c642f21efc19d05421a6c37c89cd15960494359855907460c1c55d84fb15b2425c2cd81630f190e3e507883a85433f14876838f07460c1c1ef86ed05420f3c2868bed17e22f1c03c8569166d143615083cf07be43b41c7819d074614344ae8b8f16ce2f0403c821b166215a4313908c8a1b0c1c03c84150a1a255c4a6894f12762522286ce450eb614344fd475b8fce1d6a49dc56919b11f9e238821b05d21f9c58b83f5191a3d6c3e2864302c627723f3c3f100b63d6c7ca80271bdd1d6e5a48b0f09fa1f9a286c50d164a0d7410d82e91076189c02d8c9685430e8c15086c50d361d4a150c3df07460c1c82b90ed071e0a84884895d171e2d9c5d58cff07ea13ec501851106ba1acc092821b0f521e8c267876b1f9617ac1d5868306950a861ef86ed060e43b41c783a305422ec45f88553178d0a861d1838f060e43b44a9893b07be415c34d90ad1c8a3f2c84b90dd0756058c1508cff0eb613f466c8b4f13c61acc092878d0b322ddc1248b650c2608fc76e478d9e1e162a3adcb9d16b213ec1fa878c85432d245c28b7d13d611c44ee821b06b60ba409287c50eb61e0c77282a107aa3b2c76f883b091e0cb401382f501c231146cf493b87be1bdc18390ed071e0e8c5f4907520f62e448758bc287bf0c1c876838f07462ba455383df079e2b5c55c8cff19b10f7e1c790ed154e2ba4564893b209a058c4e58ad70d66049427f8fc907be1ee457786150b4633fc29a493b871e43b45748307074638ea3f3c3f30ad239923dfc7cf0b5609d23c6c21b0a2214a6676883a871f1a6c1d186c50ea60e3a248c7bf0921114635984ff20390e3e2288ab50df21bac1c78ae3131242a44eb438f88a22ad437c838f13a2260c8548adc871f114455a90ed0df20e3c85085650a523f743f3908721522702294c9c912fa0d5c816438f956a43b4228852907461d047e586f90d7e0d443c690d5071e439a3c6d05d12ed14a637c8aa513922b1c49d897d07ea15343c64451956a43b437c819d07460c1c51e852900f21142294c6f90ba201e42b2852909fa33646aa8627151514a62948aa4947b1a6c84b8163147a2ab45678add0a9a427251eccff147a13f466c8aa2947b2a94563909b07ea13ec51e8c8c9aab1be4852907315152ad687686f9157e2a8449c89c51f6e25e410f8301156e355423887650ebe133c3da883b1f820fc455a807915193ede34d8bf10df243b45508abf033a0e8c1838ab71c8a11c484f8079151a105485383f11f6d427e84f8163212d43b636283a321b53f2e7f58fcb066542e623890b89fab42847ea4bc7978e2db466c8b949a2711c4689495392ae25344a9894e9c7738ec55c50cf81fe058c867495392a643ae2a98cd89c772b242a990e88a1b2d641f88b2487bf143456b8aa71c7640cc1ef4feb9fd60cca36ac6b306021b52874cad719b22a9a826c593060e044c82650e78d360e8c84b83071f8943860828316a1bf0c0435986169fab164c28085751faa0cc402483db083143760eb812d003e0c3c745501da03a3f0286dc5950dc1436607f8217066d14a62948a90a1ab159466c50d187da17aa867c3a303620edc05881d3203543362e8863490db1b144368e8a9aa7354c50789b8a197087c3f64c97992e09ea864c1251dc1326611f8c989ccb189c73250c78c6a17442e98af0a13f427c55b50c38ec21caa2ffc23f0bfd43062658332a17b13fc2cd91351e1f3c3c29a4cf5898e16ca1f4c4c507d229ea271c4e319e9)) (q (ReplayFast.packedGroup 6 0x140c1414cb980e2009265bc07100e640224dfc9bf1f0e394414f8f48995b028c055900a992f07841ca4c8d8cc202c42dc491987620ebc48c4c81814602b417a4c5784fe0e121f5c0a507d5278e4f18aa29843278c38e470180661c0260fc20705252f2e1838280978f32040a681371b412f0e0ec90368f2b007c3ca4bc180960bba5d3c1b3036e01c45d380ed21c6012400483dd00492ede34a839c975708fc5c64417882e175c1ce4ba78046007c81b906701662a2653d8008948b0e9c52242e185c2198250fca89075a287a5d1c743182e19da1a9c3531ca62e2225cc4b9174129167e88ae3174525de4bb8a449747042414049a9875e26a24e2ca3704fe2c1a3dcc9c50f712e762b79026932f265c1b28ad286db0dc41b6897a96cf086487c4b6181ee1a625acc39d0d2a07fa5a7c39d0d2a175c2ec8337162704240124b0986f607fa571c30906160092543c3a708022a1a4f1c0a7015219824e2c9e313892b7625e84f295472a8c33c4acf9f2637b412b8f7c958f2b1c7b382711ba12b1e12c825f1bb92ad616f8244954b15ac2b78b16954713cc25f8672950f044c4a9495d92ba0eda522ca350766275251ec5a11745285e1bd8200940741ac80a8b9292a72a0419b83090049158e2b1895293f7144463b84fb1739278e131824d1b95277608982009393379c7c882571eed26be1d783b1135d27167b18c211bb1260e1b7835f13a9260651283b3138925de1d883af137909b6136827304de09746e4496981de03c434c493b92763d8c12f8dd892bb07540d8495b86060c044d9495783f601f24a9c9a106e225fa4a6c23f17c924ee12c82711b951e36383878c810f021c159470786da25a20dfc1bf06291ade35984ff08e2168c38386b691132a3c09289c0910f029c05283c8904b285c0928bb68fcf0f6c21a47e18ba218ca3dccdbf1e82095c7a546b78b461ada3d2c7f70d751e0e16983c88ecb0c0486546b789fe404a2c6c3f50b191ab60828b608a5314a463b43df89f61acc09283df0a6a058c3d881b10f4a291230ac3a3077e05d41ca458d87e62c52248c3bd0ca61cb21a9c4fd09fe2e02150c3bd1fe2070a0cec353033a12441508d5917b9124e5e58fc889231bc42498353854234b41a9858d061e0c3417f86970922164c35b86150a960cc414280ff02220fb43b286ad104a00942b883f912911d96248858d0d2e164c30a854b0662044414286b706a60c1c18690530ae20fe44c5438f871e0c5230ac6b70de6185424885d106a61634183868b05fe0a842b1893d15ae303c10f9085062a1e0c23887650c3e133c1bb8a871f5215cc65b46b786a60a845e2858d060e26844b0821f0922164c186868b0d2e06747ff8d870eca303c2678b6b0c3e0ddc41d84711eaa0fb4737823686a70d4c1508d2c8d5b087c699883a86a71bc424883530b1a1a2c17f86970542185482a88870b260c543b284cf10760fb414285730df22a7460783f119a90d4e2e8858d0d160bfc15086f915a627546078cd506a63c1a30ac58d060e1f822c6c2a11a5a124435b86150b261a7c15083a30ba21ab43798d01127a2b5c607821f210a11c43c1850110da158c2c647838de62b5c56484ff0f051ab62e884910d6e18542c9869f05420e8c4b0821f178a34046078b6b08e21ab4280886d1ffe16360b1858c8d5b2f142e88baf09fe1ab23b1c6990d73176c60f400d8806003235bc2a11a5a124435c82a10ec633f435b854b0ba2164c34f86f30c2a0e8c08983370662085c27c85e70f8a1ed41d1864302c60a8456b8c0f1f9242123b1c5d109221ae41508cfd0c2a0e8c0898337042e0a041a886f313961a9c3128e7b0bcd0ff61fe82828d73185415089a105420e8c24881132111185637884910fce140430a85930d3e0a8435c83a319fa41546968d010df21744607894310da335410f816308e216363b187b90fbe16323b1c5f70ec60c7418a80ff0d06434414147e785421ae430a87e71a59221e10f85be8fcf1f84248869f0542174437c8c0f15a6275466a830106a51f861508cfc8f6f0494760478da0aa0dbc4c346b989221bc435c475b8ae61f8235cc2a11a5a0a841d18113066e190c0ba8163042e1a842e88d010dde1be47838c0f156211c43ad85e70f8a1ed4242858d8d7216323adc6130c4e2bfc54e8b77084e33d22e4ce370f89124615084911a0115561fa8d2f19191246248819d1ab21244249c19d05423922248c49309221d6c24885c90aaa124c1508d2d0de633f42e88ad7043e13f43c1c9cb0ac61a9c62b475b8de624f22e4c555092612442e44637a24613622e4c3070d420a841d18d2d0de617446078ad7210a43a427e83f50d6e42ac2f280ff0f8a0cdc3da8fd90c85155624882a11971124e24882a117262f1482d849305422fac2e88889074615544d086ef0e5a0ccc32985992036058c2c587b90ec6361a2aac6a11922058c3968c0f0c7242e4842449389220a845f585d120b6222450384931342361c180875f08d61ac437786d517c9124e24882a117d617445c98bc512c20e8c3508c0f210a11c41fa855502c61e843dc87bb0bee124a2aac30720b62fac804864304fa0cdc31b80ff0fbe1e9c82c44918de212442aa86f90c2a13f4150819d074621ac58286ef0e5a0ccc1e686530c72166480d81630b1617243dd868b0a4a070c13e90c68c2b) (q (ReplayFast.packedGroup 6 0x20144138298805702b405583c10032028c0fd801102320f2c01588370df220f2015c07500de128c05580190256244c441802b109a293c42543cb815a02ac1e080190256028c0fd880d1026202c40b880903de0eb40928ec28707109c14e8317204202bc3c7845d0d7e201c056801b0486408400880ab014607ec037801d1972006409585790a9602bc1e585b907062b1a1e5c0110156028c0fd806f0036007465c80ad0782006408c83cd0795204612f88288797201c056801b048602ac1e083cb0d361b4454283291032209c4214807879602b405182f5074a1b821c1c88110f62134409887d118a1ef443b4317a0660a742138d4d10be02ac05181fb0022006408e806f00e201f44088317112a0c0c417880703d622dc1c18e7290bf20ac430885f1856212218bc0ab014607ec03780710022006408e807d10223a4c74d83170ece1be42968879129621f274dc6f9105d3a4e415886112ce217a14ec7e91f890a6e14e829b1d2539fe22c86709ceb090c3054e3f9e5604ec7714e3d80de01cc15949e593ca39d26ebce3d1e06062473f4dbd8156028c0f94059815a028c037807300b2209a414c0190022046441448f9815e02ac2ba85b2905302ac05181f300de01c447c80ad01560f04398880d101620241d68ed3026a3a6a413c25f04e209ac79f46e9904e1ba441448f991f22fec0c28d67831238fa6b1c06f00e6214a621c0ab07910a6603780731ace310c6b182991ad1310e14d829d1b79214e1d082b2907f02b405583c0903301bc038807d107e2064441885290ff382c2f18e1690e337341298dc090d3310c6dc4857815e02ac2dc48438156006409486210c4e21a4421885710e20eb403c8d99024a21fa3f4c07300e20e7c3f44d679ace36ec14f8dd6a13f13a4367840509520b8c859868ea13b17542eb909b80f210e23edc02300420c42319c4ff08e2437c3ef86328e0b164420687050fb5425e15a80d30129088e2ec82230fb5423637889caa10f08143bd4683a1ea182a18ac68306291f5e38587d682a3053c0a5813902a21a6c350837d18fa32bc8028c1ca10b0df4693505fa0be179283dcb17020e237283ac08b056d126e24d8786a0d716b439c4b939206041c5c946858d3a1a7c342489f91da041444f50678df22f9282eca0720b71be44ea4ce789de19e22ffc6b10bfd329e33880970ce5130e7e58c9b0ce50f1e2618ce687270e4c65383c6a0b307842d950578d3e0ea43a95055843a0d5418087eca0a70b746084a478c72291a826c0410135412618481fea06b08a46354ca18e5a328419c486589962192816c5af0665325e0ed8c96a04f08fc1828348945f24fc57d827f145d312e7a78c4b1b893d3e813825704a23d3a813cf4504c63da20f8c5c503e13d561d1900906460c3c08e47178046006c00a83a30aa1025e19c87170e5900e601c809687bb2a241ee80089d030ecc182838497eb3a045fa81891e113d2e2c98282993f140464f4e8183162fd271ac18b030a38d273bcbb50aa62e624e7cb01145e0ecc4e746598cb2430432e42db85b60a52721c6b1047e3d52130c4bb086d09561308e4304aa3e441268f769c87390c13282531ec5390e7a582591e810986130826f04d2097479f426184aa093c1308f688f7309b43dc42559e9e3d1412a8f56855b16441564bfb97f6383271cc01700c12fee73b81871d012fd672181851c7118a63148bfa9347086410d89a28c53186c312862917e92fee8138bfb0c322fda813c6130c42300280ec62717f5290652080b69c9f095c7274da1a03a368409f813d1bc9368680e8d9702ae368280ec15502a604ec7735019a06a091280ac8730519404e09d8e7088a7114c37f441980261062733c305070d38de0ef812e98a705246294d7d9cce38dc6be4c5383ca313c6298c50a0172d5409289e68833008420c475d81b61d7269dc03d1a7523f647e81ef1199401606b8290841b083416b82429fff03ac88681289fe3411401e80a700b90ede06c82d105f506c61db81d103613f7601d811c9fb313041f18438918b07bc0f488c49fab3f5457781e911a93f560f781e712093f46075812c9f970b7c1244fc983ba04ba623c105188d3ede25684da9f2b0e7c19b4d5f9abe145a39dc5910951063e182818f075a1cec3b983868ef31de42c54f87a06a091a76dc46501b62b72733c1470276399a0c6d01903190cf620382ee86770cf419d8eda9ecf04d40998db69eb7079c75e4f55860a0eb41a44f49824a3b72787c69f0d32147419b4eef880e2a12162c1c5058900362c8800c9bef0e9c6fb4ee58d8630ca5e5c39f17953b7e01d80609d971f1c2f64e7b8cae1cb236ac6d5079939be08391009ccb0e9436847cb8ca21f2a3dec4fd0206144c3de903090cb0b544324e259c4a19c2729cbc71d4a379409a8ee6995b01c40378cac9ca301bc03a84a692af01c403780a30156255a2adc3a3015602b41e4855a812f033c04b4e3b8bae10041774417882e0b8a71bc147026636526eec1db016d2a1e2098a869bb3141481b4755814e1d526e8c1cf206d367e024811c947b3bbc51e8bc4943f287c5864d9d83a601f26c3c5d90739355601281772091352615a82b705e20a52522c22d148934ce64881d30fe132e61d381b70366042465c4c51989e36bc6288d7e99eb11c47d547fd8b821ff435d4cd98802) (ReplayFast.packedGroup 6 0x10e6264843893530774098466b88ba382409f8e1c8b77090c00f812c84830b5c71080d7212a3fb40328e0b002a116c132877b048238421dbc45b1c723f5a16bce0d1c4226dc4d48e10848319c41db40cd8ea210ca003c2d71c1e01ac1688e1105be388c02882b9016a02c406684b10cd61c7c24086490da61b6c2dd8e1e800b00140038240954b388c53fc4b50c3e386252fc0f516c1295e2578fde949f386c06d8d5d147309c47104a2d8c0e1a6250fc0d91c22388412c82651c1a411c7054a1981b202da4e4c4ad095e12c470c8e1f1c4601d47ec8865139238423ffc3e10ffd284e2588e22941b09947084a0381b238441328e2093e31a5c61b8c350bf242624f0c4572079273e0158e209393182470689b784b238824dace211353094c0138e0a931f02dc3e58739097a19d24bbca030ae22a9249dcd591c9116fe2df896092672fd450c491b939e29fc1d68a129233283457c83ad14ed244e48989cd076628b2489c3b1075e26d2472c9cf07620ebc4db48cd8a761a62462c8c5123624941d98944918b246449183ad126522de45b8db31e62050476248b798aa050c0ac8ec0914f25dc50f489593960ecc515487d999e332c2478c3e90f7029402e4837874220da425c02d22a51a1627f805889431654250418190663aca05dc0bb1d6a123470d40bb891e122470c402d805a213c34d86a106fa1a1442586cb0d3a1a7c350811f195e31940138cc710f6348c0c0875d006e21f405d8d271a4212a42f1848f169604144c7487b8d0a047c0a88c648d0b1a1443d488189921dec30480230871212e016884f10961a14179909311021a6c350837d0f1a20f40a88d229103079436586cd0d361a848a882730f1a1d7401b803f107a02ec6928c491a4206dc254818b091e1714472487b8d3e1a847ee484b8d361a841be884a90bf005c219484b805a1a1434d869f0d421e344278c7d02663f7463242738d421a6c1be411f8d361a843c6402d909609cc08f802d10f92136025841c805b220408f814d0546213434e86a1017a217c34282f305e20a5c3318895005a123c05dc69b0d4221ea016c0c70d361a7c35080bb0e260df43c6882100592256063869d0d361a7c350804b083a121c05d871306fa1e346cf802d907a11f409a84db18fa12ac0164881829a217c342869b0d3e1a841be878d104220f46908135108631f243ec69b0d420df43c68c4890f70df43c68d1c829b1a6c350837d0f1a331a08fc2ab10be047c0d0814c823f0aac342869f0d42047c0a6cc5d029a335a08fc041023d21a624488770c6211e63cd8a3908f1217e434885e90ef12247db48698d0a1a6c350886902a633c2434c69f0d42051c410883c90bf1a6c350837d0f1a32ba42ac06f017a0ad2425c6a10d361e341be826b1a4d210e0e890be907b1a6c350837d0f1a3192342c6850d421a7464a869b06fa1e34693826b198d1a1600982f300ba213a0a6c69b0d4205341358cf084e7212c21d86890d361a8417882730cde0dd43c68d1d0d0a3f6c00a8e7484e7212c139843b0d961a7434f8d3d082a210c41e484b8d361a841be884b088e1a6c350878d1a4d212e425884f8d361a841be878d18392136011801711e9212e21d82f300c909ce21d8273087e11041e58c2e84e710ec1398bcf108635042268c22908701143424273899a10ec365869d0d3e0bcc1398415107b187c2524273887635042268065184509a61348f571eee09446f3426984d2097c1298dbe84d33d041358dca84cf099c7a282731b71099e13382691ba50cee1a8833b067d20de1cd81d9038520be41788371ad209646b2483784be09c4725482f9caa393c6b8426d84da24ec4e4482983b641ba40ec9e1187236da40cc75d1011127606a849d15b9205e129825f1b8d205640a8f1304be36a240ac26b04a636aa409c3af076226ca18bcc29062e363412b8e9c862f0c5c12c8d7a9013312c404882710d1204606d8ede901f0ec44d4480d93e2295c1d68ac49017297c4fc83ad15a92026625826504d6094c6e44805955601ec46646e9989e31446298d77026e363a2dcc5b9153e1be459b45b98dda1bac54943cb81b201921c1c113074e164c80b402b80560a7637988a6853316442068e5083f3101c64f411d909e212c2388854817b004400d8234805700ac450405988e242d42c4402b815e007400c8011003600ac84d8c1880571afc01580a3017a004405580af003a10c40fd806f003601c403e8019204215d408e8cb90b2a1bf41d3853d00c202b40398f55065a0f0412182b506660bd433c86e900b20a6205ec0af003a00ac218882d0022006408c802b0146018405581f9015a01bc00d80711f8a1fa405e812904860f0414e82f514c62064408862718c2203a14ed021015a3f143f480ab0782006c12180bd002200ac051806103f202bc00e843100de01c429e833310222b1c6308817102a167c40e40bd9f8a1fa40088019023200ac0518061015607e4057801d08620a7405680ab0782006c12180190252004408c90210a7a204405e40e98a76408205ec07500de01c46c28d751aee35746b98d8b1b0212cc05e818700a203a43a3431784be09c474b429d8156028c0fc8073116e3a0c40681ef102d00ae21380af015a028c037807300360a7418b902108b215e422e878f07061b3c35f82430056255c19682b505ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x386c06384b10cca0324705803d040a410401280a707ae0f6c1f1805f1c2e386421d88688193280c71080690bf201b470d85fb1c1a3f0c707802b0482382402b805f0876115c22e8e171c3a172c1ec84c121ea283202fc06100be217a036c0db076d01a6710806d015212ec2608e1b1c3201a470880c9084a066c81e8e17094620cc1ac887f087e2c42064c06d1c4212ec70d8665048238242638e1f0b8a2f8c03684bb1a9d01a603682e5015202d4710825904ca38347058069084a0322036ce210056001461b8c3500da384412c826504de38347058e13007a081401283db07ca0f9c69d83210d3101b6710802b00ae036487a89b51c1901ae01e806280d338441228205000f09947054005800e38340028122800f00146ae801f222a080a002c0690bf2001407b8e05003e090470481bd00da38541a18e0d00d6090c213845b000e386a036c06b00d2006402b8425143e388405b82d305ba16ec708406b8026018a034c06900d63572034c02100d210cc07b81271c0901ae7108211003e091a034c00501ee3814009801f016a02a41258e0d068638540348061217605c2034ce05024e048a002c0f71c0a014416180e50042001425584c7098212ec2648e1f1c32386c71181cb00da031c38f908f08fa14bc2988e1d00d210d421d84551c2e3884332887680d300142638e1f01ee381425581cb0976386c06380e50586130470c806d211e014438f847d220a11ec2648e230152004c2fc842500c23574710844d0cca137c2d08648800b004c0b280051c3601a467c8d5c80d3080c0028e1b0032015c03580e1059a2a92002c02102ca10c407b8e05000a387c29e8e1d00d2071c6ae4069848204fc7044005818e00840b284330bf210c4284852f01ee381416180e5186e30d40e584af211e01a40028e071c1a03e45164165832635740e68e0d02ca080e51c8e1082cb007c02b806b05a205920e6c1230327064c393847d0876090422d845708ba382470d8e171c3a172c24084e11c2201ac16b8a12838f03dc29e867e8327064c70a80f71c0a00640938d5d02763824710886715a9064e07b8e0501ca2f4429781271aba19fc09d84591c12386c71089c900d62b52093c2410cd501ae07b8e0500a20b0c072802103260b4416982cf1c1a385470781c900d6049c85180c71c36071c22c845b0cfe35720e3c431086614bc2fc8bd120c62f4a0c9c0f71c0a006402b80b7143203740b8cd5d027638220b2c667103e388a093d09121a6049c36c8bd281ef059407b8e1105a238344da812281ef03dc07a801f186e30d44db8e0d145a091a0b2c01902ca0b2c70681931c4105960b88e150596383407980f50152071c0b289b71c221c8c1cd82f4838f031c101416581e6381c0b281c70399059626080f31c0e01a416184ab059638340298165092e039400f8e19052a0dfc60681cd898e387a0b8c1cd0992073407b80f5186e30d43ac81708327015c12c825f1c2228646ae4171804211dc0b88ffd1c3105c601081cd050e03cc70382c3038a0b2c706805301ea03dc1dd839122d6125c1d580e5003e30dc61a838b0cc2383c36983810e8e0b1434c817107720d141a085cd0b0e185c39e83d3032511de0798e07004203d41c884970756039400f8e1f14f6386460683810716383a1ddc3bb1c3e12cc23c8e188777151c21c4391839a0a1c0798e07038a0b2c706805300d203dc07a82c30032015c61b8c3502ca12ac05b83bb1c3e0e442568e190a8e1d647ec4391839a03cc70381c500d20b0c1658e0d00a60a1c0b2801900ae12ac05b83bb1c3e386c2ab8390877712bc70d80e10723293c70842878032015c05c80c7016e12fc70d41cd8032015c0e680b9018e02dc101c4bb1c35073671180f31c0e07141658e0d00a601a41618203050e059423b83910a5e03cc70381c50042006402b85470a82387c70e86db039a0eec2c28e1b1c321d0c2718b708723015c097428781ea03cc25b84b51c3e38642a18fd88407388c0798e07038a0eac1658e0d00a603dc07a82c30042004c00f8c37186a1a642ea838b1c1e07b410183810722191414382970c6238641198e0b1ffa086c70f83970db629da1c8c069058642c453f914887170a54073828e859703d407b8c37186a1a6400f860704890b0e16182b9003e090a164c6050d310b0e15c80210026006402b8e0d05920af41618e151c22383c1658a191aba131480f83910716321c1288e0a898b383415c82c31c1e007c14a42cb9c1a0b2c2648e2288f3131453d43d98962133470c80bb090218c41ec847890b7070452b4667896212d470d885b1c31138621d85cb018e388433684e1090e2dc22ddc2591c19120606384cd1c3202ec25684d885af132402b82d5139e2862166c2d521dd015e02b8e0d05ae048e1668d5c818f031c0658122859b097c710421184be3832107c8730529048e70482411ab9015e05280b100ae357402e80150485015e02b8e23210e048a0dcc1db0665048e705826b1c41015e71081231c12074402b867e8247055470e80578162097c70680571c0a15042dd405782763824091867f00a2015c0e98e15059a075470f84b7039e381c03481b90e3e120471081d31c2a0b340ea8e1f0db612dc05280b1041e1924331866705f63842107c0b3016230dc61a85f9048a083c80c8211119a27c256ac2711c21) (ReplayFast.packedGroup 6 0x20b435f881f157121fe6a691010ece149c0f490309057138413787ed065e20ac424c84906ca4402424c7670a4e079c818482b84de040419747ed87421fb437c87fd90a21bdc53786d50eed1fb651588490dea28cc36a86eb146d1d4e37b8a6e865f0e941d0832f12e21be44b7432f80f20e94197870993161be44ba432f84de0e94197897f105a40842a581e9104d0cbe1d283a904de138438480790df22674635882d05520cbc03581f710fe079c3a9470999fe059c384897f105620b44bc83f31a62167c4c486d513091c2641686270df2264c27e8e63133d19f637c8b2489c309bc1d283a109c228a44be8ad70c1f0dac03c8a9103d2162e0809101218614c2270c07904de0e941d08d4d09c204040f386f914c22c94880805b0ece1c2467f81608a6315b475c44e18df22662137c3a904de231c37c88f284df06441d483a5074214c42c588b9113a240c03c88dd06ce183c47d8c6b150a20b4810821707da23ac2a5826f09c1183e181821d0c4e1fb447f458b87420e941d481910df214c6459889b11a62324181889b06d624a41c3c82d118506461d48d350de21bcc0c8890d116e14c41d28ad702ce18b456b8d030ae21ad42b183032202183c3af867d0f6a1dcc2c58d29070d183e3fe910083231bc430786f315262b5c36781f9157213f448683a91192059c45b85310d6a1bbc84f8aa7129244043af87670f6a149c29687a1115a06424a4c6b5074a158a307cd590c1e1ad468086ef053a1b52307c531116e243430786f315ce173c48cc21d0b75183e30789190de62b9a48cc6b50056244e68086d50ddd24361d086f111cf1bcc51548cf901e28fa45bc6b5113f0e9467e487f84de264a298c3a9074a1ad467e81011a69126e24d853090ef074c1eb486790ce0bba434c0171a21219e3ea822b05c51de60b384fd0ef2399a419c90d0faf1f5c46a83b31145209e4be87bd12f1207e1a88817984e40a20c6d10103ce0632408c89f020604044ca47eb81fa1ae23f2c3ad1ccd1f5e1d783ad11611f263758ab28f83422c5534777999a1bb437c8a728ea73a3c6bb82711d091d267478f671d8d0ab618182ac8e8f07bc0f388b8822f023c08b473d9d463cac0998ee28cff19fc57481e711fd145e46081ef11b9138628b891f09c10c6e48f831a8b5b244c48c420f8d161a4434b820e869f16b41a747338d2a1a4434b887319520b6c30540f981f205fa393ca3d17a91c8e81c901a877703ac1dd471f86b6390a385c8271e9d1b6e36286da8dff116406f43418d120d0207bc3a501ed0ff62c883fc8ab700742ad41cf88ca20420cac195039d126e06a849a87bf154c1ef46df874e2d3a1d1c3a31aa91b6e3648ba68ab700442ad40df8976037a2d0cb1b1656168459244a5835a1bfc25246d9808e40ba1a0c6950d1a0d0235ec2dd049119fe0f481ef119d19ae1ae83ad0c2d199e0818e8c8ccb0eac4d346498d62409a322c593193d09e630d823f04f118f636f84668c6b0ea43704617860a269a2f4c5cf0bfd172e1fa8d1711ce1ea2197c32f023516ee2f38a0f09c1161e2c38c010c8230122c3c63d0c7e2ffa2c2cc03181218ec60345439c7e378a29fc0f5062114c615b82b107420b6a295c3a50452285a271c40505dd056e092815a89c30c0c18d44df9e3e3b4409d8dca898b0b7412544738e1611ca260c16703ce0eb481887c11ccd12de49a86f912910c5610f87c70ec20c542f344b58a9a345a259c593036e01f41d18dd884b709441358f7e849f096c12744ad8a7e38da255c101020a230a239c5cf0d5e11ca0dfc303037d125e20282e2892b37c42458dee8903221477944318ea210c223dc015003e046223cc2dd0e3111de00f802320ee104420d440f821e042435c43e780921c0a1f1c32d10410f6653d84a287af1af419943bb9fa244ec816812887730eb41d98a9e81e303c467943b7a04e1f5c2ff43858c6a1ddc1c242e182d60b840e1439b87e21844295849487231f5411482c687030e94114895286ff03b40bd41cf81da073c0bd4345808202520adc10106ae056c86189fc86831d4421a41cb84521b3c0e587eb066d09a63508ae315121a62133c9af138d097651e8bf284b709a412e8266849f09a4133825b049e3712162c21d058a0c7217ac01f002608ca16bc2d71f0a3d7c1288e0285af205c6ea826b1e8d0a1e087828685a30e945718336859b103c63c42cb821e0cda162ca0f0bd10b0e7cf8f8b07023c42156c21d0fd90a9e1d287e4850f089c003426f8206041444e424198fe09042b5856f16f9090663f8baf18fe15945c04211839e1d22101c1db206d032672980c9040639a40a78d968407050c09c8d7e839b368445b41cb8802104c2918952838f1a8473241bd88060ab20c9c3a70f9105c61d4817720120a9c03e416584fe3a02093c5810661048e10b883a81ef089c08a833681cb0e8c362869f0ea503265e3814502b2322a063c1d91b3901b6065873280d3187c2514007860e3e52002c0051aba38841388e11000e388202fc2cf1859015e106902b0569001e0028d5d04be09ac706902b1c15001671080051c460b5c708800700be38840028e2305ae384402b80a7208216ea02fce21000a388c16b8e110c1216ea02bc0051c460b5c70884c91c4200ac02b80b705be16ea002ce210056001403485f90bf638347e18e0f00da)) (q (ReplayFast.packedGroup 6 0x243427f8a8e8cfb19f446048d78b3613fc5bd48a591ae238445288e311b211c4092823f1da9124e0b384ff0925163e30d8b38871311c427f81670712163a32cd0570339124e249892e82b707a42ac815a890b196439643658f8a1214866435d86ca0d744b547b7963a27640f387b6918709fc3d547ff83c23f9c1e0441988321ffa246c1d1025d122624688c30916122472c48c39f46123c72d4495892a31b4244848f1ad9123672e8fa7091a3e920dac8c3036923765e1902d206d21be17d82b0902f0ccc40b83d6818f0f5c063833290bb034c17d4703874e044c381481783b2412a381c697211112de23d833687d305ec1bf82f5000d022e045891286071f4c33c408b911e022c54a8a93118e0c0c248885d07d2230436a8a970c26270412481f7047e07a479243e98d36303c5458a910b122a62045c8c719fe022a13ac21b11760ba43e785ab102d022e463869b111e0c0c04588dd181e1be4596886f0daa2cbc4c582750f52133c598821d0c2626e213ac98b164a41ec814408b8606223c46384910d361b0c3f4892911ba1b54479906b016e022c25b86f9165a2cbc10d82e90c2622ec3e785ab04ea2762045c4ed0fd20c1c1cf87d3011619d415b83e9044e1c0c25148f3911e0c0c1cf87e90daa24a41838feb075623cc37c8b2f164a2c744ec84fd16620d6c309823f0a661db4092834691bb231c37c88dd165924d62cb86e091bb23745874929860e0e7c1df8c970665247e4a5836718e12376598858916491e963099072870b09fc1c245c398ea1e92181c9130606223c2e1891c8cfb1be446e45c38fca19f427e88ff0b862a5c4e088c1121b173c18286b1047e184c5bd8ffb0f11170e2e187088fcb1b5441f83cc8e131be459745c389fa173c3848167123e0c1435885c30fc91c2645283050d621a1c38f453182ce1fb2181c8c70d36243444786c318763f3c48e88ff0cfa1c2425b821f06060c6e36a864b190219ca181c3030a62159418d4531965e173c0828530923f1be44ec491d94421be451d431b89fa041418d8e469233174c50e4915852a0b6c16c872c911f223c54d86f91665223e37a888e921b243454586f9161d24364868913951a1be458b490d918e23fc486867d8cfa2a42486c58915321be459848ff952a23ce37c8b2c8fdf11c43f748c7918e2a743788a92918f1be43798b348b1311c41fa84fd2042152c63b87a90f4614943da87e11ff61622447c6f71525163600f90ae8a5f2c642c68b3c8a4f24d429781e7111d0cbe293832e918737440db48bf821e2c4a095c0eb025522de52f812a892b12546b54319923e0c62459c22916b122b611482b686330c0418c48a38226064c34b8f4a913f044c0c986970661227612b8edc91373b4c09d8dcc910b184c62d487f902a3c6c6db82511e4921d608983a71e961a5c140486784fe21d43e2484990922fdc3138b3e909318743098b3c90670b64107482b895a3f241994827847e18746e948178c2609d23f9c69d0d8a3f8c66e42058bb208141ce455789221cb4338867306720efc2ab418593ca375c0c581851c651fae05180608faf1f5c3128c850c5a2cea3ebc7d7203a2d0a3ebc62119091f0e56f8aeb0b362b423e0c3a103851ef65bc862116e51e867e386988f0f3f1c141437186e20d6c1b08ad286e327dc1b889c68ebf1d7c451836111a51d7e1ad8371115d1b5e77b8efd1c5e3aec7388f0100163bea307c6930fd5120644284811c56123c77c45bb81d64434095449f893e1e1a2d2c8330fae22fa2c5ce7d17bd161e2cf859b1645161634f86d68a5f251c48e891502b6223a14dc29b0009149e2978b9d0ab22cd21c3c5870b090dae433879308150cbe5ce8b210ada2eba137c6950c15064630987f2831b0ea40c8836b031a39e40c8818d06d60cbc1d283a104de29c42b18101178a059c880875f0ece1dcc29390fb07a640c2137c6f906d506361b586f907520e841d2826f105a0dac197818d177e23cc5c2810703ee046c0f387bd00f22c920c6c82d031a29ac45c8a51020e07dc08d81e700f21ef451d418d831a23ac0828367102e15a403c88dc831b059c080836703190dae197819107520e84367838714562b5c4648aed02ce20b455c80790b160dac737458b820e13f43af87670f6a149c29687a10f861454234807707da129c3e045318c2616ea1c3c38707420ea40c88ae11452231c307832e870f06442d2853115861b3c41381f9153a0a5c7f483a90b160e1a413c5a503222bdc2d281910a622b0c367826f15fe209c54e875b01fe184c137819115fe173c14b8fe912320cba413c1910b4a0ea42988387052e3fa42c5c58b065d169629883a1075220b41978a2503220e1c03c8a8d0b1707a41b5858a870f0e1c4694531865e06441d483a1052e159429888b306d6041440b4531820e40a43d187ad0f6a169c2e38fe9020e40a43d685a500f228840f4836b0a61171e0b390310b8e41fa3dec61d1d1d0cbe1d483a5065e1ef44bf81e711391fb63f288a90e3d1ef60f481ef11350cbe44f83a507520e84810882d0a961ef437c8971113a0cbc4cc47bd9136209c4b7432f8f7a264a137c3a5065e33f40c8832f04de21ac489426f83220cbc1d0881f04de064419787ed0df221245e2481f8df229c23f6c10104dd138637b8b90865f33fc3f6832f04de1384415810110fe) (ReplayFast.packedGroup 6 0x7a44318ab902063aa4680847b0daa091c2b345a98de2232204dc9c11dde26641168c93013616a472f8805127d14ae1d28a63045214ac32d81af03fe24bc2e1471588fe186c35a836119fa1a9c35d87f70ec227c469a447f82ca0d8435a837b0c3611fc1d38715128e164c3ba471586c21ad41bd816508fe2634459819d0e2a307c30d8fad1f1615fc2138c931eee1bcc11f8a2e8e2b1ad41d3837b16b111fe379847e8217044408587d488ff11fc0ce861b0d4e1c1c35d87f70ec21ad43788cfd127a2d9c515447f8de61ad40b283a90e821c5430d870706f61da42ca847f0eeb160c7d6447f8c361a9c38386bb0fee1d840b286b506f60dac010847f1f561f844b747698752251a38ac3a90b26251a311c23f1edd170e1d28a17096e205c38a4527847e3c7a250c9c9022621d4025876882cb356437981650d4e186c1b086bb0fee1f1c4dc86f1043624f20b2c975074a059435386b506f6186c1b086bb0fee1f1c4dc8217142e07fc0d78691061235240208715041e273c04a420f814e0bcc10782ae82cb1bcc4ba86a70d6a0dec30d83610d7626143fb87c70eea1f744dc82171392059410d89390b8624da0b2c61b1372085c4e48b2707da067435a84870b2a283c72881650e8a188c29384230941261630d86b50d4e0e9c35d87f70f8e26e410b8b09142e14341848d490356280c68049758c361a9c38386bb0fee1d8435a8cfd1ab20874605496f954211c455b47e193ea33f23d5c30512dd12864ba84e9094211a43f087ab130a1904517497592ea2aca507c6c318752836003820f066d280e36181c693ff108457149fd94c61b7e1ce838b8d2a1b7a0ebc12d025e075c7e480f5003e02c41c549f58602438236fcdf70dbd26d62c08fac91a323440f7890087230e945408391058e1a5407b438194c638ec3c982e308260e02465c8cb03ce343c5724823869e208a424c3a51369163e2c788488e671a2c3994477803611da0f8c0cb03e11046467841093b32764281c3830a0526361c1898c913f0e0c44f49f186ae27fa36dc6c70db5233e2eb88ce90670e3441943b78d620eda4f2c6c519b9277e84e84e282e30c3c0b84477802a11da036c1c100d907c60e081f08397298c0e5439194c60e422a8d0390aa1277652287449197232c0f788fa93b7012438a4035822600d24ecc383150d023e00b808f0092344220ec04908391e8636187a0939f16440e3497592ea24da3d0c6b90f4127261d389dc87fb1a5c1fe83090cfa0b345714393873e1a8464e8c9106660e4c396487790ee0cca3b8cd3f0d31140e08988a320a23d2a0dec6570c1505960b28ac4822f100c2c88771037a140c28281171a21271636190568fc715cc3f149c1880e0b8a4dbc307123509be34b8c1104dd162e685858a936b089c04282b691670e941bd88b292371f4c151883691cb239448d4549816e1cbc2d78548934f1a940bd499f88aa15224cecbfb1c6a359c782440589d2125c20284e30d1e42cc2eb83d88d4b0efc81646a38d461a924ccc70f132b3f64006498d82260e9c43a898b850210241fc8ae293132acc1d68a4c930b27144a24745874e1d14100810f15c522fe45f833692fb0e9c45f8ae3050125e61bd8bca82cb24e45128165157d25d65118165155925ae169867692bb192c30544b7861212da4a5c6f32119252621285b28dbb0fd455940398dba00e2352c6a50d4e27d24a3cee51a01227e2c9811319b2227c8278330925f1004184867c91bf114c338449b893619e22f7c69d0bde237a48ec4390e6a0ce2489c0d3068924364b4811891ff17541ed8fd28c37186c5d248f98ca219c230dc02b1a0a1b5437986f10c362b9a1c0c67d0701126e3c9849b05c5102e20587d505dd09161228ab51e15238e0f388fc91bf146c34c48db88261f5246cc06b22320b8a467c3ff05dd13b633c84e589da139405b48c195e22aec5658af315522b6427d80598ba6016201cca670072119a444c4bd0ce118b601583028c4b008c00b82328b17162c5de458f8c4a18b42c7482b89ce13bc05b481780823522407c18d05691ffe5bb8d008f6f075c648467d822a19f2384c4bb08611b9e076817e8cfb043401245078a0e1d8a32cc0ed0231190e1288da28a4f0ee40458b468a2f16842cf85a316390ee6373808b226d0e261c489c107120ee45104389919e0eb440789de86bb0c1413f8388852721cc149408b918e022c41687ff0cfa231c04586c30c8608c4360854b1056196440b85270e1207dc1b9835d04363c5c28b81eb0f6d190e3ff867d118e022c34f86c3073e0c1c494865907d2190c43680070a3a408240bc9db11be2cb44c6815b163d1ffe463808b105a231c33e808b0d3e1f44361905703ee1ffc05283bf1252019419986c106e638dc28f86e88fff231c447867d0922022c47982490d3e1f442c88e450d86415c09787ff102e2a4454b89c115322224545823f114b11c476a481783ee1be45978b1d13b208fc0928f5a8fff229446d47099382238c460467d918e3f1404588ff111e247446c88f90ffe205c33e8a910e12270246cc8c7105a022a40bc91d11f21ffc33e86f9165e2c9446c89d88fff164c1d38113102e1ffc7f7895c870b0eb41c248f996ee1ffc1e648f3a0422ddc47c86d48e13236438448e3951e25d40ad8a9291c316cc1eb47098e122a5a46cc1670fda))) (q (q (ReplayFast.packedGroup 6 0x189666c862487fb281c5d78a7115da1acc1fe43cf8d660f3a3fbc6b91e1d1f8637b847e87fb19ac27d83050d0d092e18483fd04961f823a0c7f715ed199e120857f1cda1d043338e788ff7234c0818ac28a5f208c46644d589aa14ba3adc5730a021d6c15286cf13151fde53a83ad1415063e0c786f70df22f6a260d0070ef1063e57286f515e901ee5b98a751212282c5ee8bc912ca01ec0c7415386ba054c2604223874a088a3f8caf713aa2bfc5588ac3146a2b8457683f50b9e1ac418284fd0aca11b23f0c731107e206c42c888310891f7625683d68fb327f40ce44c599aa0fd468442df988a3132125c24b098a0b7a0a9c15303ee39e43a0807b1c623c1c37c816714e10d764a188d313aa2ac45698a3515c20d7458247b78dee2bfa3d5d06715fd1dc650181ab056d1c963928770890b0f0424247799fe621da3bacbdd17922ecc7d78a0a8983250c4988921112e13044ac4771a0860cca3b4d06f0ecb07640dc47619afa3a146d681351d7d1d3e0998d9a8e93100433e41fd85363a420a2cfad03fa07dc0a24745a0b20ce23a0c1ef03ce240a383c70710262252353c6a70e7607bc481473d9d160a3c1bf4715a0121c541bf473b8d4e234a201c4e908061cea147c0b1051e1c52393cb41162a11c4594449587a21fc40ee839489031ecc1e4c1c30e2a0f2205dc0bb092a04d4240471583860764804465b9d5e3bc40998f38887b10f432d8d8c8a57211c13086708a2f145c29541498b420d0a09ec6ed15cd04de39e8137029204f473541379d1204dc761452b9d5a3cdc0a38dea875f16b41f9870282af055c1d983b11445055e4d583af13850516295814502ae3b1a2fec0b51a19179e2e785fd0242179a383ca7315de0eb45044705856a06ac0e342679016099c1d989af144d063e0b3818e8d77425c15744d589aa1aec5cb4703901a26041d783b113591aee1f783f316e513561f883f31699134e26984d48d4f07a40f38aec8a573bfc2958fac8a87286c0928bb882a723a452589e716be130455841418a8605040a9813d1b31050676181411b611a061e8913b0729170e50389030ef22f1212eca3d04ba1c9c2cd8bba8a5704f479d45078b362d5a227c7450442089c4be444b8d8e00241ee85c2888f08a44fe4443900201f2153c2a704522eda0c2c18518c510f63a481472025106e21e841b089e110c2248df0888b14ac6d1400b9bfa37d47008da7001637e20c0ccdb0a0e009205dc0bb03023ac221ec41b088e111421e8dfc888f37d42258fba873701ec1cd441b8836111c21f84411bfd111e6fd84471f7d13565a18b1509aa2cd232ec5930b2a105232dcf671b4506160c282511339096e12d8f5c8a573bf42208ef6865f14ac197428195c60a02295cb9d0a5505662c884a6828705647b981431da105660ac81411db119667e487b68c6308fc4ce441b9f7a3ee42268df28687012420d433f8932105219dc33b067e3ba41a18f748bff03ec64345c389522e822d0c021002e04622c3c0490cb115c635080ff06461dc22b7c2a30fb115ae6e18dc70c6236ea28bc5170b42161c59b455f94f226e2295c56d0aba2eba28ecb7500d608021b1cbcb06c61a542ed85dd050319f414042fd85fa211c19c44f7970204944f744839f9238dc199440d88e242021f4c3f31a5e2d121dcc4d116f10e4624184fb0d660c1448c41fd83fe0a0402381fc86ef0b5432e43638a3a1a6214cc74d04f5088e32d822913b60802049c705053210342c88cd91a22010c3c38223012602a406a8a7b09ed025610780951a910b7e16f872c86630ea4295430d8d021452168cc7312bd0a4e039806f056909fe114833704fe1a54838427f8452298c19b82d10d2a32fa0fcc07310a9072e16d88330e59045e11082d08137072c531822907220a9c66c841315c500e6186828b201220dc1bf4035813615bc3798ae9013600d42b786f3139500d637980350d4e026a01ac6f3006a026c2b785710abe045c2a5861b0d6a24f45498ac903f21c3c2c98aa711922b5c03d8471174a340419e906b007233bc73040358de6026c2b883b90abe2e942b783630d3e045c2a5861b0d6a24f46808d5915921b0c83585010e1e2a9c56b8ba108e200d43b2897f04fe0e7c198427f927a28ac149827f06f63e22198c5010d3e0c1c35283e910d900d649e819d006a17fc865897e822f026c2b586b51a121bcc04d856f0ae2157c1b181170d421ad44318ac9152614043878aa71a021bbc36186d520d62b5c5738ba108e20dec7c38622822f026c2b586b51a12026c2b785710abe1ad41bb87070662152c379861b0d6a2b245498117154e3404377906b15ae2e8467a43318de61ad404d854b0b860cc4353c56b0ade2ae2198c59302261c0c19845c38de6026c2b5856f1572026c2b785710abe164c0fc85c28bff0c043d545c3813615bc2e141f9959207e454945c38c3625fc82a8ae48b53011c64143838706196a04dc09b196912861b084a08acf0874716452b8b2a251a04dc09b129511fe0f388d0870724bc0ff436190ea0e0c20089dc8137026c5d24165856a33ec15b409b8de6026c30d816484f30c141a6416586c21a9c35d87fb09ea1d3c35a86f110c62a4c02d8d010daa2b9c2e985ff04f218e4172867281371bcc0b286b506f611fc38a852b06c2186c04d85a906c21ad41bd81f71e66) (ReplayFast.packedGroup 6 0x10760bb9008811313ac044440b81da367a201c6d907fb008c67b4295852a05921e7c3f50a290e56082891e8707184c2f44213874e32b20e5c21303950e061aa856686e30e9445640cb8196216a14ac04105290d963789082836b190433f410b8d26042c7a541118b26004c08881b482d712fc0b5436181b20ada19ac6cf056d0b267a98f6b049a3e3214ec2e10fa619da14ac6bb068a029c14a428b85a60bea13fc0391a01089601c884083af01ec17d82ae835f1d4401241458d861cb419985390591049e14e88a0821b0f8412540f180e601bc05180ad10dd02de01b8027056501ee0529024807301ec01c83070fd21b0c350837b016e1d4422740b780f6067401cc07b060e0e7c086822500f609fc144828b00720c1c3f486c30d421bbc352906b0fa602dc424837b01e206bc11486d50ea2092a086c71512f103ee361876281ef1b0c368403980f60c1c1cf86a100722c2410b80f701f600d43778c0f138a043415184b906f6075c2bf824113063ea45e58ee7024e03fc80588250aaa13da086c03901f61bbc4e28a030d4201ec607839f060e2c2407b8221050e1fa48048177033e009415989b7085600d46a2810c824f2dcc5e4847117f104362c7865d0a9e15ec26a8fbc81f701ec0ce803881ef01ec1cf830700722c24114819c8073089403d80390d860e7c2c283070e2a03ec286832d054600d4183839f0e2a08342bf824113063e3c7b98259028900e603d839f024e03ec112803901ee165c50140f7860e1fa435080f7021a1e82147c365137103ee093807b060e0e7c112871501f616a4286807a81f701ec07d850c844b25e403d40fb80f60c1c1cf86c30d42175411286991d160a3c07d432f89de1f2a192cab1160a11c4570412780f60c1c1cf87e906f606bc5e5846d0e2a0c9413f822905120a8c01a89830cf20cbc1ca83bf1056163c093432f80f60dec5e5837f221a09b2192c07b06f62f2c7e88307073e1c5423681af04fe08a41518629006a260c7c88eeb1eee150c1c1900284ff01ec1bd81af17960c1c1cf8715040e1cf2125d0010ead07ae18283f5079d045e08b802483c30ce4213872d03c225220a0c9d906c2227c28183210bdd01ee01a86ef11421b5403d80350dde283c0f5837b0282260c1d3846d0fe2092c8358ba11a5a335478386f908e2281c3118be484971fc483c8c151c92174437c83fc83d701ec1bd86ef028200d41d388a10daa277423680230042005c20589770b0614744c1837b1bca3dcc12f8fac82832714250407b8dde050403d83cd16ee00d41d58599049634240f585c2828301ec01a840303ee0c940a081eb806a260c1bd876904fd05064c1837b146a22f419781eb0206091c23d8e8680f701ec00880a3015602b43988dbd00ba00d41bd83c110d6216442283ad028101ee37786d500f5048609088ba80f71b0c350807b0a023e1c3b4837b03ee00d44c1832504fe0cbe51a8a7d137a22f40f58526864f1b0c439891484ff34ac0fb832f1e12059c77a4223883a213419b415384520e0204dc6950c1d01ee03d87e50ddd01ee03d803520b901ee01a832500f61dd41258305064d01ee03d809b006a088c19283a504fe03fc37c8152844700d4111847306e20eb43a08ac315622bb457f8ad3066a2c12249c4fb0a9a41ca239ca7d14ba2a0c53a8a7114aa292c19ac4fb0a9a1e92111c37b0445026e03d803501360cd2236c247192641221c1c23f0f6d026e1d28a63013608a41bd838286e3024c182893b20f211b423983f51cee173c44287c50ed61924309837120bd11ce2988b6a88db11b430987aa88db024c83c8cd5098a31d43b687ab060a173c324846d06e313ec1b8440388062b0a202ca6b14b60d7611f8f48864f3c1c1ae8093064d0c961928a70872303dc1d281ff04420a0219ac77504960c9482d83051e0e0cd41aec8d311e2242c27f84730e3d0cd604983251e0e0c9e37c8aff064e2b4a197c1eb0e750c9e2e788d6864b2bb45e2890302ce1892125c81f1469049e1bd832f1369024e04989f70d5e2842049c6b10d662ed203dc1270d86024c03d80350b9213042c28325049501ee03d8093824e0c2c19a8bb706420c9c04986ef02fe124a19ac035066a0d720a9c03515da275457f8ad3146a2b0c1c88b04824f1b9c2e486e70dde049c07f8153006a10142a78f071a1240a43d187ad0f6a169c19a8aed11a6171c51a415382a6049a373c6ef024e054c4ca852a82a71b9c07f904d006a054a201c40311d91dd63ba8bc914ea059c484475f9e363b3409d8dc48b9300d4684893b066a17244a14493880a153c2bd8c1f1926124c3af803506de2b844a18a35160a059c45a4493806a124c7b989d5047e2bfa2e4c9d515fe2b4c51a83050d62173c2e488ba8ccf03842794625940e2f943f68a708a6315345aa4335806a124a03dc03506ba01ec37c83348927124c73c44059a8a1012249c81f0df22f14503853117c9100e5c489ef173214c452a4127824e004405180ab0e6207cc02e837b0dd1049e0939088866b25845d78a71178a2fac481849316d5049e1bd833503ee049c2bf8241006a260c75286670ff5049e1bd86cf0c4a1bbc01a8983024e0bd40bf878708061604197858f1f59100e00684030ca229ea3c3c03503ee352c1ae89331cf1049e112822d0f0e3f1c20381268807100c27490b30ce9)) (q (ReplayFast.packedGroup 6 0x3dcc09f8ed08383372c29e8547028501462c08f7100a23dcc2248f7680a310ec2c08f71015233846718f77089a10fc6e58f6d01b2033c06b83db0f1e328c7b18e4d1e3e10cc2a0853b1eea19b42e281c11da2014426e82bf05820aec7b58f791ec21d641c6857a89bb16047b884af00ce02e426e848709162dc47b7457b85761ccc7b0437f8af63d8a0c3c183030e0dfc786458181c23d8c06d857b9b9609c47bb456b9e3e372c26f814720ca3a622b3c2050ef5157e19c87190e59150e0a081fa8663075488e42bd85ae0af440440918d3a002604880091f9e1a3436d82ee801302442ca83a906621b8483e88cf0012304c53d453f89fa429229cc03710110c36296830c8a630c1c1e4451b860e157a20dc5b50835145e457810713dd13de196850289e71a4c34a80fc888b14846cf4261824a10ec27b87e7086a0984010812d088907f636188cd0225001600281fc897708c466b844b8896268c10e891688ff160419e857e8897268c4b241bb802e1b1436181bb0d861b145e780610152036c81f844a818717547e980c320890af6234837684131afc01c41b7812a1afa0d6c0110fd504de104853e82672b3c099827104be3d92099cddb04b23732065c3a7074a3622029c05301960dea029c4d303ca014c862813708ba019403180a500262962029c0371f36052c09f8ea31dc62dd42dd9093014e02a406c80db1f3210ec68c8d1b084e151c2de8f9f2032014a065c0cb0d7d014e7c68e571ed63e74336806700a5032e099902108ba01aa029c053057a032a099d021035a145c25d847f007e04cc2f181b706b2232c279837282673bb40998eaa8a2f4314810447f83ca11fc22e8c7b16ea150432d44f388ba110e0358442836f06dc03280630152217a0dbc45d204106ce0db81b301da3f7225dce9502663b22256c8fd11c607a457341ad835a15dc0328063014a004c094447f9f6605540a5813f1bda3abc7ff8ef0886323440f4847f15d5088e79382591e4108062a0812c83e71a443648336809b001c01c86bf204201341d2831b0a0a01341d282f700720e9c003902103ee06f421e876104e209946d48d91026635e20dec4ad04460cca026c039000e080419b869506160c24392843103e6408425d860b037a192c28284f31946013442e880889e7001c100803920420cdc2828695061212ec305864b09e5141622e809500ca14f411e833289e70ccc088880889771dec08c41f395c6028c055802b12ae07cc02e843c8863108c2168094839f073c7f286788833305c3a1867088272b9c3758b008517140420084130fe50a0e1e1800883bf077c45b409f8086027c119423d814e02941e0422383ba1f720ebc58d200106b6096812f002621ea0c9c6a107c2088a0a0c1d303aa0cca04cc0b10131044e3a8891c82231c841698099814a0bea04ac0950d8a1b0c1e181ad001102561bd8543012a04440a085d501320a2c8104111822602544ab85430a62064c00381108327255c190819300961064119823d041615ea0c9cf4b0d260262088c3a70326228c540830907b60094022811082ff0fcc6fa40f981f23d647c982631bd903e62c18ddb04d63d3204ac1130a86025404c85db064201ac35084310e123f3430380b5015202cc33882fb025e034e0fb850281330c84350857b208a02d421840958a8631ec635853106f6149c08985430d42026434b8695063e02541ed878f1fa602d46084095861604b418480070a2e025407c80d305ee2024304811881a7075c41980d281f307dc2d8843d0c4e18ac4658bfd0b1614e204ac0f90d2e31e4479809502fe12ec27980a701c20616121880882ff07dc7148679048645040c24095812a083c00b86fd0acd02663508337074a026428d8431145a33ac4044099866e0e9436781f7000e1a8414185170d260f947fc85050af605fc10681ad08621c247e680a919d61e4404c843d0ec2016c313826518c615ac483428b85c623fc23b8243016a1e3a0ebce7b0e5a0ccc16d81d681a7059415780d30515046639684790671044e08c81130a61160e13282711b8115ee350869907ca3f4a16ec20d07920b7464e411996ea0cb41bd857b0036004400c80ad0232090c810851f100e20222bdc32b065a0c8c2a185270afa2a0408a87f68acf3f343384469816a24420ddc3c3001211a40dd451781160e241e18516812f19bc04b45438a56150a28bc1f70b62145a2afc3c905a6327220cc3210d4208847e784188aab44740588fe088870e9c5ba803700ca001c19b80a501ae110a2a7c08b0b7115367bd8deb04be3ed22a1c2fd16150d8601b836100c914e678c8db504d63cf20c2c3c3030a169402d8871087914c62be8527a0420dea28ac0a7014a1212286c6bd1f961cb2281c761087a0c5c40e827104b204cc6c944f7886e10d40548e3889df11a42af410b880e042c177436d86da265a208c793004a08ac208444f8d36113a275c40b18cd0d061a087e705dd135646d810a896712cc7a544d39a9a09fc262cd4d0f190d9e1b38aee89831bdc55c429f8dda2ec214dcced14910016002829b053e3a7a0b3c1671335129e10f84a6879f0d2c1e744a78c22179a252c1ad094a129a25cc6f915a10ee62698bef07722d0a250c8730d7511ce06d84a888db1394181444f8d863f3a215c0b101661982205c091075216543fa840b0365) (ReplayFast.packedGroup 6 0xf0c7d8803f1bd906a651d8a6900fe0fcc269821700d61ab44b8832100b6189c05088351be906868108c6b150a085c22a83db034e20b40d041a7818631aa0d1c0791476016c0358217136606845358c93104d06864d984d32042152c03f88510baa1b5454280b9030e10bc1f683ff0a7606844b88105063231620d0c3c304d1066e2c286c302b71bb4539410b936629ac30e810b0f8e26e4536410b86b6187411f874d00b609da006c5791e0e15e4377810b0c3e0032085c5791a5a15cc2bc854b02162dac5d7819b140e1adc5f9803902b626820cdc5790b9a174419e8bdc82b70c041ab86b309fe11c4319873f0b3a18e42cc876d0cca0e5a085c5730af21be456986eb0df215e4085898700722c32085c6eb0df2056c2bc8325161a234c4358fc1138a042c07287bb12862bdc51a85251185056e37c857902b627520cbc91b0ce5062e12f826b048a3d0a0c4c90f11ee11c4474418797820e720c1c7431fb6060a0a7c6c5029d060e2eb82c682db1f2c653415588963d5a0a7c6a11879052e5e781b2828718e4147413f898609b2060c5d50f1e0bba014c141223a42fc33c4023a07600a200bc023002e08da02fc39f00be146a05ec06b06c102e65428c6b00961b9203fc87909822e4409f8b8d01722e2c55c89eb017a253c0a189930182085c03f4143971a184c10e8d53171d02e60a1821700fe130405c8b90828713045c889eb15720d6c6358bab098600041b98d09017a253c81082e31572111c01f88eb03ee079c40a8f2481732ae443c86d50dda2e5203fcab913d60d6c6498bab00022e3405e894f06e608a41138b8b0c26050c03f8b9105da1efc306407f9a1202e403c807f1729050e5c68b8b0c262c5c031805b1ba504fe36a8bf0817b2ae466284e113d602f4528830510f21b546538b8f171a18e42e98384817b342437b8b9113d60a5c43c82e9027e331424886d5049206745d58f6911d6408c05e413f8dee2e44662887901721b5458b861d171902e643c80b90daa2e32067c66b115231ca05cc0cf171635144ef83c7169217e45c7807916fa02e44a78793048a27ac2418b851756049445240d790560c0a067c5f900f22df44f584830a1a184c5d58f488183173c30980c114a20e9455c8bf10dee2e444f5835b075a0edc31c872d0abe0bc416c82ae8183184c1d285f9060e03045c78bf100720a842278249169227ac5d58b851c8a11c47c040c18c2617e45f888eb060e0e9455c82a1049227ac0fb8bab017b079c79240b980f22df4243829710f202e465983c7194e194c4f584c3090604945d58ed515720ba4767877d22823b5c2458e268173408422a8a8481071b54286407f96fa27ac09283b11dba3f247be4067874e0b2a024c04900f23402024c07f073a1764635804900f200e41228066810300e41b9407f80f21bba036c06d00fe380c1318f5e80ff09c41328dc680db3e5c6f0826b1ea1019e1be824e8093012422b82e28093012401e805d01461f5422b82ee8093115c024405583b63fda028c8a71e5501267f880490042109c01e8079006e017405480db07b20e64027c037006a134c3d58001091208fc4f3404988b601e401383790cf20892018c2231e7100be05382d50d0500a633c819b073900060188dcb000200a478f8049028500060148f1f03ee013c0148f1f005e3dc400080311b96338467186ff0b2a12942a08ed1026a3a640d186d0809f00bc22c8f70806300bc7b8875d00523c7c01891251d3100c67b980291e3e04e48028ed0800300a478f800103423a640188dcb026a3b44024c02f10863dc2018c0291e3e00040cb81a11d32069c0d4802f1ee22f3c2328f73027206c4768400180523c7c00081f5006e372c0148f1f03a23b4409a874b1d3100be0148f1f03ee00bc0148f1f0002068474c80311b9604d41488ed0806300dc017c0291e3e3384671802f1eda013c7688031015602cc0e980511b96050c09a8e99009214841ed84550f1e0d0c219853b0baa09a44b4844480a300bc7b6800113c100c60188029223a3c7a027c0291e3e12340148f1f03a200bc7b68001025241940098e990a823dcc0a788391b9500ce05e8402806300040178f6d13c209b2017c001005e10ec22080651b9500be72680291e3e00bc018803301564472019c0291e3e014424780c100660a5c040871308fa136c3318554806700a478f871b1ed601446e5804f091e030403380010066060c380870d0e2611f426d866305f20ae42f981c9038a3b441e88f0c806700a46c48f1e80630dfc017ce4d005e00f401d8f411d323ddc2f18031091e00cc02a878b08ba0fdc2878f7280ab00a478f87110e02060c0c482111e19014625884af1ef221947ba402f80020172014c0291b9600bc74c814b1ee61174018c00100c900be0148dcb0002424a014c05503ca05547b981471d32137c07582008003000472680cf01ae02942b54001827e3dd406b8f1f0b023dc42e284af00a202e4033816d09b21e6c3cc879f216e11d401781f100fe0004018802900da3d046e580271ec60b9c041402f805e3a6406b8f1f014a061a0b6c5811ee2123c0b68f6c805f16047b8813f1eea035c78f85c5095e014405c802f031607047b6816d0c6e01fa0b6c5811ee202a4243848b02da3dba06bc0d701ba09b20e0c48f0c6e1c0209fc07b0382035c78f853d0a8e)))) (q (q (q (ReplayFast.packedGroup 6 0x3c4c12c8f1a80b3016401c8209204202bc05180e300f205942cb868f22a61c847f54165807201e435086c3060e044a071c0e3060e086a071c0392042038c3fc83d681c7143405180e3014a454c0328808815f40cc2ba8094814700e4810805901c61a8436183a5038e0a4c65386510ca602bc3e9892901460ad40b283270a3212da051c039074a038c14986d50d86071c81080a300b21a840c5851f008212dc2d085df1219062e02c80390d86071c07183a50526028c36a8ca70ca602bc01b90210ca21f4c49481bd0282020c43f843d1196184c25640af874a19e415b82af0df62832051c05901c6028c1d28293194e126c05183a501c60a4c65386510d86071c1ce85d905c6016417987d3093e24a40b240a38072408407182e3073a176434a80591956028c6409153015e328c1eb40af873e001c80487490b0d028e07182e30cf231ac7ed405980b2038c0c58011014602ac05680af1902017452088088317062c01c808301c640840d388190cf1069e1d380e3066e001c02c809722a638a4400911d228201f20c5c039010601640719021039e067440491530e420f5c29e8fea80b30e9c07186c3038e0a4c02c81ab0392071404b82f304120c8c071829300721b5435090210ce21f2c4948d49042a07f202cc03901c60e9c14986df0d86020c36a8a0f0432415c00383370abe0c2418581cb041e18e40b28725055e150c01b8097034e10ec03c843d1c8a198c35a887f05be01642e2846f00fe088c112879d0bea09842388589031618bc500823f1b9d016610081ef00fe088c112805904c32f643098be0844b2d943098b6284472ef43098bbe80b313f402c858917ad0806460861315562bec56d85891579069e2a180e30116105421e887f05be113421f874f1b05038e10483210436082419680e312ae069a071c1f701c601bc10040e381c601c4100c223034f00e403c820906421a8436186d50225038e11280e3125200e424887e909ca082419483212012403410086c3034e3a2c127c597038d038e10483290642324449484910fd240248068201012a41ac401806b190e038a100c82b04023292112c209064200e435086c30446408403c811308b2192c1e6896b0abd088e1048321043700e4104809520d61a8436187510866408429e8b7684330bc432986728423233c1fe4201905635141814107820e07d610e831d058a0c343b341f1843a3b2a061ca8508aa030a0edc36519a9024e351809283930e9c38241c587521dc20d8c5d50d3a1e4c0c3842d13c9069e41680948187030c54281a7080202e20d4c9e30ce505ae151867302d619e20cbc3c30bfa0e841708cb7032d068e4a68a06818731ac46780c283433f1467e419b91f218b20adc9b1148e315a085cee11bbe04d47504091919e1042022cbcf00ca4464239402994561d4c0e28091005225c40228079034240cc52d8a6d14d201fc085821d020a13ec1e78a428123011453581c500f200a44b8819b038900a6515804509a626cc0148a690de629c40e080790216296c52186b3012229ac81090330a9629b403f8d1703b6174409283f509f61ea43d184cf0ed61ebc2f5853504a616641a38b770e0d02460e0810b1486011403c8a5b0bf2173c309815b00fe154c2e54029838a068c048892d05d226cc0228851039201e45358a5b0c3208fc53784c3024a01e43bb8483194e00a46a28ecf0ca63af48a9872114320f4c44d41a39366011442886f30dee1ddc5388a6f0daa01e42868483080902460228229074a111c3c982a7092e0a52022c4d3038a06c40d481c1008a29ac63581a31a8d011651d861d0bf2070402281a9036228ec02d852b11b2068c6e240458382085c100897103ea07c40d481b101220ea46c382e3082e01146a4420183ea085c0d488510dbd07d610b88b9040228ac0d8807f147607d41f6810300b61d1c6af4201836201fc2b48a3a83eb0b8c0d441f1843224b20d8c1c5035220b471d81a702b506a60e28a2b0ffa28ec53481a912e206c42698a2b14d6173c308821d197629cc02d81b7125a113c45c874702020b141f98c6900fe1cac41681610aba296a0dbc21d05d20c5414c41b18eee239c5388a3b14d2290c1f881a912e21b0c0db8a2b09a6189c10e85ed0f9e16ac2e0831d00b6041413d807f05d2164c0d841b7835222e451d8a6914860fc44b884d30c4e08742f687cf0b82040418e41a994d2071410081c10216290c0f88a6c833726cc1aa823f0d6217e44ad8a5b024a0d343b68c4700fe056e535815b14d220b4309903314b626cc1308a3a82b740cc4168340821728ac428810b0daa056a085c9b3006a29c40858a3b00f2296c819807f0aa604946ab8a6b098608fc3098edd1f0604bc0de842a821707d44b8803514e210ec515819b125a086c08581b7105a06a20cdc62714da07d44b88a61033601fc27e85691cc5066e1d2819b1455080641681b683eb26cc01a8a7112b60d541008a3b0c4e07d2100c0792066296c4b3807e83eb26cc82a8a6c83e301fc515803514e21bb4539858914c1076e01a8a710ba201fc810854b0352172c51d807914b5072651581a10ea5071651586f314e107063a98a2a836318d449641a98d7e178421d869b00fe15a40d4902100fe0fcc2a584d3036225c44ad8926836301fc1f9854b00b6189c0d8804d01fe0fa453641b18e0e) (ReplayFast.packedGroup 6 0x2e1048321065a00e4101809f00f2120c02182210d421b0c0898423044e255c012844f16e211642128145007601640a0855503f62dbc47080d102ee0c5c41780bb00162b1c0718b5d0b362d4a005c00b026a1b5a071c621158e2d6c2cd8b50808700e41048321013e01e435086c30226109402180d3033a1de406340d38072082404f807900b20bdc0a2832d0906034a021c20300720824190809f00f21a84361811305ea108c057806f0086142c07d40a38dea00ea04fc209012a080c0518307013d028e0518209012a080c02c86a10d8614f429d85050666044482988088147082404a82030642027e35086c30a5d022e051881c807700e4071850d013e00ec101805915d62b944e58ae7041e0d7c11f8001015e01fc0ae808b00f22b242418f4882bb016c1f98d6081c7027c01d82030a96016401c86a10d862bac572862101c60824057807f15d217440ae8217064226e43e287cd0a5a06145648577011620d4035805b02fd061602c8aeb0c42272c01c86b309f6172c524846b154e232418290ed0381057601c8ae913960d7c02c8aeb15ca188402680ff06560c8c1dd83e9011601e4564812509f63b74766853304a21cac0ae40e380721afc01c89cb00b22bac57286210a9602bc0a2807f009a03fc195832315d20fa404580791592049435984fb0a661ec429b409f8076080c2a580390d86272c1af80e30d7e175465080af0cae01fc04f823b208a090c1ac804d08ee11ec2b880790fb21e8c56480290ed604ce09286b304f1027e07185d500721afc04f82030d421b0c099809511b223341908808826700e40718ca10caa080c03c80c081c7027c01d80590a1a2bac4e58ae70c3208fc0718f6905d624f204fc059013e046681a82f6813f00ec10180590a1a0bdc1148ae715d60b8c01f8ae90c760af201dc0590076027c08c82f708d208a40888c6b0315046604f803b0406016401c81bd0232143409986bf01c6061402e8809065a1d8202ec059007e0b8c116851500b904ce08c803b00b205040fd80a70909046601c8203007606f404f80290a961afc057807f026604640a081fb07ae14f403d41338072328432b8059206a175435f86c3208a01342b887a30dee2fa43b982d11409046601c86bf0a0a13dc404409f8076080c10481bd023204cc04f8505028a0cb402c843d0056140c17b8469013242cc1eb8829033e083c0d3861317c5067e113822106420cb435086c3013606044704145a08e143473d90448267016401d80290406082408c832d037a05042aa80c503f6029c11e904502660eb45028a0105da1884085409f8072082408c832d12ae00ec10180af0642031c04f86a10d8605140eb820b1199051602186a10d8606ba04fc03b04120464063803706420cb401c8203037a02bc35086c3003e0bd404f82ab033e13cc07e850903fa15f40f088810a05031e1968203018e071403e81730a7a131c4704119807604640a28215006e072411183a7038a0c2c19b42238232143410a81c90076086c0b280590fc1086e02c8c8902220b5439642158a1a00ec02c880908d204440c5c3770e59051610481190a1a080c01d8145012a2dd410a8808828b0824191803902321a84361818a8233080c104803b0a0a082401c804d040602bc03f803b0052152c02c86c3028a022c03c821b023218142b887a30ed61bdc502866b1759086e01c820900760514045807900b22024212809911c1051601c804d0646080c05786a10d8610ec04a8215101205141119052842b016404c853d07ad00ee01c803b0d7d083e30c862117ad038e1b882290a7100ee01c86a1060e00ec361818b060e038c04a418585da0ba44af403b8d8600e41018215215a24a4183839f00b2083c10d803b018a07dc6098797217e43b40c98e45030a151405d86f716d100ee10d803b033a08940c2c6c30072080c10a83070d261a840c24225850e1fa4026817104420f9401242238d261a84361818587ca23347fa403b84361a4c10786c30072080c10a90ad060e0e7c02c86a1007632240c28681121a11ec02382430a7608920c2c929060e0e7c2ff804c80771a4c3618039042a42b449486a10076013482283e50c1614ec7e6854508ba140a01dc90d08f6011c01d81848437083c36180390fd242b418380590d421a646088209043601e42418223065a103c0fb82251fca059421881e711960bb445588ef0c424322112c1f710fe10c40f388cb115623bc31081251d9a190c76e42238072080c1b786c3042a01fc35083070d32082410d8079215a10942ed87e9073e152c02c804d04460b942aa82f719be21741518227193a1b4407d83ab02e229ec2cb84a307da1f844fd878507a9088e01c82030d861a841838209043601e424190ad1822109422e87590a063fcc19c421b84061b0c35083070d32208c04a42158fd20c1c1cf86a10aea15e404a8362841f0c1c101854b00b200e435086c30d7e175481a8699033a13e41c983ab041e02bc03f420f86de1bdc4af890108620ba40818bcd07a9080e810803884031bdc5f141cf8df22b020e4c1410189071603e8203018d069e5eb88fb0c622802071c6a10d8603361a780cc81471bd4218405981460c6c1048059063e1a84361803901c6062e03c811280b31a8436180590da105960b2818b1e3a0994792418b84a6093479441659e2a)) (q (ReplayFast.packedGroup 6 0xac32585b72072035c3e98023027d00ae35f8557005604220b0c3730d7e41ac35282190f26090c0c382ef07421b1434e833316ee1eac063816d0fa6279433c83e101aa0e341594055810a01520aec2ef02ba192c46f415d84321e4c12180d3006a1e341ba87ab0002068c0ae804320b504763d5878d19260dd408e415d847e25b20adc2f320e904060808160828b2b3437c8ba8828314ac20c8429119e199c712413987421b1449a413397e2034c6844115806a002c1b986bf022a0c6c3d584c5023b00040d1823f20b5046672085be822b081418d824480e31e341be8070822700d406241118cde1d14396410f8ca2222439c410da01e41dc188410980e6323c44640fb80d62dd40f940f783021754119405d99260172078caf90dba2b12075c1a100162822071c59f0b4627ca04ecc410dd60272066c6c30d36033417e40e18d5e129a069c00b1f8903461a584b4819f1e4c67282db05e219ca051cc9502f5027e2ca8c3b008a0282047c25f1d9d022e0058372810b12f46ee40758c26347a038c11b03ee1a9c03a4051875e0e22027c30705b901063628282804f00942ba800b0d81009601a89c5004a0dec0fb802707a2013c02080ed00c61ba2027c0130083269c46e40278d4e07dc1bd84d300161404784804f004e3a1c16680710c3e3cb40c4810100a1009e0088015004a06340238041011e009c6a486a5031a41ac6644071809e004435381f706f6134c0128501059a187c0138f2d20d61a9424881890fa6263c042893280a3059c4b9404f8d3e00940c6804f0b2203da027c6a703ee0dec269861f1e5a1c9c0318c24804f13c41dc8f2e804b109c038809f0e1e01c401a8027080e013c0c681f906f6134c20483f9014615cc280869f03ee1a9c79880cf0a463a1c0458051064e1aec09c9001021a3b0407a802481171a9c0fb818d203e03440458d1481a30dec269849502723b02067c18d01462852028c3c300a101c6850804f8ae61404005804f003202ac09483c4809f01c4110802707f219f4027875a80f7002c5854071804e10241fc818d0526254c0c68293004e0fe433e818d00360344027c5730a4d009e0c687e30c8a01ec1da80271c7a033c1bd804f08420e42027c07b0e1e01c45b8857308ce109c64987e3019e0dec387804e80e3191403d87e30a0215cc0238c1b01d6033c1bd81f7039a036c83040278c8a1f8c2b9807b004e011c28081f7019e0dec0388c1b01d60732038c7e300f6033c1bd84d30c8a06341da82a30e2a011c387800b04420f0c21080710501033e850832d111501ee81984270e1e1f8c32280cf1226203c7e1818d05260dec03d80d1822a27fc0ff407b96e2134c4898035018a01ec0709092819f0634322870f0fc6109c2808573055e0adc7e1877f068a029483287b906f6428400583c4818f21140218830818b1e341ba87ab0912264402189e681471b0c362870f0d8e327c7918282813f2714680408f8b22023a045c5df04960054250407b806a07dc1be86a700023c5c1288dae80eb20447434071805601d40398071058604747d5406985ae326c036405d841a326c15740598d86044a026c11b006e44940d94009823620843ca80091929012e64a83e2808708fc1aa8000807706ec54440398462002e02c80390076027c03c84830016028c03d804d0a1a010c0348447009607bc045887e80972bd456889d315fa184c1ae4043809a143402c80a30016080c104835100760bdc404804b0e1600fc0f782e30085013603d80590146002c10180390412027c03c80af06a200ec2a586c3009a031c81a87d90232175402e8809047603142b887a30df21dac56889d3026628ca062c95113da2b045bf8b9b019e294a03dc0590146002c01c8203041202bc0fb80c5086221fc03d804a818f016401c8203041202bc051800b009a027c03c803b0a961b0c068819d039e031c2ca8213081e15c43d487a30a4a1dcc0c786f917d2274c4a08a33060a056a063c19d018d03460268109021e0c8c02c86a101e203ec1f28ff4818f12e437c8aaf15ea274c58181eb14650316286804d08f6090c39b8e7a8117002c01b807b05620834025405d807e0d6402e407b80b2086c8568c8880d3002c02c8141018a15540fd880901a20834158404b901207240b2400b80761bd401c8209013e01e4241832d0016012c02c822905ee051403481e50a0501a601c809f00f2012c02c800b04520bdc0a2881d028207ec03d803b0df22b444e9812500b2012c01c800b04520bdc0a2809f00f2120c3e18ac71e01012e101845d013d002e101809f08ba002a021cafd15ea274c64c8940801708241908329040600e404f8079015e1a84361800b07c2064c0258043089e0bd428586e28087010c01c8203041202bc194832101a607dc04f807909060cb40a2803b00b2140c23480990546238480481630dea2e1c4f68faf16fd010e0058039040608240fb809f00f2120c196843d07da05141a8803b0a96016428182e508d202642d98feb0756010c310843118621be43e1404391962e7c28887a30f5a1ebc2f883d5139a2b6462f8aca8017002c101809f08b2051401d8059008601a485981f70115010e01c82090016010c10186c3015e093a005c043044e088401c82090642027c03c86a10d86044c2118145065a120c4ab8025001605c406382ab0a05) (ReplayFast.packedGroup 6 0x3be016826e81db00b41f340e7805a28b206ec02d0eb1036601688cc81af00b480a40cf805a3f3a064c02d0cd1031e0168872818b00b43a840bd805a1b4205bc02d0d3102d601687d080fb074403e409d875202f204cc56d018501be0168c0e809b0fcc061403786d2034c04e402f88ae1f9a016c06f0d3a1b34350802d007a08c43c08207016d00b604c802f00de00b4365869d0d9a1a6c350804d08ca118c33c8037056e12a406b844b10fa033a026c04d02a200bc037802d0d3a1b3434d86a119a6112c01b82b6809b01bc36586cd0d3e1a84026802d0d9a02d415b802f0d3a1a6c35080c881330314017806f005a1b2c34e86cd0d361a7c350806b179e052c15b881101320322062ca6500dd02d601b806e81331a7c350811a80df09cc08f8c1d1a4e00b41388d06805b00b4037801100e6006c47a8c80805b00b4017c69b0d421e34139861b1a4d00b604c869b018e1a74350802f005a112a017c0c7018a00b601682fb005a1a2405a802f01cd031634d86a1018a1a7434f8231048215fc66940c781ba0364052869b0d421e34062869b0d420df4657884f028e031c095883c819f1a7434d87bc818f033c63e40c5818a00b406340c58d421a6c1ba878d0d3a08c40628cc68133212c04c40c789a6031c34e869b0d42109c3eb908481cf1a2c366869b05a60b3c16a81c30e5a229c1c38d3681af1a7434d86a10975031e08f80c70d3a1a6c35086292109033e60e813b195d03262258c5c818f1a6c016869d0d4208c40a680c5806a112a033c22700cd010602081bb225e29ea061c8c70a9e002444740b9843a33f2043c7d30752021c4c740918b9e174c5fc400180020452015c317026a227408540218462055200cc6f9176100260108009022a33ac00c8a851c4a408422c80190042002408a8a8502810066010800922a604543c18ceb07ba00647ed802a80b30cb435f402b804200248a981150f0633ac1ee8019184219c200cc69d0032408463585d50d7e0dcc19088cc804f2c1c4e883b3146100868108fc50cf21d7433985670042009c015845f012a09b2015c2e305de1a3461983290d7d009e010814f0ce619e40048115097e15dc35f83c3007630cc1948c6b0305008633c8009022a00842bb8575004e02e424c8a84804f009c24c81a8804f00ac17740218ce6159c33c875d0012045400c880904da02541968ce7085604bc0fd85028033030c8104009804e175481085d700320024010857c8093054c00e4027873a08a47e24021887239fa00cc5d50bae03b2004c1531f890006680801916ee008400e8375001200d43c6879318d60e7412385d7123a00043d583c3114e3e7c21c805880131e4c00e80190f1a03240488375006a091c3d580c7078608f40b681d920d608643978027031a3b9436180cf0d3a1d442198a7b06d6012428480fd0a92267c08d800908b206ac062409186ea091c00080350f56031c19988a71f3e02442fd8fa109921f4c12c8f8c819f1e4c34b86950fb60c4417780f5133e1062064c0190ffd024621587ab00b317ec7d040199f8a3404048801d0f26086406780190b5e41ac01a837304860f0435f83cd0f56031c3e98021055d006600e80190baa0f3423c895c8033006434e8058815b02ac653409181220e740c68c6b0bae1cd2048c18d055219e433984bd015a175464680ad0baa0242056c2ef055219e40c68452803300640c68695073a0aa433c82ef0b6240ec00e8793026e0322048c0d3004300d408e40198d2a0e7400e8021039602dc00e80210032035c08782190d2a0bbc04880ad004e16bc236810c81af1a5409b839c812300843c98695003a072c1ce869d012202dc064c69506e60c4406980ef08fe0322056c219021e034c1b580d7010203bc0ea86e8803300743c980190621024634a869103bd00867e28d00803b1e4c34e83a10046008400e80ad01ce1a5418782ef030e02441b5828b0dc9039e01083a1192e02b434e8793004600740d880e7097a1f4c170867281cf1e4c1d0869d0046008400e80ad0362325c07384cb0ce1039e1d0829c815b008401185b0803b01cc008801d015a039c42b40ed80f21062015c5d717450086015802118d60124084839c804300ac01180ed1ac606c409c8289027e0084079413f9ac608ac01183a1203e065c2a841398056008c0768d63036205ac0158d63036208ac01183a10f261a741e480e7061e03ce108836b035103b611583a10f261a7417882a307921a5417783db01cf0f2434a89e518861542015c02b05de039c07688ff01ce0d02076c18705de0e843c98737041a0f6c2a840e780560bbc07680e7084a1e3c81040ed80560bbc1fd8187073a008c1d080ed0ab60dac80f817702d64022076c02b067a138c09c80e780463402015c0230d2a175401587c102d600ac09f86c50d3a175434986950f820a240ae9019006a039c1d08cb706d603b407980231382125c09c878d04ba0dd44d2833b0a2e3a9a0aec5d70baa10d209fc6950056039c1d08cb7004605dc1b584d51b4900ae01185fd005504262eb841880571a542ea86c50d3a4262011c3a10432008c34a85d70baa32dc0878ca700560ccc1df80d7083100ae1d08cb70d3a1f4410c8793192e16dc06b87d30b6619e42768027093a165c15b822b0745008e01a821907420bbc0ae83730d4a41ac2628ce902c2))) (q (q (ReplayFast.packedGroup 6 0xf0c28e806b16ea018c0328a6507960e9c00a8013014e02941218179004216942698932803f016400d4007873e00d418386c5015a02540518087003e001c011805f009221fc0168132809302b404a80810a760c1c36280d9003e001c06287e90016012420780c70e2e17f421940698bbe180c338405f815a025418386c50102036400f80c501460e7c01a87e9001617541c58c1700d100b607688cb00ba013412d8df48047007c0038307032a00ca00fc01b060e1b140568095018a1fa4196801f0156008c01680e901b900b61cf830700161204053805f0ce601ea011c3070d8a02b406287e9003e0cb405580a3073e002c24a80350866304c6758502803f02b4196809501460e7c183800b092a00d428480fd02ee07dc00f80a900be140a00fc0ad012a007c18386c5018a1fa4009832d086600b405882a3004502c604a839f060e002c24a850901fa05dc0fb80a3006a140a056c6bf003502ae113811681472dd403580068137184c2d6406983ee21fc0348fd5036a12b204bc5950179012e086804b18ed024e24a80f5025102460908382810f20b400d407380e6063a042cff9025a03d405b407d8d7205cc03e809a8103408400d407780361afc81080af06e501ce0008cd080e31bac3768ae480b7016c06140618c3a030a02ec6270185015621f80c2809f1574061404b8ac2030a024c3a7117d011e196804a8067002c019403d89ce050a01cc4d3055900960058024806b002c02740238016008a019c39f1a6500be26981b6804b0e7c2984023873e146a010c4d30591007634880ee8037340400086ee802f1be45f3401187e2030a000c0010042006c00886710ca219e43e986a5006a009400b801d001a14aa00ec0110042006c33886510cf21f4c35283bf05e618e4714800b00460e8401a801c804b008400d80110ce2194433c87d30d4a0efc17986391c52002c01183a1006a00bc00ec025003a022c17f80550d7e078c696827d006500be01080110cf20e8401a801b0ce219443e986a500ba002c36180e51f8a161430f877f005e044a00bc0350ca2005a010c035022a002c262808b0d7e008409c86131275009600e8c970f95007619c8333077e1f2a00bc63d0836030a008c011006a12441244011806a002c00886a5077e005c1d0801d004a1854072817505fe078c396827d0c72034c6968033827224ec0488093026e32f48664025802e0e8400886a501661b0c012858507d6044401b86c3074216141df800b003a1a9433983330c7200d42cc9033027234b404881db0d0a00f2012c011077e005c05a80b30d4a00d4396866f0b2e1a3c21b4017822a00d400886a5006600940058809002e2472019c0110cde02b2012c0110156025c00883bf014a02c40ce90e5004a4084199876508ca3b6c391806120761b3c4344025833a4394008800b0d4a00d409c8d2d004a1a3c33980c3006e18e408a893b0c2200e41f6811919fa00cc10f84ef02b100e601a8139127618442e9800b0bca33f408c87cf01c217040218d51025d009600883bf0162009436781b90e4500961f5846508c206741df80a5016202ac0058025066602140f68697050a01c2012c0b10f66020412a4011892200d40058011105613940618039004602d404b8aa30ce6035431c8853066a09f410b8025008e04e4696893b0c220a3a023c03520421fe41994025954603544298035004a0e340664039808e004402480971012002401c4049833a004441580c309ca133401a81391a5a045449d81191a720e6c0ed40478022139441580db0f962b7419c401180360044093902108ca06b200dc00b00460e840fc40119a86004400d800b101208dc00481268003002c7e28000807b010c37c812a8003002c000800b127602e449d8035027206440058cfd1276134c1c090f9023500d636a80d3024d00ce680800b0069009609f86c5074201cc01e8d2d009234041df89c5004a16140ed8033055e0ad435d877f1226004c04089a90dd100ce01b84710d8a002c4e2893b042e011c34b82ff061e01dc1f683f10186003401982a480ef20ec67e87c5071e1ed42b18fc106d9011e1d08076807b34041d08073007a0abc1798293021500f613f80a300e60e8409f8d01016a0efc1de801d010e165c1d086c5023a04c4079823506ea011c01e86e8810f07e483580870b2d047e26880c2823b0c3c20e40a384fe1b14067807080ef028c8044035826613f41f9853f215600d467e407380ee0bcc0398d0102170efc0b6407780ee1b4c6804077823a01dc08f82d900e609f41d083bf09ca0504085898e80ef34b40a2811f003a24ec2e880c304fa0e8401b81db12560fc40a587df00ee17dc091414b8ba211c449583f1083d047e005811d823a1be408f414580e634043398679077e0cba0a1c64d0ce104fe38d813f0cf10506696801d127634040cd81430ce904fe0e990be8247048c15b4035806a2e4a048c0350121008601a802080e300d4038400d806a003209cc0350f5504de01a8352825f00d44fb412b806a2eba08fc0351619047601a8bf2823700d44de410f82ae2622086c3ef0185042e10b815a8213040c52485531ab503de1d28221096d020e43389ba8087271c07b810915a2218466183130daa020c0a283730085042637a8ac881ef25ec0058cc2805b00b407b40f3805a075a019c02d0065) (ReplayFast.packedGroup 6 0x18c0008009001a012400d8043004e1aac27d86eb15ca272c092800715ce2ba42e88011005e196402c8da31b26193c12c8253004a36542b78d9080231c1c01483050d0e00ca006c6ed001301940398065000a02040318001009e0024024801b00862bbc4eb800d03ca3f541d380370b360f7c2ca804b0105003600089d7024a008c39487af18be00da004c049000a02040318001009e0064002808100c60004027801503421be407581250012355c31c800717ce003401e84230c0605bc0428c3b1faa363a004c0150df203ac27d806300022db468b87a30f5e1acc0928536800f17e4309823f1c063f2c6e940058022018c02a8013000a01240208007017e002401883a7012e00ac0298076806301240208031000f002402a8007000a002c472809b00a2016c6fa802b00ba169401c806080bb027c02a40418012015400380050016003402085ad00a21c1c02e805b1b6e37d40f4806f0055010602a800b0082002403c8053187600c203cc055001601040048013000a00c41d38097005601de02d8de88063002402a8013000a016c01881f700ba232c6d8403180aa004c002803080df027c2d2405580ca006c008c06300020042028c07700a1014e03b8054809b01dc07b404b80ee03c201fc077007d011603b807e807301dc0a4402b80ee1052010c077170500463768010803701dc0d0813300e6087403180810002152c00d8021009a017401c8238804301dc0998035008612ac27d851300421eb200dc077009601cc02280630002003400d868f09d2355c275871d00f20fb4044401b80ee0114039806f03420874099804d00ba006c01580531249006e03b807300ba012c022800d019e102c001801a809701a40258afd0002104a025c66300c501160258045006e01f4041c077006a010c09980810a9640443d187b501062a9c5778d1315d1020e3758fc1156611c4583407d80ee01cc022813307ea03c43758aa680f302042a5807900f9012e039804500c6012c2668083023e1f22041c077026601345538ae90ce200dc31c805d0fdd012e03b8073026601340258aa70102152c5748037081a31da03ec07715d204cc0d0893d043e14a401b404b80e601143e480770266013401b80770266012c3d484d71962330203cc077026606843758945043e024a034c06900eb0194039406980d20122038c07717e101a60d08105034201d40d0821d0f9e00862e0802080cf1bb44e640658012018a030c1031b19017e1e1839f00f1015e03b81330aa6010a00fc317003e202200dc077026602740508df5019e006a024c0770265009e00e802700771bac09e40278dda01c4369863900b20f0c01386eb00521c1c182805900522ba4040803b026619c4024893d00be020a024c67121ae02fc040803b038e015c19f804d0091017e22c805c80b3001c01780810c1611642ee85db00d1012602e8fb0804f1bb46b7401d8dda35bc32085f90da61bb4024801d000e004c002823f00c2009c7be8c9b192603e200ec6ed0c8218fc58180490dda19043698009006a010c57981250b9e08fc309801d060e0e7c01784951db900763698a31004e0c1400e405788b2020200ec6a9003a1dbc27a860080a7134c043404789a6042201fc047015900ee02980ac8073134c083403389a6185a015c4d3037d008e269815e8043134c18e401d89a60d22006c081001a42fc0e981f708b202b41b983a7182600ec04b80de801b1d5400690230cf2018a007c317005604d4138808e801b07dc00686c500920c1c01981990071003604081f70752304c3aa800f001a164c01f80210179003e0fb8c130092002c02f8059001e0324024800b1616012404081f71826002c02f8059001e01940338fed003a0ea40c98ba1038e19e40d280370662447402b895703a201f406c802301761534117859f0a0d019605681f707520c24190832312ae022c571808d00ca35242aa408b885a022a007cba1001d016663383dd019d008e25180bb00b100762ea800901021d5460980490016017c04a80230076197c305801d0a76039a04ac03501810086010906d07b9024e26990688117108c0114087820a31ba032c08d056d00fe5e7803f00ca29945ba80a5096501ee2d1803680f3077404983c280d7000437c820080c70114585405f910e42ea02cc10f02ae27a202ac133003701340868aa88013002400d4053815e006a027c577003501267e2801a808b022c0564039875202f201ac079003500be1cf8034805b33fc00d4023812a02b2008c6f900362c2c0048bdf00ba006c585800917be00b40088b6d0046164402281a115de016c0178963016a00e4014402d8036008c043804503420d9c585800917be00b40f8804900b61cac01480e5120a3f540804023803601140d08b0b00122f7c03f81050045012600d800917be00e601c8bec808b001400380130e0e00c602d8dec805b013c04c8bb08047134c02681f4804302840b4805502f9005610e83948027002c00383c2800b00845e7800b000e0f0c04a806b08862dd4031806501f629941e58087002a029c1218013066e1a5c15b80d7000a014c018401380c6004c003844300ca02940bc80a7002a025404383cb223229945ba806b179e002c1e186cf074a011414680050cf626fc448889300a6043479a40058e0616944628103000900865e7800b000e)) (q (ReplayFast.packedGroup 4 0x1b4c007805f1fa2123432c8e370032051c79c80171e7900663698eaf1d6e005e03d8266801f0014032800700d200d4007801704a2006421e803f0ebd00660028069000e00d43698c130c8e006401b80e31d6e04d4780401983ee0e9c00380030031005e002803500063da400b8edd027604d47928e9d03ee032c00cc1a50179005e7e8848d1d3a051c792400f800e0b941388257003e03fc0a3800f091a3c92009c00500ca01a400486a9003a1b4c01a800b047e1bb402480430dd6004c27d812515ca0e942e786130f12004476e82ff0929004e032801d0dda1bac57280911279002e004801d1936324c7e5806c801301d4002801300d2002c0048049002e275c46a803500863f540234017802601a40048313002e013412380190df203aa00cc0690016184c11f8fd503ee3c9200bc00500d2002c024801704ea22640f38035008e255200bc00500d2002c02488b1124600d445d829b13f100260098069002e00140058035001215942ac8020802f00140098069074e002c30985cf000e000c00b8049006a025c02185cb1565005e37c801300d20e9c00586130b9e001c001809700e2001401a8bb10b962db2009c0130016005c580401380ca006c0358016801b1be400d4007805a001a004c0450aa6015c005829e800f01940028081009e) (q (ReplayFast.packedGroup 3 0x1c02280151761001e032800d000700140318001006a001c001800b001201244eb8043160e2bbc0078ab318763f5402388d480130014032800b062601d40048063000202042a58035000e000c02486f901d62ec45f6845109f61744008839f00b218e4327802504fa43343ef87a71a2e29245b680971209003e03a8007092609ac068400b8dda0014032800900c6003c03a80010102152c01a80070006012402186ab09f61bac4e58ae90ba200441cf80590c9e009413e90cd0fbe1e9c68b8a49154e025c4644009801600ec004400f80ca009a005c0650012004c005861300cd002e00280070012004c005803500d2) (ReplayFast.packedGroup 1 0x500021174040400180ca000c00d86ed00ca0014001801b034201d40318001006a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30548 : (runProg 6 (evenMask 217) (s30548,get4 s30548 0) p30548).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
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
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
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
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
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
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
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
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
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
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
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
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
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
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h12 h20 h64 h76 h84 h91 h96 h99 h109 h112 h116 h117 h118 h123
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u35 := (R u99 Z1765 99)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s30548 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3868,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u1 Z817 1),(R (R Z5488 u91 91) u112 112),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1746,Z5866,Z1746,Z1746⟩,⟨(R Z2637 u35 35),(R Z6881 u116 116),(R Z2637 u35 35),(R Z2637 u35 35)⟩⟩,⟨⟨Z270,(R (R Z4624 u109 109) u112 112),Z270,Z270⟩,⟨Z1044,(R Z5581 u117 117),Z1044,Z1044⟩,⟨(R Z1920 u117 117),Z6200,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z2945 57),Z7069,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u12 Z452 12),(R Z5039 u112 112),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u57 Z1239 57),(R Z5646 u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2112 121),Z6484,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3325,(R Z7290 u116 116),Z3325,Z3325⟩⟩,⟨⟨(R Z651 u109 109),(R Z5346 u96 96),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1461,Z5759,Z1461,Z1461⟩,⟨(R (R Z2293 u76 76) u112 112),Z6739,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3613,(R Z7621 u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4200,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z895,(R Z5509 u96 96),Z895,Z895⟩,⟨(R u99 Z1793 99),Z5996,(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨(R u20 Z2679 20),(R Z6899 u116 116),(R u20 Z2679 20),(R u20 Z2679 20)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4952 u91 91),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5598 u96 96),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R Z1971 u118 118),Z6284,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7126 u116 116),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R Z492 u76 76),(R Z5220 u91 91),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1316,Z5678,Z1316,Z1316⟩,⟨Z2177,Z6550,Z2177,Z2177⟩,⟨Z3425,Z7414,Z3425,Z3425⟩⟩,⟨⟨Z689,(R Z5401 u112 112),Z689,Z689⟩,⟨(R u126 Z1535 126),(R (R Z5792 u109 109) u117 117),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2407,Z6760,Z2407,Z2407⟩,⟨Z3696,Z7740,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4356 u91 91) u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z943,(R Z5534 u109 109),Z943,Z943⟩,⟨Z1831,Z6048,Z1831,Z1831⟩,⟨Z2836,Z6934,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z338 7),(R Z4979 u96 96),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1139 7),(R Z5614 u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u99 (R u71 Z2016 71) 99),Z6352,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R (R Z3120 u123 123) u128 128),Z7192,(R (R Z3120 u123 123) u128 128),(R (R Z3120 u123 123) u128 128)⟩⟩,⟨⟨(R u12 Z554 12),(R Z5244 u96 96),(R u12 Z554 12),(R u12 Z554 12)⟩,⟨Z1352,(R Z5703 u117 117),Z1352,Z1352⟩,⟨(R u99 Z2224 99),(R Z6622 u116 116),(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨Z3458,Z7491,Z3458,Z3458⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5431 u91 91) u96 96),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1600 u91 91) u96 96),(R (R (R Z5819 u109 109) u112 112) u117 117),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2461,Z6797,Z2461,Z2461⟩,Z3756⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R Z4436 u96 96),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R u20 Z981 20),(R (R Z5559 u109 109) u112 112),(R u20 Z981 20),(R u20 Z981 20)⟩,⟨Z1857,Z6124,Z1857,Z1857⟩,⟨(R Z2877 u117 117),(R Z7025 u116 116),(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R u71 Z370 71),Z4997,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1175 71),(R (R Z5630 u96 96) u109 109),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2056,Z6410,Z2056,Z2056⟩,⟨(R (R Z3259 u123 123) u128 128),(R Z7246 u116 116),(R (R Z3259 u123 123) u128 128),(R (R Z3259 u123 123) u128 128)⟩⟩,⟨⟨(R u12 Z572 12),(R Z5296 u112 112),(R u12 Z572 12),(R u12 Z572 12)⟩,⟨(R u20 Z1403 20),(R Z5731 u109 109),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2253,Z6716,Z2253,Z2253⟩,⟨Z3564,Z7568,Z3564,Z3564⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5456 u91 91) u109 109),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1695 65),(R (R Z5843 u112 112) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2560,Z6838,Z2560,Z2560⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4064 u91 91),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z845 65),(R (R Z5493 u91 91) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1753,Z5872,Z1753,Z1753⟩,⟨(R u99 Z2658 99),Z6886,(R u99 Z2658 99),(R u99 Z2658 99)⟩⟩,⟨⟨Z288,(R Z4668 u112 112),Z288,Z288⟩,⟨Z1051,Z5586,Z1051,Z1051⟩,⟨Z1925,Z6224,Z1925,Z1925⟩,⟨(R u121 Z2951 121),Z7073,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z472,Z5045,Z472,Z472⟩,⟨(R u121 Z1270 121),(R Z5650 u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2125 121),Z6500,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3337,Z7297,Z3337,Z3337⟩⟩,⟨⟨Z657,(R Z5351 u96 96),Z657,Z657⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5766 u109 109),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6744,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3620,Z7646,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4252,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z908,(R (R Z5513 u96 96) u109 109),Z908,Z908⟩,⟨(R u99 Z1802 99),Z6012,(R u99 Z1802 99),(R u99 Z1802 99)⟩,⟨(R u20 Z2684 20),Z6909,(R u20 Z2684 20),(R u20 Z2684 20)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4958 u91 91) u109 109),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1113,(R Z5602 u96 96),Z1113,Z1113⟩,⟨(R Z1976 u118 118),Z6300,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u57 Z3029 57),(R Z7135 u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u91 91),Z5224,(R (R (R Z540 u67 67) u76 76) u91 91),(R (R (R Z540 u67 67) u76 76) u91 91)⟩,⟨Z1325,(R Z5685 u109 109),Z1325,Z1325⟩,⟨Z2186,Z6568,Z2186,Z2186⟩,⟨Z3432,(R Z7442 u116 116),Z3432,Z3432⟩⟩,⟨⟨Z693,(R Z5419 u91 91),Z693,Z693⟩,⟨(R u126 Z1546 126),(R Z5797 u112 112),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2426,Z6779,Z2426,Z2426⟩,⟨Z3712,Z7755,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4372 u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R Z968 u67 67) u84 84) u91 91),Z5539,(R (R (R Z968 u67 67) u84 84) u91 91),(R (R (R Z968 u67 67) u84 84) u91 91)⟩,⟨Z1835,Z6062,Z1835,Z1835⟩,⟨Z2850,Z6950,Z2850,Z2850⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4984 u96 96) u112 112),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1146 7),(R (R Z5618 u96 96) u112 112),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u99 (R u71 Z2022 71) 99),Z6368,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u126 Z3199 126),Z7206,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u12 Z558 12),(R Z5251 u112 112),(R u12 Z558 12),(R u12 Z558 12)⟩,⟨Z1363,(R Z5710 u112 112),Z1363,Z1363⟩,⟨(R Z2238 u123 123),Z6664,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3503,Z7503,Z3503,Z3503⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5435 u91 91) u96 96) u109 109),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z5826 u109 109),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R u64 Z2471 64),Z6807,(R u64 Z2471 64),(R u64 Z2471 64)⟩,Z3778⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4460 u96 96),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u20 Z985 20),(R Z5566 u112 112),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z1871,Z6148,Z1871,Z1871⟩,⟨(R u64 Z2887 64),Z7043,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨(R u1 Z398 1),Z5010,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u20 Z1193 20),(R (R (R Z5634 u96 96) u112 112) u117 117),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2068,Z6432,Z2068,Z2068⟩,⟨(R u64 (R u62 Z3266 62) 64),Z7254,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨Z615,(R (R Z5314 u91 91) u96 96),Z615,Z615⟩,⟨Z1407,(R Z5735 u112 112),Z1407,Z1407⟩,⟨(R u12 Z2257 12),Z6720,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3570,(R Z7586 u116 116),Z3570,Z3570⟩⟩,⟨⟨(R u12 Z771 12),(R Z5463 u91 91),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R u65 Z1703 65),(R (R Z5847 u112 112) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2584 u58 58),Z6848,(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4084,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z853 65),(R Z5501 u91 91),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1757,Z5968,Z1757,Z1757⟩,⟨Z2669,Z6890,Z2669,Z2669⟩⟩,⟨⟨Z293,Z4926,Z293,Z293⟩,⟨(R Z1073 u117 117),(R (R Z5590 u96 96) u109 109),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6240,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u121 Z2960 121),Z7083,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z484,(R Z5053 u117 117),Z484,Z484⟩,⟨(R Z1282 u91 91),Z5657,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6520,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3375,(R Z7360 u116 116),Z3375,Z3375⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5371,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1487,(R Z5771 u112 112),Z1487,Z1487⟩,⟨(R u126 Z2391 126),Z6750,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3663,(R Z7695 u116 116),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4308,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z912 u84 84),(R (R Z5517 u96 96) u117 117),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R u99 (R Z1813 u67 67) 99),(R Z6024 u116 116),(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨Z2735,Z6917,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z330 71),(R Z4965 u91 91),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1125 u118 118),(R Z5606 u96 96),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u7 Z1987 7),Z6312,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3033 57),Z7146,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R Z545 u67 67) u91 91),Z5233,(R (R Z545 u67 67) u91 91),(R (R Z545 u67 67) u91 91)⟩,⟨Z1336,(R (R Z5689 u112 112) u117 117),Z1336,Z1336⟩,⟨Z2196,Z6588,Z2196,Z2196⟩,⟨Z3441,Z7449,Z3441,Z3441⟩⟩,⟨⟨Z701,(R (R Z5423 u91 91) u109 109),Z701,Z701⟩,⟨Z1560,(R Z5801 u112 112),Z1560,Z1560⟩,⟨(R (R Z2448 u109 109) u112 112),Z6784,(R (R Z2448 u109 109) u112 112),(R (R Z2448 u109 109) u112 112)⟩,⟨Z3718,(R Z7774 u116 116),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4396 u112 112),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u20 Z973 20),(R Z5544 u112 112),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1844,Z6092,Z1844,Z1844⟩,⟨Z2859,Z6973,Z2859,Z2859⟩⟩,⟨⟨(R u71 Z362 71),(R Z4988 u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1161 71),(R Z5622 u96 96),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2041,Z6384,Z2041,Z2041⟩,⟨(R (R u126 (R Z3210 u118 118) 126) u128 128),Z7217,(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R u126 (R Z3210 u118 118) 126) u128 128)⟩⟩,⟨⟨(R u12 Z562 12),Z5274,(R u12 Z562 12),(R u12 Z562 12)⟩,⟨Z1394,Z5719,Z1394,Z1394⟩,⟨Z2245,(R Z6684 u116 116),Z2245,Z2245⟩,⟨Z3515,Z7521,Z3515,Z3515⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5439 u91 91) u96 96) u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u64 Z1615 64),(R (R Z5834 u109 109) u117 117),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u57 Z2512 57),Z6815,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3784⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4504,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u20 Z989 20),(R Z5570 u112 112),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1879,Z6172,Z1879,Z1879⟩,⟨(R (R (R Z2925 u116 116) u118 118) u128 128),(R Z7051 u116 116),(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R (R Z2925 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u65 Z422 65),Z5027,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1212,(R Z5638 u96 96),Z1212,Z1212⟩,⟨(R Z2077 u112 112),Z6448,(R Z2077 u112 112),(R Z2077 u112 112)⟩,⟨(R u64 (R u62 Z3276 62) 64),(R Z7263 u116 116),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨Z625,(R Z5333 u112 112),Z625,Z625⟩,⟨(R u20 Z1412 20),Z5740,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u12 Z2262 12),(R Z6729 u116 116),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3579,Z7592,Z3579,Z3579⟩⟩,⟨⟨Z782,(R Z5472 u91 91),Z782,Z782⟩,⟨Z1724,(R Z5851 u112 112),Z1724,Z1724⟩,⟨(R (R Z2607 u116 116) u118 118),Z6858,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4100,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z875 20),(R (R Z5505 u91 91) u117 117),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1761,Z5984,Z1761,Z1761⟩,⟨(R u20 Z2673 20),Z6895,(R u20 Z2673 20),(R u20 Z2673 20)⟩⟩,⟨⟨Z297,Z4936,Z297,Z297⟩,⟨Z1077,(R (R Z5594 u96 96) u117 117),Z1077,Z1077⟩,⟨Z1961,Z6256,Z1961,Z1961⟩,⟨(R (R u121 Z2964 121) u123 123),Z7097,(R (R u121 Z2964 121) u123 123),(R (R u121 Z2964 121) u123 123)⟩⟩,⟨⟨(R Z488 u76 76),(R Z5208 u91 91),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R Z1312 u58 58),Z5670,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2163,Z6534,Z2163,Z2163⟩,⟨Z3385,Z7408,Z3385,Z3385⟩⟩,⟨⟨Z682,(R (R Z5390 u109 109) u112 112),Z682,Z682⟩,⟨Z1497,Z5781,Z1497,Z1497⟩,⟨Z2401,Z6755,Z2401,Z2401⟩,⟨Z3689,Z7736,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4328 u91 91),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z916 u84 84),(R Z5524 u109 109),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R u99 (R Z1817 u67 67) 99),Z6036,(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨Z2825,Z6922,Z2825,Z2825⟩⟩,⟨⟨Z334,(R Z4972 u112 112),Z334,Z334⟩,⟨Z1129,(R (R Z5610 u96 96) u112 112),Z1129,Z1129⟩,⟨(R u71 Z2007 71),Z6332,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u64 Z3090 64),Z7173,(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨(R u12 Z550 12),(R Z5237 u96 96),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1340,Z5693,Z1340,Z1340⟩,⟨Z2216,Z6600,Z2216,Z2216⟩,⟨Z3447,(R Z7459 u116 116),Z3447,Z3447⟩⟩,⟨⟨Z705,(R (R Z5427 u91 91) u117 117),Z705,Z705⟩,⟨Z1577,Z5814,Z1577,Z1577⟩,⟨(R Z2452 u112 112),Z6793,(R Z2452 u112 112),(R Z2452 u112 112)⟩,⟨Z3737,Z7808,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4416,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u20 Z977 20),(R Z5551 u109 109),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u99 Z1849 99),Z6108,(R u99 Z1849 99),(R u99 Z1849 99)⟩,⟨(R Z2872 u117 117),Z6993,(R Z2872 u117 117),(R Z2872 u117 117)⟩⟩,⟨⟨(R u71 Z366 71),Z4993,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1169 71),(R (R Z5626 u96 96) u109 109),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2052,(R Z6396 u116 116),Z2052,Z2052⟩,⟨(R u64 Z3221 64),Z7223,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u12 Z566 12),(R Z5290 u109 109),(R u12 Z566 12),(R u12 Z566 12)⟩,⟨Z1398,(R (R Z5725 u109 109) u112 112),Z1398,Z1398⟩,⟨(R u12 Z2249 12),Z6708,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3524,(R Z7537 u116 116),Z3524,Z3524⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5447 u91 91) u112 112),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1666 1),(R (R Z5839 u112 112) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2542 121),Z6829,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3795⟩⟩,⟨⟨⟨Z259,(R Z4564 u112 112),Z259,Z259⟩,⟨(R u20 Z995 20),(R Z5577 u117 117),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1894,Z6188,Z1894,Z1894⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),Z7056,(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u65 Z430 65),(R Z5035 u109 109),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1231 u84 84),(R Z5642 u96 96),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2083,Z6464,Z2083,Z2083⟩,⟨(R u64 (R u62 Z3280 62) 64),Z7278,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨Z646,(R Z5342 u96 96),Z646,Z646⟩,⟨(R (R (R Z1444 u76 76) u84 84) u91 91),Z5750,(R (R (R Z1444 u76 76) u84 84) u91 91),(R (R (R Z1444 u76 76) u84 84) u91 91)⟩,⟨Z2282,Z6734,Z2282,Z2282⟩,⟨Z3595,Z7596,Z3595,Z3595⟩⟩,⟨⟨(R (R Z808 u96 96) u112 112),(R Z5480 u91 91),(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨Z1740,(R Z5858 u117 117),Z1740,Z1740⟩,⟨Z2613,(R Z6872 u116 116),Z2613,Z2613⟩,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3875,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z823 1),(R (R (R Z5490 u91 91) u112 112) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1749,Z5868,Z1749,Z1749⟩,⟨(R u99 Z2651 99),(R Z6883 u116 116),(R u99 Z2651 99),(R u99 Z2651 99)⟩⟩,⟨⟨Z271,(R (R Z4636 u109 109) u117 117),Z271,Z271⟩,⟨Z1046,(R Z5582 u117 117),Z1046,Z1046⟩,⟨(R (R Z1921 u109 109) u117 117),Z6212,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u57 Z2946 57),Z7070,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u12 Z453 12),(R Z5040 u112 112),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u57 Z1242 57),(R (R Z5647 u96 96) u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2117 121),(R Z6488 u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3326,Z7293,Z3326,Z3326⟩⟩,⟨⟨Z652,(R (R Z5348 u96 96) u117 117),Z652,Z652⟩,⟨Z1464,Z5760,Z1464,Z1464⟩,⟨(R (R Z2294 u76 76) u112 112),Z6740,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3614,(R Z7628 u116 116),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4204 u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z897,(R Z5510 u96 96),Z897,Z897⟩,⟨(R u99 Z1794 99),Z5998,(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨Z2680,Z6900,Z2680,Z2680⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4953 u91 91) u96 96),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1103,(R Z5599 u96 96),Z1103,Z1103⟩,⟨(R Z1973 u118 118),(R Z6288 u116 116),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u57 Z3020 57),Z7128,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z493,(R Z5221 u91 91),Z493,Z493⟩,⟨Z1317,Z5679,Z1317,Z1317⟩,⟨Z2180,Z6554,Z2180,Z2180⟩,⟨Z3427,Z7420,Z3427,Z3427⟩⟩,⟨⟨Z690,Z5406,Z690,Z690⟩,⟨(R u126 Z1536 126),(R Z5794 u109 109),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2413,(R Z6762 u116 116),Z2413,Z2413⟩,⟨Z3707,Z7742,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4360 u91 91),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R Z964 u67 67) u84 84) u91 91),(R Z5535 u112 112),(R (R (R Z964 u67 67) u84 84) u91 91),(R (R (R Z964 u67 67) u84 84) u91 91)⟩,⟨Z1832,Z6052,Z1832,Z1832⟩,⟨Z2839,Z6936,Z2839,Z2839⟩⟩,⟨⟨(R u7 Z339 7),(R Z4981 u96 96),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1141 7),(R Z5615 u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2018 71),Z6356,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z7193,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u12 Z555 12),(R Z5245 u96 96),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1358,Z5705,Z1358,Z1358⟩,⟨(R u99 Z2226 99),Z6628,(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨Z3469,Z7495,Z3469,Z3469⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5432 u91 91) u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R Z5820 u109 109) u112 112),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u64 Z2462 64),Z6800,(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3763⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R (R Z4444 u96 96) u112 112),(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨(R u20 Z982 20),(R (R Z5562 u109 109) u117 117),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1859,Z6128,Z1859,Z1859⟩,⟨Z2878,Z7037,Z2878,Z2878⟩⟩,⟨⟨Z386,(R Z4998 u117 117),Z386,Z386⟩,⟨Z1177,(R (R Z5631 u96 96) u109 109),Z1177,Z1177⟩,⟨Z2057,Z6412,Z2057,Z2057⟩,⟨(R (R Z3260 u123 123) u128 128),Z7248,(R (R Z3260 u123 123) u128 128),(R (R Z3260 u123 123) u128 128)⟩⟩,⟨⟨Z599,(R Z5297 u112 112),Z599,Z599⟩,⟨(R u12 Z1404 12),(R Z5732 u112 112),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨Z2254,Z6717,Z2254,Z2254⟩,⟨Z3566,Z7578,Z3566,Z3566⟩⟩,⟨⟨Z754,(R (R Z5457 u91 91) u112 112),Z754,Z754⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z5844 u112 112),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨Z2576,Z6839,Z2576,Z2576⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4068,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z847 65),(R Z5497 u91 91),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1754,Z5956,Z1754,Z1754⟩,⟨(R (R Z2661 u116 116) u123 123),Z6887,(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩⟩,⟨⟨Z289,(R Z4672 u112 112),Z289,Z289⟩,⟨Z1054,(R Z5587 u96 96),Z1054,Z1054⟩,⟨Z1928,(R Z6228 u116 116),Z1928,Z1928⟩,⟨(R u121 Z2953 121),Z7076,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z473,Z5049,Z473,Z473⟩,⟨(R u121 Z1271 121),(R Z5651 u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2131 u109 109),Z6504,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨Z3339,Z7298,Z3339,Z3339⟩⟩,⟨⟨Z663,(R Z5356 u112 112),Z663,Z663⟩,⟨Z1475,(R Z5768 u112 112),Z1475,Z1475⟩,⟨(R (R Z2318 u46 46) u61 61),Z6745,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3635,(R Z7650 u116 116),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4264 u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z909,(R (R Z5514 u96 96) u112 112),Z909,Z909⟩,⟨(R u99 Z1803 99),Z6016,(R u99 Z1803 99),(R u99 Z1803 99)⟩,⟨(R u20 Z2685 20),Z6911,(R u20 Z2685 20),(R u20 Z2685 20)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4959 u91 91) u112 112),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1114,(R Z5603 u96 96),Z1114,Z1114⟩,⟨Z1977,Z6304,Z1977,Z1977⟩,⟨(R u57 Z3030 57),Z7137,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R (R Z541 u67 67) u76 76),(R Z5227 u109 109),(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨Z1326,(R Z5686 u109 109),Z1326,Z1326⟩,⟨Z2187,Z6572,Z2187,Z2187⟩,⟨Z3433,Z7444,Z3433,Z3433⟩⟩,⟨⟨Z696,(R Z5420 u91 91),Z696,Z696⟩,⟨Z1553,(R (R Z5798 u112 112) u117 117),Z1553,Z1553⟩,⟨Z2427,Z6780,Z2427,Z2427⟩,⟨Z3713,(R Z7757 u116 116),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4380,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z969 u67 67) u91 91),Z5540,(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,⟨Z1836,Z6068,Z1836,Z1836⟩,⟨Z2856,Z6960,Z2856,Z2856⟩⟩,⟨⟨(R u7 Z343 7),(R Z4985 u96 96),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1148 7),(R Z5619 u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2023 71),Z6370,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3205 126),Z7209,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u12 Z559 12),(R Z5260 u109 109),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1364,Z5711,Z1364,Z1364⟩,⟨Z2242,(R Z6668 u116 116),Z2242,Z2242⟩,⟨Z3505,Z7512,Z3505,Z3505⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5436 u91 91) u96 96) u112 112),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1605 u91 91),(R Z5829 u109 109),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2472,Z6808,Z2472,Z2472⟩,Z3780⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4464 u96 96),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u20 Z986 20),(R Z5567 u112 112),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1873,Z6152,Z1873,Z1873⟩,⟨Z2888,Z7044,Z2888,Z2888⟩⟩,⟨⟨(R u65 Z415 65),(R Z5014 u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u20 Z1195 20),(R (R Z5635 u96 96) u112 112),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2069,Z6436,Z2069,Z2069⟩,⟨(R u64 (R u62 Z3267 62) 64),(R Z7255 u116 116),(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨Z620,(R Z5315 u91 91),Z620,Z620⟩,⟨(R u20 (R u12 Z1408 12) 20),(R Z5736 u112 112),(R u20 (R u12 Z1408 12) 20),(R u20 (R u12 Z1408 12) 20)⟩,⟨(R u12 Z2258 12),Z6723,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3572,Z7588,Z3572,Z3572⟩⟩,⟨⟨Z774,(R (R Z5466 u91 91) u112 112),Z774,Z774⟩,⟨(R u65 Z1704 65),(R (R Z5848 u112 112) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6853,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4088,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z854 65),(R Z5502 u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1758,Z5972,Z1758,Z1758⟩,⟨(R u20 Z2670 20),Z6891,(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨Z294,Z4927,Z294,Z294⟩,⟨(R Z1074 u117 117),(R (R Z5591 u96 96) u112 112),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6244,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2961 121),Z7084,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z485,Z5055,Z485,Z485⟩,⟨Z1288,(R Z5659 u117 117),Z1288,Z1288⟩,⟨(R (R Z2159 u46 46) u58 58),Z6524,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3380,Z7398,Z3380,Z3380⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5375 u112 112),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1490,(R Z5772 u112 112),Z1490,Z1490⟩,⟨(R u126 Z2393 126),Z6751,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3671,(R Z7703 u116 116),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4313 u91 91),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z913 u84 84),(R Z5518 u96 96),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u99 (R Z1814 u67 67) 99),Z6028,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6918,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4966 u96 96),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1126 u118 118),(R Z5607 u96 96),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u7 Z1992 7),Z6316,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3034 57),Z7147,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u12 Z547 12),Z5234,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1337,(R Z5690 u112 112),Z1337,Z1337⟩,⟨(R Z2210 u35 35),Z6592,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨Z3443,(R Z7451 u116 116),Z3443,Z3443⟩⟩,⟨⟨Z702,(R (R Z5424 u91 91) u112 112),Z702,Z702⟩,⟨Z1566,Z5805,Z1566,Z1566⟩,⟨(R (R Z2449 u109 109) u112 112),Z6789,(R (R Z2449 u109 109) u112 112),(R (R Z2449 u109 109) u112 112)⟩,⟨Z3719,(R Z7792 u116 116),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4400,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u20 Z974 20),Z5548,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u99 Z1845 99),(R Z6096 u116 116),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨Z2860,Z6983,Z2860,Z2860⟩⟩,⟨⟨(R u71 Z363 71),(R Z4989 u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1163 71),(R Z5623 u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2042,Z6386,Z2042,Z2042⟩,⟨Z3211,Z7218,Z3211,Z3211⟩⟩,⟨⟨(R u12 Z563 12),(R Z5278 u112 112),(R u12 Z563 12),(R u12 Z563 12)⟩,⟨Z1395,Z5722,Z1395,Z1395⟩,⟨(R u12 Z2246 12),Z6688,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3519,Z7522,Z3519,Z3519⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z5440 u91 91) u96 96),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u64 Z1616 64),(R Z5836 u109 109),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u57 Z2518 57),(R Z6816 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3786⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4524 u109 109),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u20 Z990 20),(R Z5571 u112 112),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1885,Z6176,Z1885,Z1885⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),Z7053,(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z5029 u109 109) u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1224,(R (R Z5639 u96 96) u117 117),Z1224,Z1224⟩,⟨(R Z2078 u112 112),Z6452,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7266,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨Z626,Z5338,Z626,Z626⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u91 91) u96 96),Z5741,(R (R (R (R Z1441 u76 76) u84 84) u91 91) u96 96),(R (R (R (R Z1441 u76 76) u84 84) u91 91) u96 96)⟩,⟨Z2270,Z6731,Z2270,Z2270⟩,⟨Z3589,Z7593,Z3589,Z3589⟩⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R (R Z5474 u91 91) u112 112),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨Z1726,(R Z5852 u112 112),Z1726,Z1726⟩,⟨(R (R Z2608 u116 116) u118 118),Z6859,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4116,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z877 20),(R Z5506 u91 91),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1762,Z5988,Z1762,Z1762⟩,⟨(R u20 Z2675 20),Z6896,(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨Z298,(R Z4939 u96 96),Z298,Z298⟩,⟨Z1079,(R Z5595 u96 96),Z1079,Z1079⟩,⟨Z1963,Z6260,Z1963,Z1963⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7098,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z489 u76 76),(R (R Z5209 u91 91) u96 96),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5672 u109 109),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2164,Z6536,Z2164,Z2164⟩,⟨Z3386,(R Z7409 u116 116),Z3386,Z3386⟩⟩,⟨⟨Z683,(R Z5395 u109 109),Z683,Z683⟩,⟨Z1498,(R Z5783 u117 117),Z1498,Z1498⟩,⟨Z2402,Z6756,Z2402,Z2402⟩,⟨Z3690,Z7737,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4340 u91 91) u109 109),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z917,(R Z5525 u112 112),Z917,Z917⟩,⟨Z1818,Z6040,Z1818,Z1818⟩,⟨Z2826,Z6923,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z335 7),(R Z4975 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1132 7),(R Z5611 u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u99 (R u71 Z2010 71) 99),Z6340,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R Z3095 u58 58),(R Z7186 u116 116),(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨(R u12 Z551 12),(R (R Z5239 u96 96) u109 109),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1346,Z5695,Z1346,Z1346⟩,⟨(R u99 Z2217 99),Z6608,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨Z3451,(R Z7484 u116 116),Z3451,Z3451⟩⟩,⟨⟨(R u7 Z707 7),(R Z5428 u91 91),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1579,Z5816,Z1579,Z1579⟩,⟨(R Z2453 u109 109),Z6794,(R Z2453 u109 109),(R Z2453 u109 109)⟩,⟨Z3738,(R Z7810 u116 116),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),Z4420,(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,⟨(R u20 Z978 20),(R Z5552 u112 112),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R u99 Z1851 99),Z6112,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R Z2873 u117 117),Z6995,(R Z2873 u117 117),(R Z2873 u117 117)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4994 u109 109),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1171 71),(R (R Z5627 u96 96) u109 109),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2053,Z6400,Z2053,Z2053⟩,⟨Z3231,Z7224,Z3231,Z3231⟩⟩,⟨⟨(R u12 Z569 12),(R Z5292 u112 112),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u20 Z1399 20),(R Z5726 u109 109),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2250,(R Z6712 u116 116),Z2250,Z2250⟩,⟨Z3527,Z7540,Z3527,Z3527⟩⟩,⟨⟨(R u71 Z746 71),(R Z5448 u91 91),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u99 (R u65 Z1689 65) 99),(R Z5840 u112 112),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R u121 Z2547 121),Z6830,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3801⟩⟩,⟨⟨⟨Z267,(R Z4592 u109 109),Z267,Z267⟩,⟨(R u20 Z996 20),Z5578,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1895,Z6192,Z1895,Z1895⟩,⟨(R u57 Z2939 57),Z7058,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z5036 u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1233 u84 84) u96 96),(R (R Z5643 u96 96) u117 117),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨(R u57 Z2086 57),Z6472,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3319,(R Z7281 u116 116),Z3319,Z3319⟩⟩,⟨⟨(R Z647 u109 109),(R Z5343 u96 96),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R (R (R (R Z1445 u76 76) u84 84) u91 91) u96 96),Z5751,(R (R (R (R Z1445 u76 76) u84 84) u91 91) u96 96),(R (R (R (R Z1445 u76 76) u84 84) u91 91) u96 96)⟩,⟨(R Z2289 u112 112),Z6735,(R Z2289 u112 112),(R Z2289 u112 112)⟩,⟨Z3596,Z7602,Z3596,Z3596⟩⟩,⟨⟨(R (R (R Z809 u76 76) u96 96) u112 112),(R (R (R Z5481 u91 91) u109 109) u112 112),(R (R (R Z809 u76 76) u96 96) u112 112),(R (R (R Z809 u76 76) u96 96) u112 112)⟩,⟨Z1741,Z5860,Z1741,Z1741⟩,⟨Z2620,Z6874,Z2620,Z2620⟩,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3881,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z840 65),(R (R Z5491 u91 91) u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1750,(R Z5869 u117 117),Z1750,Z1750⟩,⟨Z2652,Z6884,Z2652,Z2652⟩⟩,⟨⟨Z285,(R Z4648 u109 109),Z285,Z285⟩,⟨Z1047,(R Z5583 u117 117),Z1047,Z1047⟩,⟨(R (R Z1923 u109 109) u117 117),Z6216,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7071,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u12 Z456 12),(R Z5041 u112 112),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R u57 Z1248 57),(R (R Z5648 u96 96) u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2119 121),Z6492,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3328,Z7294,Z3328,Z3328⟩⟩,⟨⟨Z653,(R Z5349 u96 96),Z653,Z653⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5761 u109 109) u112 112),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2310,Z6742,Z2310,Z2310⟩,⟨Z3616,(R Z7632 u116 116),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z4228 u112 112),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z899,(R Z5511 u96 96),Z899,Z899⟩,⟨(R u99 Z1797 99),Z6000,(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R u20 Z2681 20),Z6901,(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4954 u91 91),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1105,(R (R Z5600 u96 96) u109 109),Z1105,Z1105⟩,⟨(R Z1974 u118 118),Z6292,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u57 Z3021 57),Z7133,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u12 Z503 12),(R Z5222 u96 96),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1320,(R (R Z5680 u109 109) u112 112),Z1320,Z1320⟩,⟨Z2183,Z6558,Z2183,Z2183⟩,⟨Z3428,(R Z7421 u116 116),Z3428,Z3428⟩⟩,⟨⟨Z691,Z5417,Z691,Z691⟩,⟨(R u126 Z1544 126),(R Z5795 u109 109),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2415,Z6764,Z2415,Z2415⟩,⟨Z3708,Z7743,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4364 u91 91),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z966 u67 67) u84 84),Z5537,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1833,Z6056,Z1833,Z1833⟩,⟨Z2842,Z6937,Z2842,Z2842⟩⟩,⟨⟨(R u7 Z340 7),(R Z4982 u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1143 7),(R Z5616 u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2019 71),Z6360,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7198,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u12 Z556 12),(R Z5246 u96 96),(R u12 Z556 12),(R u12 Z556 12)⟩,⟨Z1359,Z5706,Z1359,Z1359⟩,⟨(R u99 Z2230 99),Z6656,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z3472,(R Z7499 u116 116),Z3472,Z3472⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5433 u91 91) u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1602 u91 91) u96 96),(R (R Z5821 u109 109) u112 112),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2463,(R Z6804 u116 116),Z2463,Z2463⟩,Z3775⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),(R (R Z4453 u96 96) u117 117),(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨(R u20 Z983 20),(R Z5563 u109 109),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1862,Z6130,Z1862,Z1862⟩,⟨Z2884,Z7038,Z2884,Z2884⟩⟩,⟨⟨Z387,(R Z5005 u112 112),Z387,Z387⟩,⟨Z1182,(R (R Z5632 u96 96) u112 112),Z1182,Z1182⟩,⟨Z2059,Z6416,Z2059,Z2059⟩,⟨(R Z3261 u128 128),Z7251,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z606,Z5301,Z606,Z606⟩,⟨(R u20 Z1405 20),(R Z5733 u112 112),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R u12 Z2255 12),Z6718,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3568,Z7579,Z3568,Z3568⟩⟩,⟨⟨Z758,(R Z5459 u91 91),Z758,Z758⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z5845 u112 112),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6844,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4072 u96 96),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z849 65),(R Z5498 u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1755,Z5960,Z1755,Z1755⟩,⟨Z2667,Z6888,Z2667,Z2667⟩⟩,⟨⟨Z290,(R Z4716 u117 117),Z290,Z290⟩,⟨Z1070,(R Z5588 u96 96),Z1070,Z1070⟩,⟨Z1931,Z6232,Z1931,Z1931⟩,⟨(R u121 Z2958 121),Z7078,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z476,Z5050,Z476,Z476⟩,⟨(R u121 Z1279 121),(R Z5652 u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2136,Z6512,Z2136,Z2136⟩,⟨Z3372,Z7322,Z3372,Z3372⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5357,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1484,(R Z5769 u112 112),Z1484,Z1484⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6746 u116 116),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3653,Z7688,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4276,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z910,(R Z5515 u96 96),Z910,Z910⟩,⟨(R u99 Z1805 99),Z6020,(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨(R u20 Z2686 20),Z6912,(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4962 u91 91) u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1119,(R (R Z5604 u96 96) u117 117),Z1119,Z1119⟩,⟨(R u7 Z1981 7),Z6308,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3031 57),Z7142,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u91 91),(R Z5228 u112 112),(R (R (R Z543 u67 67) u76 76) u91 91),(R (R (R Z543 u67 67) u76 76) u91 91)⟩,⟨Z1328,(R Z5687 u112 112),Z1328,Z1328⟩,⟨Z2188,Z6580,Z2188,Z2188⟩,⟨Z3437,Z7447,Z3437,Z3437⟩⟩,⟨⟨Z699,(R Z5421 u91 91),Z699,Z699⟩,⟨Z1554,(R Z5799 u112 112),Z1554,Z1554⟩,⟨Z2444,Z6782,Z2444,Z2444⟩,⟨Z3715,(R Z7764 u116 116),Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z87,Z4388,Z87,Z87⟩,⟨(R u20 Z971 20),Z5541,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1837,Z6080,Z1837,Z1837⟩,⟨Z2857,Z6961,Z2857,Z2857⟩⟩,⟨⟨(R u7 Z344 7),(R Z4986 u96 96),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1149 7),(R Z5620 u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2030,Z6380,Z2030,Z2030⟩,⟨(R u126 Z3206 126),(R Z7213 u116 116),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u12 Z560 12),(R Z5261 u112 112),(R u12 Z560 12),(R u12 Z560 12)⟩,⟨Z1365,Z5715,Z1365,Z1365⟩,⟨Z2243,Z6672,Z2243,Z2243⟩,⟨Z3509,Z7513,Z3509,Z3509⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5437 u91 91) u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1611,(R Z5831 u109 109),Z1611,Z1611⟩,⟨Z2507,Z6809,Z2507,Z2507⟩,Z3782⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4465 u96 96),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u20 Z987 20),(R (R Z5568 u112 112) u117 117),(R u20 Z987 20),(R u20 Z987 20)⟩,⟨Z1876,Z6160,Z1876,Z1876⟩,⟨Z2897,Z7048,Z2897,Z2897⟩⟩,⟨⟨(R u65 Z418 65),Z5019,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u20 Z1200 20),(R (R Z5636 u96 96) u112 112),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z2072,Z6440,Z2072,Z2072⟩,⟨(R u64 (R u62 Z3268 62) 64),Z7257,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨Z621,(R Z5325 u91 91),Z621,Z621⟩,⟨(R u20 Z1409 20),(R Z5737 u112 112),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u12 Z2260 12),Z6725,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3574,Z7589,Z3574,Z3574⟩⟩,⟨⟨(R u12 Z775 12),(R Z5470 u91 91),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1712,(R (R Z5849 u112 112) u117 117),Z1712,Z1712⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6854 u116 116),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4092 u109 109),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z856 65),(R (R Z5503 u91 91) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1759,Z5976,Z1759,Z1759⟩,⟨Z2671,Z6892,Z2671,Z2671⟩⟩,⟨⟨Z295,(R Z4933 u117 117),Z295,Z295⟩,⟨(R Z1075 u117 117),(R Z5592 u96 96),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6248,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u121 Z2962 121),Z7086,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z486,Z5196,Z486,Z486⟩,⟨(R (R Z1310 u30 30) u58 58),Z5661,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6528 u116 116),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3382,Z7400,Z3382,Z3382⟩⟩,⟨⟨Z679,Z5380,Z679,Z679⟩,⟨Z1495,(R Z5773 u112 112),Z1495,Z1495⟩,⟨(R u126 Z2394 126),Z6753,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3675,Z7706,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4316 u91 91),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z914 u84 84),(R Z5519 u96 96),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u99 (R Z1815 u67 67) 99),Z6030,(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6919,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z332 71),Z4968,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1127 u118 118),(R Z5608 u96 96),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u7 Z1993 7),Z6320,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3071,Z7158,Z3071,Z3071⟩⟩,⟨⟨(R u12 Z548 12),(R Z5235 u96 96),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1338,(R Z5691 u112 112),Z1338,Z1338⟩,⟨Z2212,(R Z6596 u116 116),Z2212,Z2212⟩,⟨Z3445,Z7453,Z3445,Z3445⟩⟩,⟨⟨Z703,(R Z5425 u91 91),Z703,Z703⟩,⟨Z1569,Z5809,Z1569,Z1569⟩,⟨(R (R Z2450 u109 109) u112 112),Z6790,(R (R Z2450 u109 109) u112 112),(R (R Z2450 u109 109) u112 112)⟩,⟨Z3733,(R Z7794 u116 116),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z141,(R Z4408 u117 117),Z141,Z141⟩,⟨(R u20 Z975 20),Z5549,(R u20 Z975 20),(R u20 Z975 20)⟩,⟨(R u99 Z1846 99),Z6100,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨Z2868,(R Z6990 u116 116),Z2868,Z2868⟩⟩,⟨⟨(R u71 Z364 71),(R Z4990 u96 96),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1165 71),(R Z5624 u96 96),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2044,Z6392,Z2044,Z2044⟩,⟨(R u64 Z3219 64),Z7221,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R u12 Z564 12),Z5284,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u20 Z1396 20),Z5723,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2247,Z6692,Z2247,Z2247⟩,⟨Z3521,Z7525,Z3521,Z3521⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z5441 u91 91) u96 96),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1627 u30 30),(R Z5837 u109 109),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u121 Z2535 121),Z6817,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3789⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4528 u112 112),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u20 Z992 20),Z5575,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1888,Z6180,Z1888,Z1888⟩,⟨(R (R Z2928 u118 118) u128 128),Z7054,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z5032 u109 109) u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5640 u96 96),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R Z2081 u112 112),Z6456,(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨(R u64 (R u62 Z3278 62) 64),Z7267,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨Z628,(R Z5340 u96 96),Z628,Z628⟩,⟨(R (R (R Z1442 u84 84) u91 91) u96 96),Z5744,(R (R (R Z1442 u84 84) u91 91) u96 96),(R (R (R Z1442 u84 84) u91 91) u96 96)⟩,⟨Z2271,Z6732,Z2271,Z2271⟩,⟨Z3591,Z7594,Z3591,Z3591⟩⟩,⟨⟨(R (R Z806 u76 76) u112 112),(R Z5476 u91 91),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨Z1729,Z5854,Z1729,Z1729⟩,⟨(R Z2611 u118 118),(R Z6861 u116 116),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4120,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 Z879 20),(R Z5507 u91 91),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1763,Z5990,Z1763,Z1763⟩,⟨(R u20 Z2676 20),Z6897,(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4945 u112 112),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1082,(R Z5596 u96 96),Z1082,Z1082⟩,⟨Z1965,Z6272,Z1965,Z1965⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7105 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z490 u76 76),(R Z5210 u91 91),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5673 u112 112),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2166,Z6538,Z2166,Z2166⟩,⟨Z3388,Z7412,Z3388,Z3388⟩⟩,⟨⟨Z685,(R Z5397 u112 112),Z685,Z685⟩,⟨Z1499,(R (R Z5789 u109 109) u112 112),Z1499,Z1499⟩,⟨Z2403,Z6758,Z2403,Z2403⟩,⟨Z3691,Z7738,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4344 u91 91) u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u20 Z919 20),(R Z5528 u117 117),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1829,Z6044,Z1829,Z1829⟩,⟨Z2827,Z6932,Z2827,Z2827⟩⟩,⟨⟨(R u7 Z336 7),Z4977,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1135 7),(R Z5612 u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2012 71),(R Z6344 u116 116),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R Z3118 u116 116) u123 123) u128 128),Z7189,(R (R (R Z3118 u116 116) u123 123) u128 128),(R (R (R Z3118 u116 116) u123 123) u128 128)⟩⟩,⟨⟨(R u12 Z552 12),(R (R Z5240 u96 96) u112 112),(R u12 Z552 12),(R u12 Z552 12)⟩,⟨Z1347,Z5696,Z1347,Z1347⟩,⟨(R u99 Z2220 99),Z6610,(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨Z3454,(R Z7486 u116 116),Z3454,Z3454⟩⟩,⟨⟨(R u7 Z710 7),(R Z5429 u91 91),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1594,(R (R Z5817 u109 109) u112 112),Z1594,Z1594⟩,⟨Z2459,Z6795,Z2459,Z2459⟩,⟨Z3739,(R Z7813 u116 116),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),(R Z4424 u96 96),(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨(R u20 Z979 20),Z5557,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R u99 Z1853 99),Z6114,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R Z2874 u117 117),Z6996,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4995 u112 112),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1172 71),(R (R (R Z5628 u96 96) u109 109) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2054,Z6404,Z2054,Z2054⟩,⟨Z3257,(R Z7225 u116 116),Z3257,Z3257⟩⟩,⟨⟨(R u12 Z570 12),(R (R Z5294 u112 112) u117 117),(R u12 Z570 12),(R u12 Z570 12)⟩,⟨(R u12 Z1400 12),(R Z5729 u109 109),(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨(R u12 Z2251 12),Z6713,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3550,(R Z7544 u116 116),Z3550,Z3550⟩⟩,⟨⟨(R u71 Z748 71),(R Z5452 u91 91),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1692 65),(R Z5841 u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2548 121),Z6836,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3803⟩⟩,⟨⟨⟨Z268,(R Z4596 u112 112),Z268,Z268⟩,⟨Z1023,Z5579,Z1023,Z1023⟩,⟨Z1897,Z6194,Z1897,Z1897⟩,⟨(R u57 Z2940 57),Z7059,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z436,(R Z5037 u112 112),Z436,Z436⟩,⟨(R (R Z1234 u84 84) u96 96),(R Z5644 u96 96),(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨(R u57 Z2089 57),Z6476,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3321,(R Z7285 u116 116),Z3321,Z3321⟩⟩,⟨⟨(R Z649 u109 109),(R (R Z5344 u96 96) u109 109),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),(R Z5754 u112 112),(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨(R (R Z2290 u76 76) u112 112),Z6737,(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,⟨Z3609,(R Z7603 u116 116),Z3609,Z3609⟩⟩,⟨⟨(R (R (R Z810 u76 76) u96 96) u112 112),(R (R Z5483 u91 91) u109 109),(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨Z1743,Z5861,Z1743,Z1743⟩,⟨(R Z2634 u35 35),(R Z6876 u116 116),(R Z2634 u35 35),(R Z2634 u35 35)⟩,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4060,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z843 65),(R (R Z5492 u91 91) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1752,(R Z5871 u117 117),Z1752,Z1752⟩,⟨(R u99 Z2655 99),Z6885,(R u99 Z2655 99),(R u99 Z2655 99)⟩⟩,⟨⟨Z287,(R Z4652 u112 112),Z287,Z287⟩,⟨Z1049,Z5585,Z1049,Z1049⟩,⟨Z1924,Z6220,Z1924,Z1924⟩,⟨(R u121 Z2950 121),Z7072,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z459,(R Z5043 u117 117),Z459,Z459⟩,⟨(R u121 Z1268 121),(R (R Z5649 u96 96) u117 117),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2123 121),Z6494,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3333,Z7295,Z3333,Z3333⟩⟩,⟨⟨Z654,(R Z5350 u96 96),Z654,Z654⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5765 u109 109),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2313,Z6743,Z2313,Z2313⟩,⟨Z3619,Z7634,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z35,Z4244,Z35,Z35⟩,⟨Z907,(R Z5512 u96 96),Z907,Z907⟩,⟨(R u99 Z1799 99),Z6008,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u20 Z2682 20),Z6904,(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4955 u91 91),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1108,(R (R Z5601 u96 96) u112 112),Z1108,Z1108⟩,⟨(R Z1975 u118 118),Z6296,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u57 Z3022 57),Z7134,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z519,Z5223,Z519,Z519⟩,⟨Z1322,(R (R Z5683 u109 109) u117 117),Z1322,Z1322⟩,⟨Z2185,(R Z6562 u116 116),Z2185,Z2185⟩,⟨Z3430,Z7435,Z3430,Z3430⟩⟩,⟨⟨Z692,(R (R Z5418 u91 91) u96 96),Z692,Z692⟩,⟨(R u126 Z1545 126),(R Z5796 u112 112),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2425,(R Z6777 u116 116),Z2425,Z2425⟩,⟨Z3710,Z7754,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4367 u91 91),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R Z967 u67 67) u84 84) u91 91),(R Z5538 u117 117),(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,⟨Z1834,Z6060,Z1834,Z1834⟩,⟨Z2849,Z6940,Z2849,Z2849⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4983 u96 96) u109 109),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1145 7),(R (R Z5617 u96 96) u109 109),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u99 (R u71 Z2021 71) 99),Z6362,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u126 Z3198 126),(R Z7200 u116 116),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u12 Z557 12),Z5249,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1362,Z5707,Z1362,Z1362⟩,⟨(R u99 Z2233 99),Z6660,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z3501,Z7500,Z3501,Z3501⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5434 u91 91) u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1603 u96 96),(R (R Z5822 u109 109) u112 112),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u64 Z2464 64),Z6805,(R u64 Z2464 64),(R u64 Z2464 64)⟩,Z3776⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4456 u96 96) u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u20 Z984 20),(R Z5565 u109 109),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R Z1870 u116 116),Z6136,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨Z2885,Z7042,Z2885,Z2885⟩⟩,⟨⟨(R u1 Z392 1),(R Z5008 u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1184,(R (R Z5633 u96 96) u112 112),Z1184,Z1184⟩,⟨Z2062,Z6428,Z2062,Z2062⟩,⟨(R u64 (R u62 Z3265 62) 64),Z7253,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨Z609,(R Z5308 u117 117),Z609,Z609⟩,⟨(R u12 Z1406 12),(R (R Z5734 u112 112) u117 117),(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨Z2256,Z6719,Z2256,Z2256⟩,⟨Z3569,Z7585,Z3569,Z3569⟩⟩,⟨⟨(R u12 Z770 12),(R Z5462 u91 91),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z5846 u112 112),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6846 u116 116),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4076,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z851 65),(R (R Z5499 u91 91) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1756,Z5964,Z1756,Z1756⟩,⟨Z2668,Z6889,Z2668,Z2668⟩⟩,⟨⟨Z292,Z4925,Z292,Z292⟩,⟨(R Z1072 u117 117),(R Z5589 u96 96),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1937,Z6236,Z1937,Z1937⟩,⟨(R u121 Z2959 121),(R Z7080 u116 116),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z483,(R Z5052 u117 117),Z483,Z483⟩,⟨(R u121 Z1280 121),(R Z5656 u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2151,Z6516,Z2151,Z2151⟩,⟨Z3373,Z7339,Z3373,Z3373⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5367,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1485,(R (R Z5770 u112 112) u117 117),Z1485,Z1485⟩,⟨(R (R Z2320 u46 46) u61 61),Z6749,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3658,Z7693,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4288 u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z911 u84 84),(R Z5516 u96 96),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u99 Z1808 99),(R Z6022 u116 116),(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨Z2687,(R Z6915 u116 116),Z2687,Z2687⟩⟩,⟨⟨(R u71 Z326 71),(R Z4964 u91 91),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1124 u118 118),(R Z5605 u96 96),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u7 Z1986 7),Z6310,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3032 57),(R Z7143 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u91 91),(R Z5231 u117 117),(R (R (R Z544 u67 67) u76 76) u91 91),(R (R (R Z544 u67 67) u76 76) u91 91)⟩,⟨Z1331,(R Z5688 u112 112),Z1331,Z1331⟩,⟨Z2189,Z6584,Z2189,Z2189⟩,⟨Z3439,Z7448,Z3439,Z3439⟩⟩,⟨⟨Z700,(R Z5422 u91 91),Z700,Z700⟩,⟨Z1557,(R Z5800 u112 112),Z1557,Z1557⟩,⟨Z2446,Z6783,Z2446,Z2446⟩,⟨Z3716,(R Z7768 u116 116),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4392 u109 109),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u20 Z972 20),(R Z5543 u109 109),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1838,Z6084,Z1838,Z1838⟩,⟨Z2858,(R Z6969 u116 116),Z2858,Z2858⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4987 u96 96) u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1158 71),(R (R Z5621 u96 96) u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2031,Z6382,Z2031,Z2031⟩,⟨(R u126 Z3209 126),Z7216,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u12 Z561 12),(R Z5270 u112 112),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1366,(R Z5718 u112 112),Z1366,Z1366⟩,⟨Z2244,Z6680,Z2244,Z2244⟩,⟨Z3512,(R Z7520 u116 116),Z3512,Z3512⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z5438 u91 91) u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1614,(R (R Z5832 u109 109) u117 117),Z1614,Z1614⟩,⟨(R u57 Z2509 57),Z6812,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3783⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4488 u112 112),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u20 Z988 20),(R Z5569 u112 112),(R u20 Z988 20),(R u20 Z988 20)⟩,⟨Z1877,Z6168,Z1877,Z1877⟩,⟨Z2914,Z7049,Z2914,Z2914⟩⟩,⟨⟨(R u65 Z421 65),(R Z5022 u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1206,(R (R Z5637 u96 96) u112 112),Z1206,Z1206⟩,⟨Z2075,(R Z6444 u116 116),Z2075,Z2075⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7262,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨Z623,(R Z5327 u96 96),Z623,Z623⟩,⟨(R u20 (R u12 Z1411 12) 20),Z5738,(R u20 (R u12 Z1411 12) 20),(R u20 (R u12 Z1411 12) 20)⟩,⟨(R u12 Z2261 12),Z6726,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3577,Z7591,Z3577,Z3577⟩⟩,⟨⟨(R u12 Z777 12),(R Z5471 u91 91),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1723,(R Z5850 u112 112),Z1723,Z1723⟩,⟨Z2596,Z6857,Z2596,Z2596⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4096 u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z864,(R (R Z5504 u91 91) u117 117),Z864,Z864⟩,⟨Z1760,Z5980,Z1760,Z1760⟩,⟨Z2672,Z6893,Z2672,Z2672⟩⟩,⟨⟨Z296,Z4935,Z296,Z296⟩,⟨Z1076,(R Z5593 u96 96),Z1076,Z1076⟩,⟨Z1954,Z6252,Z1954,Z1954⟩,⟨(R u121 Z2963 121),Z7096,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z487 u76 76),Z5206,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5665 u112 112),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6532,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3384,Z7401,Z3384,Z3384⟩⟩,⟨⟨Z680,Z5388,Z680,Z680⟩,⟨Z1496,Z5777,Z1496,Z1496⟩,⟨(R (R Z2396 u109 109) u112 112),Z6754,(R (R Z2396 u109 109) u112 112),(R (R Z2396 u109 109) u112 112)⟩,⟨Z3677,(R Z7732 u116 116),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4320 u91 91) u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z915,(R Z5520 u96 96),Z915,Z915⟩,⟨(R u99 (R Z1816 u67 67) 99),Z6032,(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6920,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z4971 u109 109),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R Z1128 u118 118),(R (R Z5609 u96 96) u109 109),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u7 Z1997 7),Z6328,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u64 Z3088 64),(R Z7170 u116 116),(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨(R u12 Z549 12),(R Z5236 u96 96),(R u12 Z549 12),(R u12 Z549 12)⟩,⟨Z1339,(R Z5692 u112 112),Z1339,Z1339⟩,⟨(R Z2213 u35 35),Z6598,(R Z2213 u35 35),(R Z2213 u35 35)⟩,⟨Z3446,Z7458,Z3446,Z3446⟩⟩,⟨⟨Z704,(R Z5426 u91 91),Z704,Z704⟩,⟨Z1574,(R Z5812 u117 117),Z1574,Z1574⟩,⟨(R (R Z2451 u109 109) u112 112),(R Z6791 u116 116),(R (R Z2451 u109 109) u112 112),(R (R Z2451 u109 109) u112 112)⟩,⟨Z3735,(R Z7806 u116 116),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),Z4412,(R u20 (R u12 Z158 12) 20),(R u20 (R u12 Z158 12) 20)⟩,⟨(R u20 Z976 20),Z5550,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u99 Z1848 99),Z6104,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2869,Z6992,Z2869,Z2869⟩⟩,⟨⟨(R u71 Z365 71),Z4991,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1167 71),(R (R (R Z5625 u96 96) u109 109) u112 112),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2047,(R Z6394 u116 116),Z2047,Z2047⟩,⟨(R u64 Z3220 64),Z7222,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u12 Z565 12),(R (R Z5285 u109 109) u112 112),(R u12 Z565 12),(R u12 Z565 12)⟩,⟨(R u12 Z1397 12),Z5724,(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨Z2248,(R Z6704 u116 116),Z2248,Z2248⟩,⟨Z3522,(R Z7529 u116 116),Z3522,Z3522⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5442 u91 91) u96 96),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1659,(R Z5838 u112 112),Z1659,Z1659⟩,⟨(R u121 Z2541 121),Z6818,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3792⟩⟩,⟨⟨⟨Z247,Z4556,Z247,Z247⟩,⟨(R u20 Z994 20),Z5576,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1893,Z6184,Z1893,Z1893⟩,⟨(R (R Z2929 u116 116) u128 128),Z7055,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z428 65),(R Z5034 u109 109),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1230 u84 84) u96 96),(R Z5641 u96 96),(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨(R Z2082 u112 112),Z6460,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u64 (R u62 Z3279 62) 64),(R Z7270 u116 116),(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨Z631,(R Z5341 u96 96),Z631,Z631⟩,⟨(R (R (R Z1443 u76 76) u91 91) u96 96),Z5745,(R (R (R Z1443 u76 76) u91 91) u96 96),(R (R (R Z1443 u76 76) u91 91) u96 96)⟩,⟨Z2276,Z6733,Z2276,Z2276⟩,⟨Z3594,(R Z7595 u116 116),Z3594,Z3594⟩⟩,⟨⟨(R (R (R Z807 u76 76) u96 96) u112 112),(R Z5479 u91 91),(R (R (R Z807 u76 76) u96 96) u112 112),(R (R (R Z807 u76 76) u96 96) u112 112)⟩,⟨Z1738,Z5855,Z1738,Z1738⟩,⟨(R (R Z2612 u116 116) u118 118),Z6869,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4197,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z882,(R Z5508 u91 91),Z882,Z882⟩,⟨Z1764,Z5992,Z1764,Z1764⟩,⟨Z2677,Z6898,Z2677,Z2677⟩⟩,⟨⟨(R u7 Z316 7),Z4950,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1088,(R Z5597 u96 96),Z1088,Z1088⟩,⟨Z1968,Z6276,Z1968,Z1968⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7107,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z491,(R (R Z5214 u91 91) u109 109),Z491,Z491⟩,⟨Z1315,Z5674,Z1315,Z1315⟩,⟨Z2175,Z6548,Z2175,Z2175⟩,⟨Z3390,Z7413,Z3390,Z3390⟩⟩,⟨⟨Z687,(R (R Z5399 u112 112) u117 117),Z687,Z687⟩,⟨(R u126 Z1533 126),(R Z5790 u109 109),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2404,Z6759,Z2404,Z2404⟩,⟨Z3692,(R Z7739 u116 116),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4348 u91 91),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u20 Z926 20),Z5531,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1830,Z6046,Z1830,Z1830⟩,⟨Z2830,Z6933,Z2830,Z2830⟩⟩,⟨⟨(R u7 Z337 7),Z4978,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1137 7),(R (R Z5613 u96 96) u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2013 71),Z6348,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R Z3119 u116 116) u123 123) u128 128),Z7191,(R (R (R Z3119 u116 116) u123 123) u128 128),(R (R (R Z3119 u116 116) u123 123) u128 128)⟩⟩,⟨⟨(R u12 Z553 12),(R Z5242 u96 96),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1349,Z5700,Z1349,Z1349⟩,⟨Z2222,Z6620,Z2222,Z2222⟩,⟨Z3456,Z7490,Z3456,Z3456⟩⟩,⟨⟨(R u7 Z713 7),(R Z5430 u91 91),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1595,(R (R Z5818 u109 109) u112 112),Z1595,Z1595⟩,⟨(R u64 Z2460 64),Z6796,(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3754,(R Z7844 u116 116),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),(R Z4432 u96 96),(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,⟨(R u20 Z980 20),Z5558,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1855,Z6120,Z1855,Z1855⟩,⟨(R Z2875 u117 117),(R Z6999 u116 116),(R Z2875 u117 117),(R Z2875 u117 117)⟩⟩,⟨⟨(R u71 Z369 71),Z4996,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1174 71),(R (R Z5629 u96 96) u109 109),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2055,Z6408,Z2055,Z2055⟩,⟨(R (R Z3258 u123 123) u128 128),Z7242,(R (R Z3258 u123 123) u128 128),(R (R Z3258 u123 123) u128 128)⟩⟩,⟨⟨(R u12 Z571 12),(R Z5295 u112 112),(R u12 Z571 12),(R u12 Z571 12)⟩,⟨(R u20 (R u12 Z1402 12) 20),(R Z5730 u109 109),(R u20 (R u12 Z1402 12) 20),(R u20 (R u12 Z1402 12) 20)⟩,⟨(R u12 Z2252 12),Z6715,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3563,(R Z7566 u116 116),Z3563,Z3563⟩⟩,⟨⟨(R u71 Z749 71),(R Z5453 u91 91),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1694 65),(R Z5842 u112 112),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2556 u117 117),(R Z6837 u116 116),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3805⟩⟩,⟨⟨⟨Z269,Z4612,Z269,Z269⟩,⟨Z1032,Z5580,Z1032,Z1032⟩,⟨(R Z1919 u109 109),Z6196,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u57 Z2941 57),Z7068,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z440,(R (R Z5038 u112 112) u117 117),Z440,Z440⟩,⟨Z1235,(R Z5645 u96 96),Z1235,Z1235⟩,⟨(R u57 Z2095 57),Z6480,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3323,(R Z7288 u116 116),Z3323,Z3323⟩⟩,⟨⟨(R Z650 u109 109),(R (R Z5345 u96 96) u112 112),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1447,Z5758,Z1447,Z1447⟩,⟨(R (R Z2291 u76 76) u112 112),Z6738,(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨Z3610,(R Z7610 u116 116),Z3610,Z3610⟩⟩,⟨⟨Z811,(R (R Z5487 u91 91) u109 109),Z811,Z811⟩,⟨Z1744,(R Z5864 u117 117),Z1744,Z1744⟩,⟨Z2635,(R Z6879 u116 116),Z2635,Z2635⟩,Z3866⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30548 ok30548)
