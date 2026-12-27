import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s28937 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1035947767908483083) (lf 57349) (lf 57349)) (node (lf 1035927981531652230) (lf 918828889500385324) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 99740291233317385788735498) (lf 828737105609293832) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 134155586912434) (lf 7453367404769078444074) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 1155211) (lf 123157382692916) (lf 1155211) (lf 1155211)) (node (lf 1433771) (lf 8043699252721969889338) (lf 1433771) (lf 1433771)) (node (lf 15101206733) (lf 7453313345080875483148) (lf 15101206733) (lf 15101206733)) (lf 3195163)) (node (node (lf 1812111379) (lf 128658162139236) (lf 1812111379) (lf 1812111379)) (node (lf 12416639127) (lf 1008922872280514644) (lf 12416639127) (lf 12416639127)) (node (lf 136904298930391) (lf 972891874627551252) (lf 136904298930391) (lf 136904298930391)) (lf 3162443)) (node (node (lf 10625612834976808796176) (lf 1008900880973791272) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 14161600707) (lf 7231754255613330292744) (lf 14161600707) (lf 14161600707)) (node (lf 8634112179769926238370) (lf 7969732118148251156512) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3383707))) (node (node (node (lf 1597573) (lf 10469310492) (lf 1597573) (lf 1597573)) (node (lf 58827831877675) (lf 6863008549512073887796) (lf 58827831877675) (lf 58827831877675)) (node (lf 42336231399437) (lf 792710503452540940) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007277) (lf 7453376419664914595896) (lf 2007277) (lf 2007277))) (node (node (lf 6346382602072256233604) (lf 136351656640566) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 105564995961004) (lf 981886980865081402) (lf 105564995961004) (lf 105564995961004)) (node (lf 14698602707) (lf 828746997589819412) (lf 14698602707) (lf 14698602707)) (lf 3260711)) (node (node (lf 47832447049751) (lf 1116978477548240924) (lf 47832447049751) (lf 47832447049751)) (node (lf 66524816023593) (lf 1026938370301657174) (lf 66524816023593) (lf 66524816023593)) (node (lf 14698569931) (lf 7453232285785140805654) (lf 14698569931) (lf 14698569931)) (lf 3359063)) (node (node (lf 2885984291) (lf 102262098051112) (lf 2885984291) (lf 2885984291)) (node (lf 15369609413) (lf 6051207670890045292552) (lf 15369609413) (lf 15369609413)) (node (lf 15504007335) (lf 7305658340891777351716) (lf 15504007335) (lf 15504007335)) (lf 14630871130))) (node (node (node (lf 1409392645) (lf 12214255656) (lf 1409392645) (lf 1409392645)) (node (lf 1417261) (lf 1026919678603984948) (lf 1417261) (lf 1417261)) (node (lf 121509793800333) (lf 6789095450437302304780) (lf 121509793800333) (lf 121509793800333)) (lf 3350935)) (node (node (lf 1433745) (lf 128655746220096) (lf 1433745) (lf 1433745)) (node (lf 12550824099) (lf 8043744292016778559552) (lf 12550824099) (lf 12550824099)) (node (lf 1098999269854716114) (lf 765702099425329172) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 3211569)) (node (node (lf 50031738707987) (lf 8264961085922410414108) (lf 50031738707987) (lf 50031738707987)) (node (lf 12550824091) (lf 1035951067114553440) (lf 12550824091) (lf 12550824091)) (node (lf 1843419) (lf 7231844337501482516506) (lf 1843419) (lf 1843419)) (lf 3457381)) (node (node (lf 29140078370853) (lf 1008923970718318632) (lf 29140078370853) (lf 29140078370853)) (node (lf 98531217821735768159698950) (lf 7674539163777948139528) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 129758144512170) (lf 7969876235535350530084) (lf 129758144512170) (lf 129758144512170)) (lf 85771236016156))) (node (node (node (lf 581639) (lf 112161729380396) (lf 581639) (lf 581639)) (node (lf 792728653582860428) (lf 9150539923744552026166) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14027448519) (lf 7231862344203410636812) (lf 14027448519) (lf 14027448519)) (lf 3211535)) (node (node (lf 3288604689) (lf 123159664394326) (lf 3288604689) (lf 3288604689)) (node (lf 134152768102564) (lf 981896876469731404) (lf 134152768102564) (lf 134152768102564)) (node (lf 14430036119) (lf 828755793682972692) (lf 14430036119) (lf 14430036119)) (lf 3440955)) (node (node (lf 18143888187405) (lf 8486457122796149047324) (lf 18143888187405) (lf 18143888187405)) (node (lf 4362543153) (lf 134703730999316) (lf 4362543153) (lf 4362543153)) (node (lf 1013430876934635680) (lf 6789167515727921758234) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3359091)) (node (node (lf 1026915284114751620) (lf 810742498443296812) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1630345) (lf 7231871349203642138632) (lf 1630345) (lf 1630345)) (node (lf 13503516619794991923246) (lf 7453313359374526644262) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 1035927976698888203)))) (node (node (node (node (lf 548869) (lf 123152819290119) (lf 548869) (lf 548869)) (node (lf 22542605918217) (lf 9150539918246993887276) (lf 22542605918217) (lf 22542605918217)) (node (lf 120410282221763) (lf 7674737322161552801800) (lf 120410282221763) (lf 120410282221763)) (node (lf 2007221) (lf 909820590599782442) (lf 2007221) (lf 2007221))) (node (node (lf 1155085) (lf 12080513076) (lf 1155085) (lf 1155085)) (node (lf 35737416605737) (lf 9150503897146556252218) (lf 35737416605737) (lf 35737416605737)) (node (lf 1008921229322190992) (lf 7453376395475658784780) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3440925)) (node (node (lf 12013723795) (lf 15435956326) (lf 12013723795) (lf 12013723795)) (node (lf 12282290327) (lf 1035944470044786772) (lf 12282290327) (lf 12282290327)) (node (lf 16711885013) (lf 7453178242589612261398) (lf 16711885013) (lf 16711885013)) (lf 3490125)) (node (node (lf 10625756967207516209168) (lf 98963563118632) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 8338874188302428700867) (lf 675614712372822024) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 195719848542244) (lf 7674593220167616217120) (lf 195719848542244) (lf 195719848542244)) (lf 12080701492))) (node (node (node (lf 1204363) (lf 105563585773596) (lf 1204363) (lf 1204363)) (node (lf 90068884532267569981440010) (lf 837768494254080052) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1495239061920055308) (lf 909804095509004300) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 991329) (lf 936849884945449016) (lf 991329) (lf 991329))) (node (node (lf 7527046286980775231620) (lf 123157785346106) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1466419) (lf 8486529196882861523002) (lf 1466419) (lf 1466419)) (node (lf 14698569875) (lf 936833390257324052) (lf 14698569875) (lf 14698569875)) (lf 3457321)) (node (node (lf 10256777044239291965446) (lf 8412490002516081475612) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 136902151184565) (lf 1053959968065929302) (lf 136902151184565) (lf 136902151184565)) (node (lf 990912328639266970) (lf 7305703369191469744150) (lf 990912328639266970) (lf 990912328639266970)) (lf 3342681)) (node (node (lf 11476967587) (lf 1035933474257109032) (lf 11476967587) (lf 11476967587)) (node (lf 15369543813) (lf 6789077433839769534472) (lf 15369543813) (lf 15369543813)) (node (lf 1892581) (lf 7231889378995314442276) (lf 1892581) (lf 1892581)) (lf 15301959780))) (node (node (node (lf 4630683653) (lf 14227767336) (lf 4630683653) (lf 4630683653)) (node (lf 26941055082509) (lf 7822257256844736544822) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707800064226900869260) (lf 7674539165976971395084) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 3211529)) (node (node (lf 1433735) (lf 125358016593996) (lf 1433735) (lf 1433735)) (node (lf 31339638579221) (lf 1008911877164236864) (lf 31339638579221) (lf 31339638579221)) (node (lf 1761367) (lf 891802890870751252) (lf 1761367) (lf 1761367)) (lf 3391797)) (node (node (lf 85232590957989897410068490) (lf 9150404801462079504412) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953542839) (lf 1117015860944175200) (lf 12953542839) (lf 12953542839)) (node (lf 1794255) (lf 7969714100451206758426) (lf 1794255) (lf 1794255)) (lf 3408231)) (node (node (lf 55528894341157) (lf 1026943867054456872) (lf 55528894341157) (lf 55528894341157)) (node (lf 14430101703) (lf 7453205256490795139080) (lf 14430101703) (lf 14430101703)) (node (lf 15906726117) (lf 7969930278730879074340) (lf 15906726117) (lf 15906726117)) (lf 112159514787880))) (node (node (node (lf 1630343) (lf 123156845821996) (lf 1630343) (lf 1630343)) (node (lf 1062946280693858444) (lf 9150548930943806783542) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1695943) (lf 6272640659568023879692) (lf 1695943) (lf 1695943)) (lf 3326223)) (node (node (lf 10805715085) (lf 14362214486) (lf 10805715085) (lf 10805715085)) (node (lf 65424767508503) (lf 9150593979034708475980) (lf 65424767508503) (lf 65424767508503)) (node (lf 66526426882133) (lf 936845484885409812) (lf 66526426882133) (lf 66526426882133)) (lf 3350935)) (node (node (lf 121506840682637) (lf 963856089681149980) (lf 121506840682637) (lf 121506840682637)) (node (lf 12953460897) (lf 1103492970386636836) (lf 12953460897) (lf 12953460897)) (node (lf 7181492323) (lf 7453313352777456877594) (lf 7181492323) (lf 7181492323)) (lf 3506547)) (node (node (lf 1368103) (lf 8264961094718503436332) (lf 1368103) (lf 1368103)) (node (lf 1777861) (lf 7969741112153366380552) (lf 1777861) (lf 1777861)) (node (lf 974947) (lf 7674728331454972461094) (lf 974947) (lf 974947)) (lf 1053944576715079738)))) (node (node (node (node (lf 286739) (lf 125353654616164) (lf 286739) (lf 286739)) (node (lf 31339370061861) (lf 9150566939844758159404) (lf 31339370061861) (lf 31339370061861)) (node (lf 8043708269824413548682) (lf 7969930263337716285448) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7986798679) (lf 7453367408067613327408) (lf 7986798679) (lf 7986798679))) (node (node (lf 81000834017446539126980612) (lf 112162400469046) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 62126769446953) (lf 8486457139288823463994) (lf 62126769446953) (lf 62126769446953)) (node (lf 5704933443) (lf 7969930265536739541004) (lf 5704933443) (lf 5704933443)) (lf 3277089)) (node (node (lf 945853788618670227) (lf 16643981424) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 31339772813353) (lf 1117009263874408532) (lf 31339772813353) (lf 31339772813353)) (node (lf 190221619183690) (lf 6493992586751244533782) (lf 190221619183690) (lf 190221619183690)) (lf 3293521)) (node (node (lf 123708011454609) (lf 100063074762792) (lf 123708011454609) (lf 123708011454609)) (node (lf 11953868503918561476612) (lf 747672307484491784) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 15906676901) (lf 7674674284960909033504) (lf 15906676901) (lf 15906676901)) (lf 12483387450))) (node (node (node (lf 1597587) (lf 123155772080156) (lf 1597587) (lf 1597587)) (node (lf 129205167038635) (lf 918833287546896436) (lf 129205167038635) (lf 129205167038635)) (node (lf 130305886871749) (lf 5682272791614206427148) (lf 130305886871749) (lf 130305886871749)) (lf 794689)) (node (node (lf 647185) (lf 136351925076026) (lf 647185) (lf 647185)) (node (lf 3959873587) (lf 8634112156672061128762) (lf 3959873587) (lf 3959873587)) (node (lf 46734814781461) (lf 792721498568917012) (lf 46734814781461) (lf 46734814781461)) (lf 3244331)) (node (node (lf 963870385950048390) (lf 6862999529118679597084) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 136352328261814) (lf 1026940569324912730) (lf 136352328261814) (lf 136352328261814)) (node (lf 14832853149) (lf 7674674279463350894614) (lf 14832853149) (lf 14832853149)) (lf 3473755)) (node (node (lf 12013854883) (lf 112157702848552) (lf 12013854883) (lf 12013854883)) (node (lf 8412670172895966150788) (lf 7674521149379438624776) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925227) (lf 7231916400593078714404) (lf 1925227) (lf 1925227)) (lf 1106032))) (node (node (node (lf 13221568645) (lf 15301640232) (lf 13221568645) (lf 13221568645)) (node (lf 97318390292645) (lf 8486340043499488362550) (lf 97318390292645) (lf 97318390292645)) (node (lf 1695823) (lf 6493974566855176880140) (lf 1695823) (lf 1695823)) (lf 3326217)) (node (node (lf 1187857) (lf 119860995244116) (lf 1187857) (lf 1187857)) (node (lf 1387139475112869908) (lf 1053947873438023744) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 12618104419557713788998) (lf 792724797103849492) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 3522869)) (node (node (lf 837755303000948874) (lf 7527136358968959959068) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 1581231) (lf 1053968764158951526) (lf 1581231) (lf 1581231)) (node (lf 53332287299617) (lf 7453223280784909303834) (lf 53332287299617) (lf 53332287299617)) (lf 3441003)) (node (node (lf 99517413499043) (lf 125351842578472) (lf 99517413499043) (lf 99517413499043)) (node (lf 14027382981) (lf 6789140484234552836104) (lf 14027382981) (lf 14027382981)) (node (lf 15906676909) (lf 6789194543922755797030) (lf 15906676909) (lf 15906676909)) (lf 126453166161960))) (node (node (node (lf 9740061023700435124228) (lf 136350985551916) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 7449485359) (lf 1008906379606097974) (lf 7449485359) (lf 7449485359)) (node (lf 62128917192783) (lf 7969741114352389636108) (lf 62128917192783) (lf 62128917192783)) (lf 3326229)) (node (node (lf 11879456905) (lf 14630649946) (lf 11879456905) (lf 11879456905)) (node (lf 11437512781245968695334) (lf 1053954470507790412) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 1549291054346977364) (lf 936849882931986452) (lf 1549291054346977364) (lf 1549291054346977364)) (lf 3227973)) (node (node (lf 120956816408716) (lf 9150593952646429409308) (lf 120956816408716) (lf 120956816408716)) (node (lf 4765294659) (lf 1103492971191943216) (lf 4765294659) (lf 4765294659)) (node (lf 15772459235) (lf 7674755346455666966554) (lf 15772459235) (lf 15772459235)) (lf 3408249)) (node (node (lf 88858040197222780681601030) (lf 9150404810258172526636) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14564335753) (lf 7231916385199915925512) (lf 14564335753) (lf 14564335753)) (node (lf 811059) (lf 7969903258232626429990) (lf 811059) (lf 811059)) (lf 1116998269764829248)))) (node (node (node (node (lf 1106053) (lf 1117019160754192486) (lf 1106053) (lf 1106053)) (node (lf 10920724719606218145828) (lf 9150593961442522431532) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 8634058124478159274122) (lf 720652908340871180) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8120901689) (lf 909823889134665776) (lf 8120901689) (lf 8120901689))) (node (node (lf 112711552868493) (lf 125356540198966) (lf 112711552868493) (lf 112711552868493)) (node (lf 91882494649641645491159056) (lf 8043744288718243676218) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 14430150867) (lf 909809593067159572) (lf 14430150867) (lf 14430150867)) (lf 3227941)) (node (node (lf 10182981059645083369476) (lf 918820090991149084) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 66524279136297) (lf 9150566962934502342742) (lf 66524279136297) (lf 66524279136297)) (node (lf 1558295504352788506) (lf 6272640665065582018582) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3424597)) (node (node (lf 1008911880453062800) (lf 963872580610506792) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 15369543875) (lf 909801896485748744) (lf 15369543875) (lf 15369543875)) (node (lf 61029808136231) (lf 909815093041643552) (lf 61029808136231) (lf 61029808136231)) (lf 14228185172))) (node (node (node (lf 872488965) (lf 10469900316) (lf 872488965) (lf 872488965)) (node (lf 8633859947400709554314) (lf 8265123228703135580212) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130306155323589) (lf 7674521151578461880332) (lf 130306155323589) (lf 130306155323589)) (lf 3227907)) (node (node (lf 647215) (lf 119859653066816) (lf 647215) (lf 647215)) (node (lf 12148170899) (lf 9150503900445091135552) (lf 12148170899) (lf 12148170899)) (node (lf 1531270608053633044) (lf 909815090625380372) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3440941)) (node (node (lf 32437539397651) (lf 810733702350274588) (lf 32437539397651) (lf 32437539397651)) (node (lf 172627285393450) (lf 9150639022727563657306) (lf 172627285393450) (lf 172627285393450)) (node (lf 14832804045) (lf 6051252716781923729434) (lf 14832804045) (lf 14832804045)) (lf 3514795)) (node (node (lf 1351717) (lf 1053958868151468072) (lf 1351717) (lf 1351717)) (node (lf 56630687948871) (lf 6125012661583527231496) (lf 56630687948871) (lf 56630687948871)) (node (lf 1630361895557480490) (lf 7969786163542802956324) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 85771235426332))) (node (node (node (lf 882795696314450053) (lf 16643981352) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 97318390243469) (lf 9150449851752004452406) (lf 97318390243469) (lf 97318390243469)) (node (lf 5302214727) (lf 7453205258689818394636) (lf 5302214727) (lf 5302214727)) (lf 3260685)) (node (node (lf 5435957261) (lf 128657088397396) (lf 5435957261) (lf 5435957261)) (node (lf 101716973740197) (lf 9150539935839179931724) (lf 101716973740197) (lf 101716973740197)) (node (lf 14564384919) (lf 909818389160312852) (lf 14564384919) (lf 14564384919)) (lf 3473719)) (node (node (lf 1286173) (lf 918820093407363100) (lf 1286173) (lf 1286173)) (node (lf 1499311) (lf 1103492968507588616) (lf 1499311) (lf 1499311)) (node (lf 15101304993) (lf 7231871359099246788634) (lf 15101304993) (lf 15101304993)) (lf 3285391)) (node (node (lf 125906229502117) (lf 1117021358502264872) (lf 125906229502117) (lf 125906229502117)) (node (lf 1712327) (lf 7674584199774221926408) (lf 1712327) (lf 1712327)) (node (lf 62129856897103) (lf 7674638259462424887334) (lf 62129856897103) (lf 62129856897103)) (lf 94567329038380))) (node (node (node (lf 106507) (lf 112162266251316) (lf 106507) (lf 106507)) (node (lf 11879702699) (lf 9150620988537844842550) (lf 11879702699) (lf 11879702699)) (node (lf 12396716473473078771728) (lf 7453277316283856453644) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 3277079)) (node (node (lf 14027202705) (lf 128657893703776) (lf 14027202705) (lf 14027202705)) (node (lf 11437512780695877238806) (lf 9150548947436481200212) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 123709622509781) (lf 936856480001851412) (lf 123709622509781) (lf 123709622509781)) (lf 3227975)) (node (node (lf 2080595991) (lf 9150638988642703196188) (lf 2080595991) (lf 2080595991)) (node (lf 13624713411) (lf 5682227753418909384712) (lf 13624713411) (lf 13624713411)) (node (lf 15504007363) (lf 6125057710773940551712) (lf 15504007363) (lf 15504007363)) (lf 3539321)) (node (node (lf 100617059360931) (lf 8633913990591875072044) (lf 100617059360931) (lf 100617059360931)) (node (lf 1663051) (lf 7969786148149640167432) (lf 1663051) (lf 1663051)) (node (lf 2007219) (lf 6789194546121779052586) (lf 2007219) (lf 2007219)) (lf 116557561593940))))) (node (node (node (node (node (lf 90117) (lf 119856096477274) (lf 90117) (lf 90117)) (node (lf 8486322024707295297670) (lf 9150503889449974857772) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 113813212455107) (lf 7453367386077380771848) (lf 113813212455107) (lf 113813212455107)) (node (lf 2040053) (lf 7453376411968333201450) (lf 2040053) (lf 2040053))) (node (node (lf 1269899) (lf 125356405981236) (lf 1269899) (lf 1269899)) (node (lf 1433767) (lf 8486421110491804434490) (lf 1433767) (lf 1433767)) (node (lf 14027432081) (lf 7674674273965792755724) (lf 14027432081) (lf 14027432081)) (lf 3244315)) (node (node (lf 3422724115) (lf 15301738596) (lf 3422724115) (lf 3422724115)) (node (lf 12282388647) (lf 9150593983432754987092) (lf 12282388647) (lf 12282388647)) (node (lf 16711885015) (lf 6125012669280108625942) (lf 16711885015) (lf 16711885015)) (lf 3195211)) (node (node (lf 10625756950164884652048) (lf 94565516541992) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 15235342531) (lf 7453115184498247565320) (lf 15235342531) (lf 15235342531)) (node (lf 1876069) (lf 6494001599448057430048) (lf 1876069) (lf 1876069)) (lf 10470121500))) (node (node (node (lf 1204359) (lf 94568469331996) (lf 1204359) (lf 1204359)) (node (lf 90067113590792198824411146) (lf 7896026217641687826484) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535388872717) (lf 828739301008375820) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941725) (lf 7674737348549831868472) (lf 1941725) (lf 1941725))) (node (node (lf 7526974222789667537028) (lf 105565599039546) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 97318457409680) (lf 9150566947541339553850) (lf 97318457409680) (lf 97318457409680)) (node (lf 14430134467) (lf 882790193923571732) (lf 14430134467) (lf 14430134467)) (lf 3309863)) (node (node (lf 10256632915856606773254) (lf 6641602571436743295004) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 106115288719541) (lf 9150611998930776129622) (lf 106115288719541) (lf 106115288719541)) (node (lf 14698569883) (lf 7674593214670058078230) (lf 14698569883) (lf 14698569883)) (lf 3178841)) (node (node (lf 2886000675) (lf 1116994970222805032) (lf 2886000675) (lf 2886000675)) (node (lf 13758931077) (lf 6124994647185017716744) (lf 13758931077) (lf 13758931077)) (node (lf 15503777959) (lf 7453232293481722200100) (lf 15503777959) (lf 15503777959)) (lf 15033491552))) (node (node (node (lf 2483134469) (lf 12482723880) (lf 2483134469) (lf 2483134469)) (node (lf 26941055131685) (lf 9150639001836842729524) (lf 26941055131685) (lf 26941055131685)) (node (lf 130305886822541) (lf 7231817308207136849932) (lf 130305886822541) (lf 130305886822541)) (lf 3547567)) (node (node (lf 1695889) (lf 12885819456) (lf 1695889) (lf 1695889)) (node (lf 12550824083) (lf 963875880890449984) (lf 12550824083) (lf 12550824083)) (node (lf 1098997070630109380) (lf 792723697592205332) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3244337)) (node (node (lf 85231410240267290920763402) (lf 8412535038512355262492) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12550758555) (lf 9150621011627589025888) (lf 12550758555) (lf 12550758555)) (node (lf 1843415) (lf 7305631313796454940698) (lf 1843415) (lf 1843415)) (lf 3506533)) (node (node (lf 55528357437477) (lf 117655261069352) (lf 55528357437477) (lf 55528357437477)) (node (lf 13893165251) (lf 6051252706886319079432) (lf 13893165251) (lf 13893165251)) (node (lf 129758144315562) (lf 7674737337554715590692) (lf 129758144315562) (lf 129758144315562)) (lf 1116978478823964700))) (node (node (node (lf 1122439) (lf 116559775957036) (lf 1122439) (lf 1122439)) (node (lf 1062946280693907620) (lf 8043744286519220420662) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1712335) (lf 7453223273088327909388) (lf 1712335) (lf 1712335)) (lf 3244303)) (node (node (lf 5436088337) (lf 125358687682646) (lf 5436088337) (lf 5436088337)) (node (lf 1499191) (lf 9150566957436944203852) (lf 1499191) (lf 1499191)) (node (lf 972895731106496662) (lf 909820588183601172) (lf 972895731106496662) (lf 972895731106496662)) (lf 3473723)) (node (node (lf 1279039888305635348) (lf 954848890426392604) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 4362477601) (lf 1103492969447112726) (lf 4362477601) (lf 4362477601)) (node (lf 1859683) (lf 7453250302382673575962) (lf 1859683) (lf 1859683)) (lf 3391859)) (node (node (lf 1026919682161262724) (lf 7822239236948668891180) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 14564335813) (lf 7305658325498614562824) (lf 14564335813) (lf 14564335813)) (node (lf 7584211025) (lf 7674674288259443916838) (lf 7584211025) (lf 7584211025)) (lf 100064887177270)))) (node (node (node (node (lf 155659) (lf 123152819290123) (lf 155659) (lf 155659)) (node (lf 31339370061863) (lf 963864885774172204) (lf 31339370061863) (lf 31339370061863)) (node (lf 129206375243971) (lf 7674755336560062316552) (lf 129206375243971) (lf 129206375243971)) (node (lf 8121147495) (lf 7453313364872084783152) (lf 8121147495) (lf 8121147495))) (node (node (lf 42334217805837) (lf 136351522422836) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941055115281) (lf 7896161328929044070458) (lf 26941055115281) (lf 26941055115281)) (node (lf 1728595) (lf 7969885229540465754124) (lf 1728595) (lf 1728595)) (lf 3178785)) (node (node (lf 14161207443) (lf 136354877866086) (lf 14161207443) (lf 14161207443)) (node (lf 828762948696850582) (lf 9150621005030519259220) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 16711950553) (lf 6125039690877872898070) (lf 16711950553) (lf 16711950553)) (lf 3178833)) (node (node (lf 106113677893777) (lf 837769590141796392) (lf 106113677893777) (lf 106113677893777)) (node (lf 1613893) (lf 693629111150739464) (lf 1613893) (lf 1613893)) (node (lf 1603336999258325028) (lf 7453250305681208459296) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 12080734260))) (node (node (node (lf 1335435) (lf 112160655638556) (lf 1335435) (lf 1335435)) (node (lf 102816082665643) (lf 8633941016587685855284) (lf 102816082665643) (lf 102816082665643)) (node (lf 114912724082885) (lf 936825693675880460) (lf 114912724082885) (lf 114912724082885)) (node (lf 991297) (lf 972878681964478520) (lf 991297) (lf 991297))) (node (node (lf 139275) (lf 125356808634426) (lf 139275) (lf 139275)) (node (lf 3691421747) (lf 8634103149472806371386) (lf 3691421747) (lf 3691421747)) (node (lf 8043744303020015894674) (lf 972862187813158932) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3522857)) (node (node (lf 118209782145171) (lf 774704905331245084) (lf 118209782145171) (lf 118209782145171)) (node (lf 105565532897460) (lf 1117010363386036310) (lf 105565532897460) (lf 105565532897460)) (node (lf 15101305051) (lf 7453277321781414592534) (lf 15101305051) (lf 15101305051)) (lf 3359067)) (node (node (lf 12013838499) (lf 1053947873035026472) (lf 12013838499) (lf 12013838499)) (node (lf 125908377247941) (lf 7231799291609604079624) (lf 125908377247941) (lf 125908377247941)) (node (lf 2040039) (lf 7453250307880231714852) (lf 2040039) (lf 2040039)) (lf 15436144742))) (node (node (node (lf 4630814725) (lf 14362001448) (lf 4630814725) (lf 4630814725)) (node (lf 1351106279510458404) (lf 7896044233139708969014) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 8707854109071898132620) (lf 7969687071156861091852) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 3227913)) (node (node (lf 1695879) (lf 126457528238156) (lf 1695879) (lf 1695879)) (node (lf 29140480991253) (lf 9150593972437638709312) (lf 29140480991253) (lf 29140480991253)) (node (lf 48934106587159) (lf 909817289648668692) (lf 48934106587159) (lf 48934106587159)) (lf 3424565)) (node (node (lf 102814874558611) (lf 8412553052910864777244) (lf 102814874558611) (lf 102814874558611)) (node (lf 12953542831) (lf 1053967664647323748) (lf 12953542831) (lf 12953542831)) (node (lf 1761487) (lf 6125057707475405668378) (lf 1761487) (lf 1761487)) (lf 3457383)) (node (node (lf 88253503491431971867082756) (lf 1053965465221333032) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15503843527) (lf 7674566185375712411656) (lf 15503843527) (lf 15503843527)) (node (lf 15906726093) (lf 6789167522324991524902) (lf 15906726093) (lf 15906726093)) (lf 117656804573224))) (node (node (node (lf 1122313) (lf 125355869110316) (lf 1122313) (lf 1122313)) (node (lf 1433647) (lf 8412697182392592056374) (lf 1433647) (lf 1433647)) (node (lf 1712209) (lf 6789149493632830849036) (lf 1712209) (lf 1712209)) (lf 3178773)) (node (node (lf 11879456909) (lf 136353804124246) (lf 11879456909) (lf 11879456909)) (node (lf 30239992635415) (lf 1026932872743518284) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526963769431) (lf 972874282441244692) (lf 66526963769431) (lf 66526963769431)) (lf 3547567)) (node (node (lf 87971467575436) (lf 9150548916650155622428) (lf 87971467575436) (lf 87971467575436)) (node (lf 106115288670369) (lf 1103483074916057126) (lf 106115288670369) (lf 106115288670369)) (node (lf 6913024067) (lf 7969822186842263846938) (lf 6913024067) (lf 6913024067)) (lf 3539315)) (node (node (lf 30239321546787) (lf 8412535047308448284716) (lf 30239321546787) (lf 30239321546787)) (node (lf 14564237449) (lf 6494019600652427411464) (lf 14564237449) (lf 14564237449)) (node (lf 974931) (lf 7453376409769309945894) (lf 974931) (lf 974931)) (lf 102263910432826)))) (node (node (node (node (lf 548883) (lf 1117018061242564708) (lf 548883) (lf 548883)) (node (lf 26940786647049) (lf 8412724198492798189612) (lf 26940786647049) (lf 26940786647049)) (node (lf 8634004080183119200394) (lf 936823496666382344) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7986798647) (lf 7453376415266868084784) (lf 7986798647) (lf 7986798647))) (node (node (lf 81000834017453136398098442) (lf 116560447045686) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 62126769446929) (lf 8634031091878768312378) (lf 62126769446929) (lf 62126769446929)) (node (lf 6107619411) (lf 972854492708667404) (lf 6107619411) (lf 6107619411)) (lf 3293473)) (node (node (lf 46732801187861) (lf 774704900767809564) (lf 46732801187861) (lf 46732801187861)) (node (lf 66524279136309) (lf 8486484176279750525014) (lf 66524279136309) (lf 66524279136309)) (node (lf 190221619183642) (lf 7231862349700968775702) (lf 190221619183642) (lf 190221619183642)) (lf 3342673)) (node (node (lf 105563922071696) (lf 1116992771199516712) (lf 105563922071696) (lf 105563922071696)) (node (lf 11953940561512599404548) (lf 765686706262409224) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15369543845) (lf 7453367399271520305184) (lf 15369543845) (lf 15369543845)) (lf 12886007872))) (node (node (node (lf 1597603) (lf 125354795368476) (lf 1597603) (lf 1597603)) (node (lf 129204361715875) (lf 9150503893848021368884) (lf 129204361715875) (lf 129204361715875)) (node (lf 112713566560397) (lf 6493929530858903093260) (lf 112713566560397) (lf 112713566560397)) (lf 3162371)) (node (node (lf 253963) (lf 112163071557696) (lf 253963) (lf 253963)) (node (lf 12282405043) (lf 1053944574903140410) (lf 12282405043) (lf 12282405043)) (node (lf 48933972254741) (lf 828750296124751892) (lf 48933972254741) (lf 48933972254741)) (lf 3260715)) (node (node (lf 117659959222406) (lf 7527082315773431414812) (lf 117659959222406) (lf 117659959222406)) (node (lf 136352328261812) (lf 9150612001129799385178) (lf 136352328261812) (lf 136352328261812)) (node (lf 15101305045) (lf 7453367393773962166294) (lf 15101305045) (lf 15101305045)) (lf 3490139)) (node (node (lf 15235080355) (lf 1117004865827602472) (lf 15235080355) (lf 15235080355)) (node (lf 1630279) (lf 675614718278418440) (lf 1630279) (lf 1630279)) (node (lf 61030076604459) (lf 7305703376888051138596) (lf 61030076604459) (lf 61030076604459)) (lf 1138800))) (node (node (node (lf 11074117765) (lf 15435874344) (lf 11074117765) (lf 11074117765)) (node (lf 97318390292621) (lf 837769593765707830) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436465227) (lf 6789122472035066576908) (lf 5436465227) (lf 5436465227)) (lf 3178765)) (node (node (lf 1140957193) (lf 123159530176596) (lf 1140957193) (lf 1140957193)) (node (lf 11363446580124630417428) (lf 9150639008433912496192) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 14564384979) (lf 828753594659684372) (lf 14564384979) (lf 14564384979)) (lf 3359031)) (node (node (lf 981870491076804746) (lf 9150449837458353291292) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 12550856879) (lf 9150639029324633423974) (lf 12550856879) (lf 12550856879)) (node (lf 6510223393) (lf 7969732114849716273178) (lf 6510223393) (lf 6510223393)) (lf 3457387)) (node (node (lf 125905692565667) (lf 126451354222632) (lf 125905692565667) (lf 125905692565667)) (node (lf 1630405) (lf 7231862342004387381256) (lf 1630405) (lf 1630405)) (node (lf 15906480301) (lf 7231916401692590342182) (lf 15906480301) (lf 15906480301)) (lf 128652189450280))) (node (node (node (lf 1188972292462395396) (lf 100067638165556) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 3154468903) (lf 9150593966940080570422) (lf 3154468903) (lf 3154468903)) (node (lf 62128917192781) (lf 6789167508031340363788) (lf 62128917192781) (lf 62128917192781)) (lf 3162391)) (node (node (lf 14026940553) (lf 136354072559706) (lf 14026940553) (lf 14026940553)) (node (lf 11437512781245968695318) (lf 9150639015030982262860) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 1549304248486510676) (lf 972878680487821332) (lf 1549304248486510676) (lf 1549304248486510676)) (lf 3342661)) (node (node (lf 120957017759884) (lf 8486529180390187106332) (lf 120957017759884) (lf 120957017759884)) (node (lf 5033730115) (lf 1103492971728814136) (lf 5033730115) (lf 5033730115)) (node (lf 15369789635) (lf 7969903251635556663322) (lf 15369789635) (lf 15369789635)) (lf 3424633)) (node (node (lf 88859811084653856798556166) (lf 7822257251347178405932) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1712265) (lf 7305703361494888349704) (lf 1712265) (lf 1712265)) (node (lf 679987) (lf 909818391576526886) (lf 679987) (lf 679987)) (lf 981896878281670732)))) (node (node (node (node (lf 1138821) (lf 128652189499498) (lf 1138821) (lf 1138821)) (node (lf 10920724715757726105608) (lf 1053936878321745964) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1679437) (lf 738667307118788620) (lf 1679437) (lf 1679437)) (node (lf 1693419988264353848) (lf 7969930285327948841008) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 95118293049477) (lf 126456051843126) (lf 95118293049477) (lf 95118293049477)) (node (lf 106114751783085) (lf 8412679170193105797178) (lf 106114751783085) (lf 106114751783085)) (node (lf 14698586323) (lf 738675003700232212) (lf 14698586323) (lf 14698586323)) (lf 3162407)) (node (node (lf 10182981059645553156100) (lf 1008892084880736284) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 35737953542185) (lf 8412724221582542372950) (lf 35737953542185) (lf 35737953542185)) (node (lf 14832853195) (lf 6494001593950499291158) (lf 14832853195) (lf 14832853195)) (lf 3473749)) (node (node (lf 123158188531856) (lf 981886979388424232) (lf 123158188531856) (lf 123158188531856)) (node (lf 117111747289283) (lf 972852292208459784) (lf 117111747289283) (lf 117111747289283)) (node (lf 13208400242012121219110) (lf 6494001601647080685604) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 14228217940))) (node (node (node (lf 1409359877) (lf 136349911810076) (lf 1409359877) (lf 1409359877)) (node (lf 8633913991695816810634) (lf 981883682330198068) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 114912724033677) (lf 6051225687487578062860) (lf 114912724033677) (lf 114912724033677)) (lf 3260675)) (node (node (lf 81605370723245044590002182) (lf 123158187999296) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12550856883) (lf 7896161332227578953792) (lf 12550856883) (lf 12550856883)) (node (lf 1531272257522401300) (lf 936836688792256532) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3457325)) (node (node (lf 50031738724379) (lf 6863008536317934354460) (lf 50031738724379) (lf 50031738724379)) (node (lf 172627285393434) (lf 1117012562409291866) (lf 172627285393434) (lf 172627285393434)) (node (lf 14832803997) (lf 6125039693076896153626) (lf 14832803997) (lf 14832803997)) (lf 3375461)) (node (node (lf 29139809902627) (lf 116555749425192) (lf 29139809902627) (lf 29139809902627)) (node (lf 12027664488512300269574) (lf 6493947543058389352456) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 130307900334283) (lf 7453313358275015016484) (lf 130307900334283) (lf 130307900334283)) (lf 918820095219302428))) (node (node (node (lf 73735) (lf 98967589650476) (lf 73735) (lf 73735)) (node (lf 130304007577765) (lf 918834387058524214) (lf 130304007577765) (lf 130304007577765)) (node (lf 7449731147) (lf 7674566187574735667212) (lf 7449731147) (lf 7449731147)) (lf 3293453)) (node (node (lf 2214731785) (lf 14227996756) (lf 2214731785) (lf 2214731785)) (node (lf 1098979476296319140) (lf 963882477960216652) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 119311441649815) (lf 936839987327189012) (lf 119311441649815) (lf 119311441649815)) (lf 3522871)) (node (node (lf 18143888236565) (lf 9150503880653881835548) (lf 18143888236565) (lf 18143888236565)) (node (lf 105565600006318) (lf 134699569807372) (lf 105565600006318) (lf 105565600006318)) (node (lf 15101272225) (lf 7453232287984164061210) (lf 15101272225) (lf 15101272225)) (lf 3309935)) (node (node (lf 125906229436549) (lf 136347495825448) (lf 125906229436549) (lf 125906229436549)) (node (lf 14027382921) (lf 7969732104954111623176) (lf 14027382921) (lf 14027382921)) (node (lf 110620845065368920025317422) (lf 7969786164642314584102) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 1116987274916986924))) (node (node (node (lf 221195) (lf 116560312827956) (lf 221195) (lf 221195)) (node (lf 11879702695) (lf 9150639002936354357302) (lf 11879702695) (lf 11879702695)) (node (lf 14027448525) (lf 7674638245168773726220) (lf 14027448525) (lf 14027448525)) (lf 3293463)) (node (node (lf 7674638256168252833928) (lf 15033303136) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12416639155) (lf 981901274516242516) (lf 12416639155) (lf 12416639155)) (node (lf 14564384981) (lf 936859778536783892) (lf 14564384981) (lf 14564384981)) (lf 3260743)) (node (node (lf 1318945) (lf 1116978477548830748) (lf 1318945) (lf 1318945)) (node (lf 14161584323) (lf 5903588682303826657288) (lf 14161584323) (lf 14161584323)) (node (lf 15504007331) (lf 6493992592248802672672) (lf 15504007331) (lf 15504007331)) (lf 3187075)) (node (node (lf 819750800901554310) (lf 837764096207568940) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 58829979623499) (lf 7305739390291907379208) (lf 58829979623499) (lf 58829979623499)) (node (lf 1859795) (lf 7453277332776530870314) (lf 1859795) (lf 1859795)) (lf 1117009265149542484))))) (node (node (node (node (node (lf 155653) (lf 1117012563684425818) (lf 155653) (lf 155653)) (node (lf 26940786663461) (lf 8265096202707324796972) (lf 26940786663461) (lf 26940786663461)) (node (lf 120410416455883) (lf 7674728314962298044424) (lf 120410416455883) (lf 120410416455883)) (node (lf 2007269) (lf 7674755355251759988778) (lf 2007269) (lf 2007269))) (node (node (lf 1400971) (lf 126455917625396) (lf 1400971) (lf 1400971)) (node (lf 1450033) (lf 8633995063081749282874) (lf 1450033) (lf 1450033)) (node (lf 123709085556881) (lf 7969822179145682452492) (lf 123709085556881) (lf 123709085556881)) (lf 3277083)) (node (node (lf 1812127763) (lf 136354743648356) (lf 1812127763) (lf 1812127763)) (node (lf 12282388631) (lf 1026937270790029396) (lf 12282388631) (lf 12282388631)) (node (lf 15101272277) (lf 6272586621870053474326) (lf 15101272277) (lf 15101272277)) (lf 3293515)) (node (node (lf 87046201075363972919820304) (lf 1116987273641295912) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 14161633475) (lf 7674476113383164837896) (lf 14161633475) (lf 14161633475)) (node (lf 55531981545509) (lf 6789149504627947126816) (lf 55531981545509) (lf 55531981545509)) (lf 1105960))) (node (node (node (lf 1335431) (lf 100066027552796) (lf 1335431) (lf 1335431)) (node (lf 90068884478223274941366282) (lf 8412535051706494795828) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1495239061920104516) (lf 882782497342128140) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 16376496348) (lf 7674755362948341383224) (lf 16376496348) (lf 16376496348))) (node (node (lf 7527046280383705464964) (lf 116560715481146) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 105564995960976) (lf 1008908578629353530) (lf 105564995960976) (lf 105564995960976)) (node (lf 14430134419) (lf 891797393312530452) (lf 14430134419) (lf 14430134419)) (lf 3326247)) (node (node (lf 10256777031044682629126) (lf 7527046286976412385308) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 136901614297269) (lf 1035945569556414550) (lf 136901614297269) (lf 136901614297269)) (node (lf 14698504347) (lf 747680008897871894) (lf 14698504347) (lf 14698504347)) (lf 3211609)) (node (node (lf 6644129827) (lf 918839882200645672) (lf 6644129827) (lf 6644129827)) (node (lf 15369674949) (lf 6272568599774962565128) (lf 15369674949) (lf 15369674949)) (node (lf 127008828350631) (lf 7674593222366639472676) (lf 127008828350631) (lf 127008828350631)) (lf 15033524320))) (node (node (node (lf 4630618117) (lf 12885426216) (lf 4630618117) (lf 4630618117)) (node (lf 26941055131661) (lf 1116991671688364084) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707854109071898132676) (lf 7305604284502109274124) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 3383707)) (node (node (lf 1433739) (lf 136352327729216) (lf 1433739) (lf 1433739)) (node (lf 6863008549520194945170) (lf 9150548936441364922432) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1098999269653364932) (lf 828752495148040212) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3309873)) (node (node (lf 85232590831888008332066826) (lf 8486322014807327686684) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 102816351084699) (lf 1053965465624068192) (lf 102816351084699) (lf 102816351084699)) (node (lf 1843407) (lf 7453205266386399789082) (lf 1843407) (lf 1843407)) (lf 3539301)) (node (node (lf 55528894308389) (lf 119854284357672) (lf 55528894308389) (lf 55528894308389)) (node (lf 14430036163) (lf 6125039683181291503624) (lf 14430036163) (lf 14430036163)) (node (lf 1062978719843958954) (lf 7969885242734605287460) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 98965106622504))) (node (node (node (lf 1237127) (lf 117659287601196) (lf 1237127) (lf 1237127)) (node (lf 1062946280693907596) (lf 8486466144289054965814) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 13893198023) (lf 7674584201973245181964) (lf 13893198023) (lf 13893198023)) (lf 3260687)) (node (node (lf 5436219409) (lf 126458199326806) (lf 5436219409) (lf 5436219409)) (node (lf 31339772796951) (lf 8634085144969901506636) (lf 31339772796951) (lf 31339772796951)) (node (lf 1777753) (lf 828759092217905172) (lf 1777753) (lf 1777753)) (lf 3506491)) (node (node (lf 88521223397517) (lf 9150539909450900865052) (lf 88521223397517) (lf 88521223397517)) (node (lf 12953526449) (lf 1103483074781839396) (lf 12953526449) (lf 12953526449)) (node (lf 6913040483) (lf 7453277323980437848090) (lf 6913040483) (lf 6913040483)) (lf 3424627)) (node (node (lf 8412526040113556504708) (lf 7896026213243641315372) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1712325) (lf 7453232278088559411208) (lf 1712325) (lf 1712325)) (node (lf 62129856716849) (lf 7969822193439333613606) (lf 62129856716849) (lf 62129856716849)) (lf 1116992772475125814)))) (node (node (node (node (lf 286731) (lf 123154631360608) (lf 286731) (lf 286731)) (node (lf 26940786663433) (lf 8265123224305089069100) (lf 26940786663433) (lf 26940786663433)) (node (lf 129207314784459) (lf 7969903241739952013320) (lf 129207314784459) (lf 129207314784459)) (node (lf 8121147479) (lf 7674674293757002055728) (lf 8121147479) (lf 8121147479))) (node (node (lf 80999653353768227677749252) (lf 102266795671606) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 62125695672361) (lf 8043735281518988918842) (lf 62125695672361) (lf 62125695672361)) (node (lf 5839167571) (lf 7674755338759085572108) (lf 5839167571) (lf 5839167571)) (lf 3211553)) (node (node (lf 12013756563) (lf 15704391786) (lf 12013756563) (lf 12013756563)) (node (lf 1515577) (lf 1053958868554301524) (lf 1515577) (lf 1515577)) (node (lf 1117015867454570708) (lf 7453205264187376533526) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3211601)) (node (node (lf 123705863938193) (lf 954863182198259752) (lf 123705863938193) (lf 123705863938193)) (node (lf 55531042021443) (lf 720650709317615624) (lf 55531042021443) (lf 55531042021443)) (node (lf 195719848296484) (lf 7453277327278972731424) (lf 195719848296484) (lf 195719848296484)) (lf 12214919222))) (node (node (node (lf 1597579) (lf 116558702215196) (lf 1597579) (lf 1597579)) (node (lf 129204361732267) (lf 9150449850652492824628) (lf 129204361732267) (lf 129204361732267)) (node (lf 114912724082829) (lf 972854491231715340) (lf 114912724082829) (lf 114912724082829)) (node (lf 925793) (lf 7969930296323065118788) (lf 925793) (lf 925793))) (node (node (lf 253969) (lf 126456320278586) (lf 253969) (lf 253969)) (node (lf 3959857203) (lf 1026922977138868282) (lf 3959857203) (lf 3959857203)) (node (lf 1744981) (lf 738678302235164692) (lf 1744981) (lf 1744981)) (lf 3162411)) (node (node (lf 100065692762246) (lf 9150359765465805717532) (lf 100065692762246) (lf 100065692762246)) (node (lf 1116998273120780468) (lf 1008926170815397978) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 14832853205) (lf 7231952421693516349462) (lf 14832853205) (lf 14832853205)) (lf 3391835)) (node (node (lf 15235063971) (lf 105560632983592) (lf 15235063971) (lf 15235063971)) (node (lf 117111747289221) (lf 7305586267904576503816) (lf 117111747289221) (lf 117111747289221)) (node (lf 2040037) (lf 7674611236765148987428) (lf 2040037) (lf 2040037)) (lf 15436177510))) (node (node (node (lf 9463472261) (lf 14630469672) (lf 9463472261) (lf 9463472261)) (node (lf 1351104630041640972) (lf 8264979114614571089974) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 8707854107422429315212) (lf 6051252709085342334988) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3260681)) (node (node (lf 1695919) (lf 13691125836) (lf 1695919) (lf 1695919)) (node (lf 31339638464533) (lf 9150611986836148224064) (lf 31339638464533) (lf 31339638464533)) (node (lf 48934106488855) (lf 936838887815544852) (lf 48934106488855) (lf 48934106488855)) (lf 3473717)) (node (node (lf 120407060603027) (lf 837755300114546716) (lf 120407060603027) (lf 120407060603027)) (node (lf 1581243) (lf 9150639028225121796196) (lf 1581243) (lf 1581243)) (node (lf 123159933796558) (lf 6493992588950267789338) (lf 123159933796558) (lf 123159933796558)) (lf 3359083)) (node (node (lf 88255274378863047984037892) (lf 123152819290152) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15503909063) (lf 6125057697579801018376) (lf 15503909063) (lf 15503909063)) (node (lf 15906726061) (lf 7453250308979743342630) (lf 15906726061) (lf 15906726061)) (lf 119856096297000))) (node (node (node (lf 9740061023700435124228) (lf 128654404042796) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 3288719403) (lf 981884781841825846) (lf 3288719403) (lf 3288719403)) (node (lf 53331750412365) (lf 7453232280287582666764) (lf 53331750412365) (lf 53331750412365)) (lf 3195157)) (node (node (lf 14026940557) (lf 123159932829786) (lf 14026940557) (lf 14026940557)) (node (lf 65424633159703) (lf 9150611993433217990732) (lf 65424633159703) (lf 65424633159703)) (node (lf 66526963769429) (lf 882806686598234132) (lf 66526963769429) (lf 66526963769429)) (lf 3178821)) (node (node (lf 120957017759898) (lf 8486511165991677591580) (lf 120957017759898) (lf 120957017759898)) (node (lf 106115221553312) (lf 1103492970520854566) (lf 106115221553312) (lf 106115221553312)) (node (lf 6913024035) (lf 7453367395972985421850) (lf 6913024035) (lf 6913024035)) (lf 3252619)) (node (node (lf 56628540153895) (lf 8633895976193365557292) (lf 56628540153895) (lf 56628540153895)) (node (lf 1613961) (lf 7453250292487068925960) (lf 1613961) (lf 1613961)) (node (lf 974899) (lf 7674737338654227218470) (lf 974899) (lf 974899)) (lf 1116994971498381370)))) (node (node (node (node (lf 548899) (lf 126451354222603) (lf 548899) (lf 548899)) (node (lf 31338833158153) (lf 8634085127377715462188) (lf 31338833158153) (lf 31338833158153)) (node (lf 8634058124478226456714) (lf 675616911396077580) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 7986667575) (lf 7674755358550294872112) (lf 7986667575) (lf 7986667575))) (node (node (lf 95118293082253) (lf 117659958689846) (lf 95118293082253) (lf 95118293082253)) (node (lf 91880723694654925561987088) (lf 954865383100809274) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 6107586627) (lf 738672804676943892) (lf 6107586627) (lf 6107586627)) (lf 3326241)) (node (node (lf 10182836931262867980292) (lf 810733698323644444) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 35737953558569) (lf 8634058128869695373398) (lf 35737953558569) (lf 35737953558569)) (node (lf 190221619118106) (lf 7453223278585886048278) (lf 190221619118106) (lf 190221619118106)) (lf 3375445)) (node (node (lf 123156108116112) (lf 918836583665713192) (lf 123156108116112) (lf 123156108116112)) (node (lf 13758931139) (lf 792708304429285384) (lf 13758931139) (lf 13758931139)) (node (lf 9003074083391570215076) (lf 7453376406470775062560) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 12886040640))) (node (node (node (lf 7158066364012550996100) (lf 126454307012636) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 129205167055019) (lf 954862084565925940) (lf 129205167055019) (lf 129205167055019)) (node (lf 121509793849485) (lf 7231799293808627335180) (lf 121509793849485) (lf 121509793849485)) (lf 3187075)) (node (node (lf 385055) (lf 116561118134336) (lf 385055) (lf 385055)) (node (lf 12550840499) (lf 9150639005135377612858) (lf 12550840499) (lf 12550840499)) (node (lf 1531272257522516036) (lf 882793492458504212) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3309867)) (node (node (lf 1269787) (lf 8412526031313100505116) (lf 1269787) (lf 1269787)) (node (lf 1531963) (lf 1035947768579670106) (lf 1531963) (lf 1531963)) (node (lf 15101305037) (lf 7674728322658879438870) (lf 15101305037) (lf 15101305037)) (lf 3539291)) (node (node (lf 12013887651) (lf 963886874261880872) (lf 12013887651) (lf 12013887651)) (node (lf 47834057990211) (lf 5903651732698609958920) (lf 47834057990211) (lf 47834057990211)) (node (lf 1630363545429098570) (lf 7453277329477995986980) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 16644104312))) (node (node (node (lf 13221601413) (lf 15704342568) (lf 13221601413) (lf 13221601413)) (node (lf 130304007577771) (lf 9150422830154240180278) (lf 130304007577771) (lf 130304007577771)) (node (lf 5436465223) (lf 7231844329804901122060) (lf 5436465223) (lf 5436465223)) (lf 3195149)) (node (node (lf 2214731789) (lf 125358553464916) (lf 2214731789) (lf 2214731789)) (node (lf 1387137825643986964) (lf 1116998268758130752) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 119311441748119) (lf 882796790993436692) (lf 119311441748119) (lf 119311441748119)) (lf 3408183)) (node (node (lf 981886983818403978) (lf 8412634117704157593628) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 1532087) (lf 1117019159479058534) (lf 1532087) (lf 1532087)) (node (lf 15101305049) (lf 6272640667264605274138) (lf 15101305049) (lf 15101305049)) (lf 3162479)) (node (node (lf 125906229436579) (lf 1117019159478976552) (lf 125906229436579) (lf 125906229436579)) (node (lf 13356277897) (lf 7305649318299359805448) (lf 13356277897) (lf 13356277897)) (node (lf 1067481769849749676) (lf 7305703377987562766374) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 9329049640))) (node (node (node (lf 1188972292932182022) (lf 102266661453876) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 7449468971) (lf 9150611981338590085174) (lf 7449468971) (lf 7449468971)) (node (lf 12396644407632502292496) (lf 7453250294686092181516) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 3211543)) (node (node (lf 11879587985) (lf 125359358771296) (lf 11879587985) (lf 11879587985)) (node (lf 93696104703966975552176150) (lf 1117004865827897420) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1549304248956297302) (lf 101162452189204) (lf 1549304248956297302) (lf 1549304248956297302)) (lf 3162439)) (node (node (lf 2214846491) (lf 1026906484464451612) (lf 2214846491) (lf 2214846491)) (node (lf 5033746499) (lf 1103500668310323256) (lf 5033746499) (lf 5033746499)) (node (lf 15369789603) (lf 909811794506760218) (lf 15369789603) (lf 15369789603)) (lf 3449251)) (node (node (lf 88859811120685952419553286) (lf 8043618180232095678508) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1777801) (lf 7453277314084833198088) (lf 1777801) (lf 1777801)) (node (lf 1666396739890462770) (lf 7969930279830390702118) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 112159515082828)))) (node (node (node (node (lf 1204357) (lf 1117021359777448042) (lf 1204357) (lf 1204357)) (node (lf 10920724719606218129416) (lf 9150638997438796218412) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 44535388921925) (lf 747674506507747340) (lf 44535388921925) (lf 44535388921925)) (node (lf 16711884985) (lf 7453367412465659838520) (lf 16711884985) (lf 16711884985))) (node (node (lf 112710479093893) (lf 128655075131446) (lf 112710479093893) (lf 112710479093893)) (node (lf 106114751766673) (lf 8634040099078023069754) (lf 106114751766673) (lf 106114751766673)) (node (lf 14295916739) (lf 747682203089190932) (lf 14295916739) (lf 14295916739)) (lf 3211559)) (node (node (lf 1237015) (lf 1026906483658653724) (lf 1237015) (lf 1237015)) (node (lf 66524816023605) (lf 1008923971792142422) (lf 66524816023605) (lf 66524816023605)) (node (lf 14832853147) (lf 6789149499130388987926) (lf 14832853147) (lf 14832853147)) (lf 3490133)) (node (node (lf 1335331) (lf 1026922976333217832) (lf 1335331) (lf 1335331)) (node (lf 125908377182403) (lf 5682272789415183171592) (lf 125908377182403) (lf 125908377182403)) (node (lf 13208400238163494748198) (lf 6789149506826970382372) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 14362402902))) (node (node (node (lf 2483101701) (lf 11543085096) (lf 2483101701) (lf 2483101701)) (node (lf 8633913990596238000266) (lf 8412724202890844700724) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 121510062301325) (lf 6125012663782550487052) (lf 121510062301325) (lf 121510062301325)) (lf 3293443)) (node (node (lf 1187979) (lf 125357211287616) (lf 1187979) (lf 1187979)) (node (lf 12282388643) (lf 8043735284817523802176) (lf 12282388643) (lf 12282388643)) (node (lf 121510599237829) (lf 972865486348091412) (lf 121510599237829) (lf 121510599237829)) (lf 3522861)) (node (node (lf 32437673615379) (lf 7822239228152575868956) (lf 32437673615379) (lf 32437673615379)) (node (lf 1414162721943142426) (lf 1026943867859796064) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14832738461) (lf 6493974574551758274586) (lf 14832738461) (lf 14832738461)) (lf 3391845)) (node (node (lf 55528088969251) (lf 1117009263874179112) (lf 55528088969251) (lf 55528088969251)) (node (lf 12027736546106338197510) (lf 7231817306008113594376) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 129207851638955) (lf 7969822192339821985828) (lf 129207851638955) (lf 129207851638955)) (lf 981870490002604060))) (node (node (node (lf 188423) (lf 100067101294636) (lf 188423) (lf 188423)) (node (lf 130304007577741) (lf 9150503894947532996662) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449731143) (lf 7969714092754625363980) (lf 7449731143) (lf 7449731143)) (lf 3326221)) (node (node (lf 3288473609) (lf 136353669906516) (lf 3288473609) (lf 3288473609)) (node (lf 134152768102578) (lf 9150548943038434689100) (lf 134152768102578) (lf 134152768102578)) (node (lf 14430134471) (lf 972868784883023892) (lf 14430134471) (lf 14430134471)) (lf 3359035)) (node (node (lf 18143888236557) (lf 7896161312436369653788) (lf 18143888236557) (lf 18143888236557)) (node (lf 1581121) (lf 1103492968776024076) (lf 1581121) (lf 1581121)) (node (lf 15101206689) (lf 7674593216869081333786) (lf 15101206689) (lf 15101206689)) (lf 3342703)) (node (node (lf 810742502000967812) (lf 6715425585324827770924) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1777863) (lf 6494001586253917896712) (lf 1777863) (lf 1777863)) (node (lf 13503521126143666798638) (lf 7231952430489609371686) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 98965375549492))) (node (node (node (lf 352267) (lf 117659824472116) (lf 352267) (lf 352267)) (node (lf 1450159) (lf 1116992771199991862) (lf 1450159) (lf 1450159)) (node (lf 123709085573325) (lf 7969786150348663422988) (lf 123709085573325) (lf 123709085573325)) (lf 3326231)) (node (node (lf 1204243) (lf 136354475212896) (lf 1204243) (lf 1204243)) (node (lf 101717107957927) (lf 9150566961834990714964) (lf 101717107957927) (lf 101717107957927)) (node (lf 136903762043093) (lf 972888576092618772) (lf 136903762043093) (lf 136903762043093)) (lf 3293511)) (node (node (lf 35736342749213) (lf 954857684640038952) (lf 35736342749213) (lf 35736342749213)) (node (lf 15235326147) (lf 6272523563778688778248) (lf 15235326147) (lf 15235326147)) (node (lf 15772442819) (lf 7453223284083444187168) (lf 15772442819) (lf 15772442819)) (lf 3219847)) (node (node (lf 1035923583015338118) (lf 7896071249239915102252) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 99739700883462732043010058) (lf 7453313342881852227592) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1859763) (lf 7453313361573549899818) (lf 1859763) (lf 1859763)) (lf 1035945568885194763))))) (node (node (node (node (node (lf 286725) (lf 1035951066443415563) (lf 286725) (lf 286725)) (node (lf 31338833174565) (lf 954857686519414828) (lf 31338833174565) (lf 31338833174565)) (node (lf 129206509478091) (lf 7453376393276635529224) (lf 129206509478091) (lf 129206509478091)) (node (lf 2007253) (lf 7969903260431649685546) (lf 2007253) (lf 2007253))) (node (node (lf 1663115) (lf 128654940913716) (lf 1663115) (lf 1663115)) (node (lf 62126769446959) (lf 918836586081779770) (lf 62126769446959) (lf 62126769446959)) (node (lf 15101206673) (lf 7453367388276404027404) (lf 15101206673) (lf 15101206673)) (lf 3326235)) (node (node (lf 10403111059) (lf 128658296356966) (lf 10403111059) (lf 10403111059)) (node (lf 100617327796375) (lf 9150611997831264501844) (lf 100617327796375) (lf 100617327796375)) (node (lf 136904298930389) (lf 6493947550754970746902) (lf 136904298930389) (lf 136904298930389)) (lf 3457357)) (node (node (lf 10625756967207516225552) (lf 1008905279020367912) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 15235375299) (lf 7969624018563054534664) (lf 15235375299) (lf 15235375299)) (node (lf 195719848542276) (lf 7453232291282698944544) (lf 195719848542276) (lf 195719848542276)) (lf 1138728))) (node (node (node (lf 1597575) (lf 102265050841116) (lf 1597575) (lf 1597575)) (node (lf 90068884532267570048622602) (lf 819754095744565300) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1495237412451287052) (lf 891789696731086860) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 991345) (lf 7969930289725995352120) (lf 991345) (lf 991345))) (node (node (lf 7527046286980976582794) (lf 117660227125306) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 105564995944592) (lf 9150593969139103825978) (lf 105564995944592) (lf 105564995944592)) (node (lf 14698569923) (lf 909811792090447892) (lf 14698569923) (lf 14698569923)) (lf 3408169)) (node (node (lf 10256777044238822162438) (lf 7822194192156302082076) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 136902151184567) (lf 9150621006130030886998) (lf 136902151184567) (lf 136902151184567)) (node (lf 120410684874907) (lf 7453250300183650320406) (lf 120410684874907) (lf 120410684874907)) (lf 3277145)) (node (node (lf 11208532131) (lf 963875879145439272) (lf 11208532131) (lf 11208532131)) (node (lf 14295801989) (lf 6493929528659879837704) (lf 14295801989) (lf 14295801989)) (node (lf 127008761233574) (lf 7969741127546529169444) (lf 127008761233574) (lf 127008761233574)) (lf 15301927012))) (node (node (node (lf 2483200005) (lf 13690830888) (lf 2483200005) (lf 2483200005)) (node (lf 24741897609229) (lf 7527109351664846848054) (lf 24741897609229) (lf 24741897609229)) (node (lf 8117504253868195217548) (lf 7453178237092054122508) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 3178761)) (node (node (lf 1695883) (lf 116561923440716) (lf 1695883) (lf 1695883)) (node (lf 1482805) (lf 9150566950839874437184) (lf 1482805) (lf 1482805)) (node (lf 1098999269854716100) (lf 882795691481792532) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 3375413)) (node (node (lf 85232590957988797898440714) (lf 819740901605031964) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 102816283967642) (lf 9150639026026098540640) (lf 102816283967642) (lf 102816283967642)) (node (lf 1794263) (lf 7674566195271317061658) (lf 1794263) (lf 1794263)) (lf 3359079)) (node (node (lf 55528088969221) (lf 1117012562409111592) (lf 55528088969221) (lf 55528088969221)) (node (lf 15503777987) (lf 6493974564656153624584) (lf 15503777987) (lf 15503777987)) (node (lf 129207784521898) (lf 7674755351953225105444) (lf 129207784521898) (lf 129207784521898)) (lf 100064618266664))) (node (node (node (lf 1368199) (lf 119858310889516) (lf 1368199) (lf 1368199)) (node (lf 1062944631225090188) (lf 963870383332311094) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1695947) (lf 7969732107153134878732) (lf 1695947) (lf 1695947)) (lf 3293455)) (node (node (lf 9731940489) (lf 128657222615126) (lf 9731940489) (lf 9731940489)) (node (lf 31339772698647) (lf 1008918474234003532) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332287348821) (lf 909823886718533652) (lf 53332287348821) (lf 53332287348821)) (lf 3522875)) (node (node (lf 121506572230797) (lf 8043744272225569259548) (lf 121506572230797) (lf 121506572230797)) (node (lf 12953526433) (lf 1103489671851704356) (lf 12953526433) (lf 12953526433)) (node (lf 7181475939) (lf 7674638252865355120666) (lf 7181475939) (lf 7181475939)) (lf 3473779)) (node (node (lf 1026919682631049348) (lf 8043600165833586163756) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 14027366537) (lf 7674593206973476683784) (lf 14027366537) (lf 14027366537)) (node (lf 7583965233) (lf 828753598283710502) (lf 7583965233) (lf 7583965233)) (lf 1035930175722176523)))) (node (node (node (node (lf 548875) (lf 1053967666459263076) (lf 548875) (lf 548875)) (node (lf 31338833174537) (lf 981879284283686956) (lf 31338833174537) (lf 31338833174537)) (node (lf 129206509461699) (lf 909801898902110216) (lf 129206509461699) (lf 129206509461699)) (node (lf 8121147447) (lf 7969822198936891752496) (lf 8121147447) (lf 8121147447))) (node (node (lf 81000833945388945089052676) (lf 105565330604086) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 62126769446957) (lf 8412670162993851039802) (lf 62126769446957) (lf 62126769446957)) (node (lf 6107603027) (lf 909804097925365772) (lf 6107603027) (lf 6107603027)) (lf 3244321)) (node (node (lf 14161240211) (lf 136355146301546) (lf 14161240211) (lf 14161240211)) (node (lf 35737953558581) (lf 9150639019429028773972) (lf 35737953558581) (lf 35737953558581)) (node (lf 1794139) (lf 6125057705276382412822) (lf 1794139) (lf 1794139)) (lf 3244369)) (node (node (lf 123708011454621) (lf 981884780365135912) (lf 123708011454621) (lf 123708011454621)) (node (lf 55531042086981) (lf 738665108095533064) (lf 55531042086981) (lf 55531042086981)) (node (lf 15369789605) (lf 7453313356075991760928) (lf 15369789605) (lf 15369789605)) (lf 12214951990))) (node (node (node (lf 1335443) (lf 117658213859356) (lf 1335443) (lf 1335443)) (node (lf 129204227498147) (lf 8486421107193269551156) (lf 129204227498147) (lf 129204227498147)) (node (lf 121509793849541) (lf 76973196083212) (lf 121509793849541) (lf 121509793849541)) (lf 925761)) (node (node (lf 385041) (lf 12483166266) (lf 385041) (lf 385041)) (node (lf 3557187619) (lf 9150611983537613340730) (lf 3557187619) (lf 3557187619)) (node (lf 48933972369429) (lf 747685501624123412) (lf 48933972369429) (lf 48933972369429)) (lf 3195179)) (node (node (lf 117657878806662) (lf 6715425576528734748700) (lf 117657878806662) (lf 117657878806662)) (node (lf 136351858475188) (lf 9150593986731289870426) (lf 136351858475188) (lf 136351858475188)) (node (lf 14832853197) (lf 7305739397988488773654) (lf 14832853197) (lf 14832853197)) (lf 3440987)) (node (node (lf 11476983971) (lf 1116998268757737512) (lf 11476983971) (lf 11476983971)) (node (lf 125908377182341) (lf 7453160220494521352200) (lf 125908377182341) (lf 125908377182341)) (node (lf 16644882660) (lf 6789194542823244169252) (lf 16644882660) (lf 16644882660)) (lf 15704612970))) (node (node (node (lf 11074084997) (lf 15033172008) (lf 11074084997) (lf 11074084997)) (node (lf 1351106279510409228) (lf 8412553067204515938358) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 8707854109071898083468) (lf 6125039685380314759180) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 3293449)) (node (node (lf 927837190414745734) (lf 136353133035596) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 1387139475112869924) (lf 9150620994035402981440) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 47834326425623) (lf 972867685371379732) (lf 47834326425623) (lf 47834326425623)) (lf 3506485)) (node (node (lf 120409073885339) (lf 9150422815860589019164) (lf 120409073885339) (lf 120409073885339)) (node (lf 1581239) (lf 1117018059967430756) (lf 1581239) (lf 1581239)) (node (lf 1843297) (lf 7231862351899992031258) (lf 1843297) (lf 1843297)) (lf 3391851)) (node (node (lf 88255274414891845003001860) (lf 1117015860944044072) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8486466157489704943750) (lf 6493992579054663139336) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906676941) (lf 7674611237864660615206) (lf 15906676941) (lf 15906676941)) (lf 125353386082344))) (node (node (node (lf 1188959098322862084) (lf 11543642156) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 3288719399) (lf 9150566945342316298294) (lf 3288719399) (lf 3288719399)) (node (lf 62127843434573) (lf 7674593209172499939340) (lf 62127843434573) (lf 62127843434573)) (lf 3227925)) (node (node (lf 10805715081) (lf 125358956118106) (lf 10805715081) (lf 10805715081)) (node (lf 11437233557518980268054) (lf 1035940071998275660) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 12691900407449987498068) (lf 909828284765110292) (lf 12691900407449987498068) (lf 12691900407449987498068)) (lf 3195205)) (node (node (lf 990879889489084556) (lf 1008892085954936860) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1597507) (lf 1103492970789290026) (lf 1597507) (lf 1597507)) (node (lf 15504023779) (lf 7453376403172240179226) (lf 15504023779) (lf 15504023779)) (lf 3375481)) (node (node (lf 56628540203047) (lf 819749697698054188) (lf 56628540203047) (lf 56628540203047)) (node (lf 1777873) (lf 6789194527430081380360) (lf 1777873) (lf 1777873)) (node (lf 811091) (lf 7674755353052736733222) (lf 811091) (lf 811091)) (lf 1035933474257109003)))) (node (node (node (node (lf 77978150488493595035746308) (lf 126453166243942) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31339370061833) (lf 1008900882047959084) (lf 31339370061833) (lf 31339370061833)) (node (lf 8634058123378647646346) (lf 693631310173995020) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 2039929) (lf 7969903263730184568880) (lf 2039929) (lf 2039929))) (node (node (lf 112710479126669) (lf 123157516910646) (lf 112710479126669) (lf 112710479126669)) (node (lf 91882494582086001678942224) (lf 9150539925943575281722) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 6107586579) (lf 747680004065902612) (lf 6107586579) (lf 6107586579)) (lf 3195173)) (node (node (lf 10182981046450943836164) (lf 864776894657396764) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 66524816023607) (lf 981902374027870294) (lf 66524816023607) (lf 66524816023607)) (node (lf 1558295504352788506) (lf 7674584207470803320854) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3391829)) (node (node (lf 123158188531868) (lf 954865381221548072) (lf 123158188531868) (lf 123158188531868)) (node (lf 14295802051) (lf 828737101985120264) (lf 14295802051) (lf 14295802051)) (node (lf 1892455) (lf 7674755349754201849888) (lf 1892455) (lf 1892455)) (lf 13691347020))) (node (node (node (lf 1089541) (lf 128653330300956) (lf 1089541) (lf 1089541)) (node (lf 6862972516324592599178) (lf 963869283820683316) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 130305886871693) (lf 7453160222693544607756) (lf 130305886871693) (lf 130305886871693)) (lf 3195139)) (node (node (lf 647199) (lf 117660629778496) (lf 647199) (lf 647199)) (node (lf 12148170915) (lf 1116994970223247418) (lf 12148170915) (lf 12148170915)) (node (lf 1531272257522515988) (lf 891800691847462932) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3375405)) (node (node (lf 32437673631771) (lf 8486313007608072929308) (lf 32437673631771) (lf 32437673631771)) (node (lf 32439015923739) (lf 1053962167089184858) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101304989) (lf 7674755344256643710998) (lf 15101304989) (lf 15101304989)) (lf 3318163)) (node (node (lf 15235113123) (lf 981901273039798312) (lf 15235113123) (lf 15235113123)) (node (lf 56630151012419) (lf 6051225685288554807304) (lf 56630151012419) (lf 56630151012419)) (node (lf 1630363545429098538) (lf 7674638258362913259556) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 16644137080))) (node (node (node (lf 13221798021) (lf 917544) (lf 13221798021) (lf 13221798021)) (node (lf 130303739125901) (lf 864791191529979958) (lf 130303739125901) (lf 130303739125901)) (node (lf 7449747535) (lf 7305631306099873546252) (lf 7449747535) (lf 7449747535)) (lf 3244301)) (node (node (lf 3288473613) (lf 126458065109076) (lf 3288473613) (lf 3288473613)) (node (lf 1387139475112755220) (lf 954875278705459276) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 14564384967) (lf 891803990382395412) (lf 14564384967) (lf 14564384967)) (lf 3424567)) (node (node (lf 981886983751221386) (lf 8486421093999130017820) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1532079) (lf 1117021358502314090) (lf 1532079) (lf 1532079)) (node (lf 15101305041) (lf 6789149501329412243482) (lf 15101305041) (lf 15101305041)) (lf 3244399)) (node (node (lf 99517413499013) (lf 128650377510952) (lf 99517413499013) (lf 99517413499013)) (node (lf 14564335815) (lf 7453223270889304653832) (lf 14564335815) (lf 14564335815)) (node (lf 62129856929895) (lf 7453277330577507614758) (lf 62129856929895) (lf 62129856929895)) (lf 136348770959400))) (node (node (node (lf 79174032212100) (lf 105565196386356) (lf 79174032212100) (lf 79174032212100)) (node (lf 7449468967) (lf 1035927977370370102) (lf 7449468967) (lf 7449468967)) (node (lf 12396716465226540220432) (lf 6789194529629104635916) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 3227927)) (node (node (lf 14027071633) (lf 126458870415456) (lf 14027071633) (lf 14027071633)) (node (lf 11437512781245968597014) (lf 963886876006727764) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 1549304248956297300) (lf 909834881834975252) (lf 1549304248956297300) (lf 1549304248956297300)) (lf 3211591)) (node (node (lf 2214846487) (lf 9150611967044938924060) (lf 2214846487) (lf 2214846487)) (node (lf 13356277955) (lf 630578715964833800) (lf 13356277955) (lf 13356277955)) (node (lf 15772475619) (lf 7969930273233320935450) (lf 15772475619) (lf 15772475619)) (lf 3473785)) (node (node (lf 88859811120685952352403462) (lf 8412553061706957799468) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 972891882010476680) (lf 7674638242969750470664) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 2007267) (lf 936839989340799014) (lf 2007267) (lf 2007267)) (lf 1117004867103031372)))) (node (node (node (node (lf 1335429) (lf 136348770959472) (lf 1335429) (lf 1335429)) (node (lf 1400875) (lf 1116987273641852972) (lf 1400875) (lf 1400875)) (node (lf 44535388921869) (lf 765688905285664780) (lf 44535388921869) (lf 44535388921869)) (node (lf 136905573990584) (lf 7674728341350577111096) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 112711552966797) (lf 12214730806) (lf 112711552966797) (lf 112711552966797)) (node (lf 864788446912544912) (lf 963872582355566650) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14295916691) (lf 792718200033984532) (lf 14295916691) (lf 14295916691)) (lf 3227943)) (node (node (lf 47830836371475) (lf 85769423487004) (lf 47830836371475) (lf 47830836371475)) (node (lf 66524279119913) (lf 9150593984532266614870) (lf 66524279119913) (lf 66524279119913)) (node (lf 121510733373595) (lf 7231871356900223533078) (lf 121510733373595) (lf 121510733373595)) (lf 3539285)) (node (node (lf 2617548835) (lf 1035930175722176552) (lf 2617548835) (lf 2617548835)) (node (lf 14295867589) (lf 5903633718300100444168) (lf 14295867589) (lf 14295867589)) (node (lf 15504007367) (lf 7231871364596804927524) (lf 15504007367) (lf 15504007367)) (lf 14362435670))) (node (node (node (lf 4630585349) (lf 12080021544) (lf 4630585349) (lf 4630585349)) (node (lf 8633913991695749628042) (lf 1008905280094470196) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 130306155323533) (lf 6272586616372495335436) (lf 130306155323533) (lf 130306155323533)) (lf 3318163)) (node (node (lf 1187975) (lf 126456722931776) (lf 1187975) (lf 1187975)) (node (lf 12282388627) (lf 9150539929242110165056) (lf 12282388627) (lf 12282388627)) (node (lf 9003002018649834406084) (lf 747687700647411732) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3178801)) (node (node (lf 50031738740763) (lf 7896026204447548293148) (lf 50031738740763) (lf 50031738740763)) (node (lf 1414162721943142426) (lf 9150612004428334268512) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 8265136760400524181660) (lf 6789122479731647971354) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3424613)) (node (node (lf 55528894275619) (lf 981902372551442472) (lf 55528894275619) (lf 55528894275619)) (node (lf 12027736550504384708614) (lf 7453178234893030866952) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 129758144512202) (lf 7305793448880598712356) (lf 129758144512202) (lf 129758144512202)) (lf 1053928084040663068))) (node (node (node (lf 319495) (lf 105564659515436) (lf 319495) (lf 319495)) (node (lf 130303739076749) (lf 954863184077553718) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027448523) (lf 6125057699778824273932) (lf 14027448523) (lf 14027448523)) (lf 3162383)) (node (node (lf 5435957257) (lf 119861129461846) (lf 5435957257) (lf 5435957257)) (node (lf 134152566751396) (lf 8486484170782192386124) (lf 134152566751396) (lf 134152566751396)) (node (lf 14430134423) (lf 792726996127137812) (lf 14430134423) (lf 14430134423)) (lf 3391803)) (node (node (lf 15944730714125) (lf 8043735265026314502172) (lf 15944730714125) (lf 15944730714125)) (node (lf 35737953509409) (lf 134701180551188) (lf 35737953509409) (lf 35737953509409)) (node (lf 123709890896033) (lf 6494019610548032061466) (lf 123709890896033) (lf 123709890896033)) (lf 3482023)) (node (node (lf 1026919682631049378) (lf 8264952087519248678956) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 14564253833) (lf 6789149491433807593480) (lf 14564253833) (lf 14564253833)) (node (lf 13503521126143398363182) (lf 7305739406784581795878) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 1116991672963498036))) (node (node (node (lf 614411) (lf 119858847760436) (lf 614411) (lf 614411)) (node (lf 11745452199) (lf 9150449853951027707962) (lf 11745452199) (lf 11745452199)) (node (lf 15101206735) (lf 7231952416195958210572) (lf 15101206735) (lf 15101206735)) (lf 3162395)) (node (node (lf 1543675923) (lf 126459138850916) (lf 1543675923) (lf 1543675923)) (node (lf 12416639143) (lf 8634085149367948017748) (lf 12416639143) (lf 12416639143)) (node (lf 15101272279) (lf 111058056986644) (lf 15101272279) (lf 15101272279)) (lf 3342663)) (node (node (lf 53330676293661) (lf 963864884028997672) (lf 53330676293661) (lf 53330676293661)) (node (lf 13624729795) (lf 6493884492663606050824) (lf 13624729795) (lf 13624729795)) (node (lf 15772442787) (lf 7674584212968361459744) (lf 15772442787) (lf 15772442787)) (lf 3416479)) (node (node (lf 1035927981061849222) (lf 9150449846254446313516) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99740291179273090748661770) (lf 7674674271766769500168) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1728691) (lf 7969822195638356869162) (lf 1728691) (lf 1728691)) (lf 117657073221718))))))
set_option maxRecDepth 524288 in
private def p28937 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3e86705820d17f919fe3bd867e9f3f01e406b824900860232091c0ff02453e7601883b09f37020c7c54f998c5e061a7cbc03307613e561e684e28ccb11a42d340bb8cca02ea7c9c04d1cb53b3602680631d993e460278e5a9f1f013c73e4f8d809a39f2230c0f908c2033a7c5c0f91f0f118c067412d9f0e04b27c4c065025e3e1e00e8eae9f0b179423b4f8381da05ca7c0c6f50c8d18fe02d807f0c7e3dc27bfc15903253df612082949ef71d8c3a44f7986ea3d9275cc2731d713dde37b87038efa1c0a32fc08504f2033a20ac087082901c602d80bb0cbe1dec3238071000e1dfa77ac05b1eed1be605d8ef50249198e05d865f0cc61dec3b686470df23dde03780090775106604384189eeb019c13d80ce9e3301d478c81869ee700e40484f7188a6016c1ba83bc9edf016c1de4f6d8e1611da334c66901753dae12082a29ed3016c0924f6786ba0a7a7b2c5b308013d8e78b870e9d77197c05d477f9d7607ca3b1c77f0ec617d27b0c1a904d13d7e02d8209007a01b27aecf170d853d6e75b80749dfb18c40c14ecb86ba0a92351c05b1dfa1cdc35181f10022001c7654efd80b6193c33d8efc9d9f02ec76781869eb30d747abc241053d3cce1b58f329eab0dc422a8edb802e02ec76d86369ea71cdc35a4f5180ca136409746f18eda1bc237fc6e90dfd3d3e1b282a49d533aa479346618cc202ea726c0bb08ea393432f4f4d8076016c06d815b00de19b408a4f4b9e320602775c1a71dd53d2630b832e9e8f01940964f4580b6034c046806f1e873c5c32b4eb380ce3aca111c07d04452b46144828d15a11b7e3bf86de9e831d643594f3f84b20a8a79ec0f505493cee38986e90cb93ce635a87370cb53cde13d82a49e6b03ac12c829e9e1b020407582591e193cce12c82a69e63221c46c8113106d3cbe10c8f2d8d9a1aa63af86a89e5718741974eb384f63aca396c77f0e591dce3ba87728ccf199c05d47178efe1c5a794c2ad05a139de156833a8d5b1ab473b82949e4f0ab4167466d8cda1df43244f25859a072a320c0e70c813c8e09d8f129d7b019475e4f2186ce398a789c2ad1e253c7e11280bb1db61aba78ec77b0d593c6e1ae82988d3f1db434f4f198d1e3c5e3b6864a9dbf017c1068ede9e2b05640c04f13859e3c4674f833a8dbb1e0436e4efb8d5e3bec14b46558efa1952787c5891d8317d4760873a9e1b014c0504eff80fa017c0d18eff044a1a74785c77d0d5d3c260c7836c9de3017c77f469b82ea057405d808f0cbe1dec329464181020134050463f8dfe02ec32086688c6b1a6c35186350c7e191c37e8ef09e0f198c05d4ef19de201c2782c0bb077a198c781c76d0df13c0635187370df93bfe0d181f29de701747794efd80da00140914efb8efa1b0277cc05d02453bde043845f019d3bce77980ba8cef1db433b4ef58cee1db43314ef38cca39b409146c58c7e1b12778c009077919ce3bd86729ddf017401e80db1ddb01b475bc0bb1d6e191a775c28300ce0bfc0fd4ee98eb21a12773c35d03013b9637a868a9dc70d9c0c94ec79d8e1a6a770c17902453b7e01d806c9dbb1dec34d46818efa1a0237ac77b0de93b6e3be86609db31a2c0c14ed780fa09b41af80e11da13b561ae8ed388a23b460c080bb1d9f3adc345415581060552766c0e700ed19e633c87590d413b2e091806d1d9319cc763c77b0c8d3b163468ec38efa19b2760c7810ec1079e04281e69ccb021c7324ebf8c7e1a8a3a7c77f0e9d3af6180812c9d771a8c05d863f0ccd079e140823a83bf077c00f81e682af020c0ab4eb9834607c20abc10702ad1afe14a80bb0d7e3ade3bd865e9d6b019c1418eb3834e07ea758c02100660772757c0ef00ed3ab604181568db7181c1cf8539097d190e32186da9d3f3a7c36e461f8c0e13f430f4eab836206cc3004e8d8a7a3a320b1c13b02c53aa63b886c98efe1b22753c60905660b72752c603064e187a751ce6700693a86301849909fa1302369c7810da53a7e3c086c68ecb123c25b472b8eca17d238cc7750e311916322872b0a213a76289833b1d371ccc39c86e48e2b1c5474cc7810e553a5e0c785609d2b144c390c5f50e5e1dd43b244d189a21c543c087208d131a24365c7750d953a4e24985129d2300bc01885809d1f14f404b818d02dd3a360c5809702dd3a2e2fb8e449d130a0411b4e878a72173c1d58444892f123c24b86ed8722005c376877b0c653a1624684b49d0706ac0d483469d030d1c04281a9050208e273fc4e109ba044273ec06301e201da725c37f1c9539ee043846506fe106273cc69b1cef1dec35f4e7588d213842a64e7381860652738c4e30a99000600480050002115426683bb024a39be37d8e6d8eb219e2735c59f0c0139a606380cb0069399e0d581ad0c01399623384189cc703bc0c94e618a6a112a72fc4630a99397607781949cb703bc72cc06300ed395e29a844e9cab174c3124e538c06187a728c0f506d60a92727c4750dea39363bd870a9c97021c23284108abf157c3124e49832a1564312442b810e0de4215845f0821391e0ed81d50069391629e86249c8706bc11b473d8efe1cf2720c5d31c7f14d43124e3d87f6145a71dc47f090e033a71cc10f02a538de71b8b0109d22c7271bc4eb09da2bda71ac49d093e00d2719c1af04fe080a718c4930a2138be18b83211321) (q (ReplayFast.packedGroup 6 0x89430a84cb066e069417886430be93fde0768ff5887602927f9cf5304493dbe0d0803d1edd3fc60ba815b00760d8e1b18f4a9fdf3b34636824510aa20f47f6c5cd04c93fae02181a11e73023479c82249fc305ac4104ad180fa090c0d086ac8d8309b45688c6d048a035c3608fe117ca085c6f0836718da00e466c815f011a195c32986771e3a089c19a8fe306b603047f4c1931fcf066c7f2c53702e13f8e17183011dc234827f0c0ef19b2057c020808d0ca63c7411281a11e32368a360cc6d01ae09143608da319b2057c020808d0cae3c5c7c8806d17c93f3e07b819496db02343c086568d83035c122826d00fa068411286ad1e161b04317829695a32b445b68de1042e3b345f24b6d9f9e368c5b6836700a603a47208fdf9fb23f560b486249f9f084c7c98be495a33f3c568437d9fa618921bdc37d06f618027e9c05304be110c0524fcf9f9e378466c8f4d1b46014c0748b6d1c8205640b48ecd17ca037401d8fd300da348432783050d8a0b747ea8fdd8c4a3f66029825f1fb202942e5886d051e23027eacb6d00a639040b4826d1faa00bc73384df025d3f66029825f014a172c4864fcf85c60c046908cd91f262f9406e803b1ef301b47648ee095a33b345f28f79042e37841b382131b46014c0748b6d1c8205a4312825f014a172c568886c9ef33b345f28f791bc23f3c66c8da31fb237827edc5e508ae11da7ecc03b01ba01b432786c50c923b0c080805301d22db41368e4102b205a408a82c71fa634847a38133005e3f547ebc54303353f560298b6d06ba0a5431282410b2207927e9c03b01ba01b43248ec30202045432786c50c8e19fc339826d02f23be40928145061e132428782991cbe179c6f74fcf9e9a33627bccecd17ca03747b98cd906ce0c340748193033605647bc8d211f0b150c0994f79807604040bc806d0c8e19243398ec31df2049408a82ab0c2a0b3c17886d30d8d3dce06e826d007a090c0d08f6f844a1e043584f659eca3da612f86249ecb03a47e780a49e9b09b412180471e8b0684166822503961a643584eb79d6e3efa78cc04f1cb13c0634f8eb89dff3f446714eef9f7e338a75dcf0107791e0678b806c8eff016c78c46ad84da1ab234dc05f0efd125e06a869a892b125424b477d81ca3e1231fc4590c7d18d603086348ef705dc777477581be11d23b6c07f1ec91dae03f8f788ed304047a6475f80f23d12091c1770245118603484608ebb05dc7b4475b88aa3dba3acc0791ee51d561398efe80db016c036407380b601ca037c05b00dd01d602d8074828701ec0a141f180be07c2048c0790121089603e8224828b01ec0a2414980f605221dfc061077d0ef603083bc811b01e404643ff80fe0ffa1ddc06107750f0603083c083ef017c0fb41f380be07ca0fac05f03e9049602e8124824f0174093412980ba04a21fec07f07f9023e03c808e812701e4049442588e61092114c07d0451100603f8400844f01f4113414780f6051a395c7750e551b5e3ba86d68e7f1dd439f46398eda18e234cc76d0d3119be3b6866e8e731dec75d46338ef618ca380c77b0ea91bae3bd87008dcf1bac37346d18dd61b4235ec6eb0d791aae37586aa8e671ce4399471d8e721c72384c7390e111d4e3af87528e971d7c3a547078ebe1c1a3a0c75f0e8118f63c0863c8e9b1e043a647478f021d1a374c6e90eb91ca637487288e271ba438946f38dd21bca39bc7370eb51c9e3ac87268d231d6434846378efa18da377c77d0ddd1a5e3be86968beb1dac2fa47678ed217d23b0c7670be918f63b085f4802f18f400b463b8c76005a31cc639002d18de31b80168c6718cc00b4f4b81b6016c7a54fd180b605d406e820d0076056c7a54eb980be3ae2770c10500ba3b827e4c1751f913a260428e888823021c20840a9810202a2052c08101490b7e30482de83f7019c0fd4413810e104a20bc087082d080e033820283ff019c0ff41fd80ce07f2100c067040108fe042823e846f021411b4239810a08e211dc0850475390e0428e42847b021411e44c18c0e1302099c0650265028e04080a28143020405040a78102029a098c065026104be032812e8b2b18142ca44c78c0e131a261c607098512fe30384be898b181c26242dd8c120b72170c60905c10b6e30482da9c73020c71c41538106054a0a8c08302a138ce0338e329f6737cc22b845d1f651ab635682249dbf05d41b18ede9f9f3edc0f24eaf80ca3aba7a5cf4b00d93eae1208faa8c971ac43b6864b1f7d3f365cc815f17053f2e03e8c6d19b20914080815f044e1a140a14fc980f604040ad81429e33154478c4fc78afa00d276fc0dd02b63d2c76f4fc582d23f0e2e586249f831b3435dc75f0d753efe06e8ede9f7b10fc2af4fb78b9e1892720c0e90102028c0508e41032901de0328c751b1603846b1807b00be338c020807701e60f841f68e051c06380422a84230d353ed62e982628d6b3edc0ae815b18511abe11286af0d6a1df439b86c10cb60a547da808c9f7709141218c62825b01940964eaf809a3aba7dcc2c706553ede62c815f19713ed61ae8f7e9f6737bc1ed8dea9f63174c2224e5f8aba397a7d7c62d030d3eb60ad8cd89f570b1c0ee4fa98ab606521e7c069079d3d061068fa88d0b3d043424fa981ba1a8a7d1c20b1f453e9e0bc8fa585ce1a8a7d1c20f17e9) (ReplayFast.packedGroup 6 0xc341498bbf1a8a0d9c0cd819302b2329c1b0803b1a1203fc7b98fbf0c8e192478e8ec304523f7e78981149fbb06946ad4fdb88ae38627ecc7391db13db639c8f6c9f9b115c70445f58dce17d27e5c4b3022d005e357801703493eee0ba86b10d663c2c33b8ee90d2219840a2818308a2143c2a7854d181e132422e8125180e13845d74fa19e16198478dc457181d33fe67d845719fd005e0ba81a304da005c07380ed1732302c0ad81010d0a0cd406080e102ea3c6c1ad835d030237ac2f28c0e9e370b8c18081cd175d37ae060826d0d261a2c3628f1b1ffd005e0d1826d002e0894121824102f63b345eb80530d82028200bc0e102ea1acc3488ecd1732056c0808181002e0d745eb8fd90b862152357c1a5034609b414986af1bd6316412280d7044a3d4c32d8ffa9bd708341058205034609b46f58c8119de091406b815f00823ce26f5c26d1f4208947a9865b1f76039406b8deb07e62e0a7ddcfcd1cb63e4479080371fb6318a7d0c2451f763e445c14deb98163e446e346af841a3f2c196c32d04163e4c7d0432d841a08141b380e91d9a064c5ac8fdf17ad0a4e0d281a300fa0a4c06e832d1fba0cb414981a50d5e030480581a304da3f943238edd1ffe07c41718deaa01709b41b38fff0c8e3f927ffc1a31dba3c747fec1f104523fa6171833506b53f9606e8fbf00da00e461443b78b2e0dbc22883b719123f1627083ce96d3068c13682250d623c5c7e246af865a0a4c0d281a30d5e30a45b482e31d723afc3278fbe96d30a4c1968b688d5f0374136807d048a00e43574fdb82b202325b4c1a516d23fa46f5c0dd034601f41ae86ad1ffa090412290011e8e00bc00e8ffe96d30d9c7f44b639fca064a5b0c50f02b20512342c1430d0a08a233cc33502850cb619682931ee635f402980dd034a068c02f826d00fa32e40808fbf0076191c3248edd1e3a18cc76181f11de20894114856b05c6184c12083370cf204541be82c709963434361cf47005e077233cc159026e028439c80ed0c97365c22b8d98865b0a4c19681a489233b1c75c443f81ba3f6a1bec1150922045a196c0e9065a192c0298b690d8609040508169087e3afc3278fbf20162d841be443f80a603a43618241014205a40ac80a509960cb40d1826d03e20b8c6f5843f0c4a18145b186791e8d402e06e8fbf00da00fc67b4deb834609b40f882e3099603746f58fc50c92193c76186c5200a3264080803b022a0c3c2f3c5e7053140167a3802f1fff042416e81dc9f8b037403a4deba00a3d1c33c85cf0b261112361c0dd034609b4361822506ba1ac478b900a96d3014c7b981a300be09b403e8b731c8233bc0ac8dea8c970cb47b980e9034609b45b48dbb10aa3ffc3258ccb04823efc3238edd03e20b8c7a3801d1c823f14052432d81d2068c136830d06ce066c0c9853702b240247ec900b0c8e3b740f882e30c4a1824301832ca01703a47ec8193033614dc7df8b610c4940260d1805f04da01f43258243199637ae0808fbf0076191c3248edd1e3a18cc76181f11de208a42b58115022e184c19b84919e4e124434cc63d0d8d192e06e81a304da3dbc112864b1995072e34c869f039607c416382e306550d861808f8485270d8406b8deb18b22e0c7c882929e9b0dc41de429381ae09847dd8c63052632047a68c2885270d9c42f829310dd37ae7e581a51d9a37ac8044fbd81463ef40cc4deb80a62d6472081690c4a097c6f55009834609b45eb8243044a1ac434f81f105c62e641368bd70486089435886991e9a011c5fe81cb058e0d9c1955007887e0292802ce25099634da7ffc4cb1a2a3d3464c4361834a068c03e83611ffe3f7662c82451fb93fee62c86b51ff632e27ffc1a304da3ffc5c18245200708947a9865b1f9b2e0c7e68ffb17313ffe0778f191ffd400664084cb186d3ffe0d18fbb1df6068c3178ffd80fa2b44356824518c53fee020808c9fbb1ab43178efa86c30d847e5cecd17913bee1368efb0449005e0d1826d04861d5400b82248d83029429e816c86c3069476686c117322ff47a68bd706c209046f5c05301d202840b480a516b218942e5885486c3068c03e83610d591b065cc80e906ce1b04120824317ae014c050816916b203a47ee46c186ce04040d1826d044a1d545ac80e9032605640b480171fba2f5a00bc1a304da1ac434f81f10c261a643378f5300be01f400b4679805e042416e81e489970b9c0e6ceb90cf23b8200bc047002e072c0e681170ad60b2c1c6858709223b020d2c6c11b0e132c6f58be5042e038413681a5051233640ba815b00763ece0c08f2b8d1e3b3e78b806e834b33647d68de1034a34841808def807605d403787690c9a0b1c3488ee70655069601d8de100de1da432382c70ce606947f18f2b1be1069633981a51dc137ae1f98def1f9637841af80e102ea09b403e8fb307ea0f846f88deb0aa201847674fcb9d9a0c347e54ff9820a05d432b86530cb219dc33f86911df2050c0c082e31fdf0cd41ae835a9f9709b40708c6d048a05747f5817519b23f2c0808041011a195c329866f0cfe045c08a8145091e3c9c32286c689971b046c38fef09962f92238c6470c9a193c39c86910d8a061c23882989fe33c5c03a46c384da01f414a86ad0d86001c3c0464382ea056c01d8f4a89973fc466c41a5820a19cc78e875d044e))) (q (q (ReplayFast.packedGroup 6 0x1a4406b807d00be005c357817502ba3ee40c1866706fa0604049804506be11b470e8bfd07ce389203bc1a5002e01dc6b4820b188e068c1b1817b01c20d7c1da8bbf0416068c070807d06be1ab41208ad11aa209bc6538fbf0c9a193c34886c5053206240768d710bca35d20c4c053014205643168188876b01f435682410c822b446a8805301ce1b021b1c077188e35140d280171ad2082c7c98bbf1ee6354402981a304de329c7df86471dba3c7475c822505c60b9c12090051a1101de0d280170d5e01dc0ba817b0d6a320410580e106be09bc02f8ed703021a3c349869f0d8a3bc414c85d9191d01de35781a5002e3b3403b820d1ee605d407081a300fa09bc02f836306be3f443568ccb0482014c1da80ed19f611c46f543b586be028405281591dae3d2c67f803f087633da1b1cedf19dd01de5fe817500ee072e0ad8b9880ef0d7c10580e104de017c76b81810d1e1a4c34f86c51de20a642ec8c0e802f005c03b8dd71aca37ec63c81cb1b1a0ed45fa836319cd2dc633f814486c7057406a81750202402c33983631bdd2da6804864c876b31e46eb82731aca36340ae80d506c2339c0b580411bae09cc0ba81a3020236d4027807b00be402c3398f1d0c661ce4112824110420d8c1da81251a563af4412802f03da07842d48834876b0ed470983db1fb638521b1c2e306023be46954361848e3faa0e5cdfb1aca31e40e58bf519ce09cc0d1815f06fa090402f830d06c608246da8b7106c234ac1808f47005e0074085810903c2163c3004361820201ec0bc803901a60d845b48e1486fb00e40698f3886c7057c080803901a6068c03d827300be01b432386491dba3c743198ec31d723bc411282290c2615ac123833706f9072e1b380ef1fce3c8203bc017034a09bc0e580771ac6311c0d18ca701c205840208eb680ef01dc7e68c7500720574106817506c5403e15683389f9b09bc0d18fcd00723ee27e6cedf185101de7e68bed02f609bc8078d271d7a007403b500f9f9a31d45f6900f008a0fb4700500f9f9a31d45f680e1201e08146d5804f07e638140ae8e5901820fb47fc8e01202f108c047500f9f9a31d40ae817b1fc13f360d1817500f60384137805f202e00dc8079019048a057402082250d663c2c7a986910cc2196c0c1809308da3f3467d50098d22402280ccc2900920fb4643501782ea01ec0708fb917060fcc6469017186e3af407e8c88a02f0fcc646817500f60414644c3ed07c2321c7aa8c88a01f2e0c0208b989f9b03cc72c4fb981c2057475bc2451e71072e0d2826f002e072c6b18c471a8a068c12280d7044a1ac478b8eb7177e083401c806c9d6f3e447908d5102b23faa0e5c1a5002e1abc63a8d8b03962fb401c820d06ce035c137806d0c923b0c75b8d2706023d1c67180fd02be3ee408a4eb7807201b4323836700f6017c0bc87391f9a38142f3c0f70aba066a0e5c36701ae09bc7c88f211b5605640cf8249040a010c04681cb0cad06966ad81a51b99005e76680171bae35946fd8bf500be09cc03d85e71b1a05d406d8eb71c2a339c0ad900b0e72386422e83d91c25402e34590099dfa060275bc0db02ea3ada7f9c15b1bdd3f762a881829d6f01ec139805f1d6e0d827d0c2d903c53ade01d8ce68bcf359403d8dfb0346017c1968d2b19ce05e4082803b0bce2da61ec83ef07ca384c70b8e11099a0dc431dc1251cda18ea5b0c0e90325179e139805f1c2a037c1b0c06f0c8e3f6c39c40179d9a005c6e68bed19c6358c080803b06c2362c0ba815b1f7e191c324867f1d863f240a28115022e0ab419c848f0dca1ccc288436186c238140768d6302020d9c1968d2702f23efc32386730cfe0494264855d1cbe2d840cc436181ba358c03d826f00be0d846c581751f7e191c7e6873886c303746b1807b04de017c7e6832d1a4e05e475b432d86ce03a4149c3610335005e7668fdd00be068c1498017040a08345df86af065a179a36bc2411fe5179e1368bbf1732056c08080e117ae014c076807d1f76179c1124017852603b47ee8ecd061a1b5c14980ed20163f7400b817b01da0c34804805316d2179e12080a1014a10f40b642939fba068c02f8ecd201e03440748293041a2efc6058bc9173205d40ad826d00fa3e84112828908df06043458f1b0e710a4e8078fdd1d9a0a4c5df8d71194e0344060826d1f7e191c3278fff0d8a0d742f34293a01e03a41498fdd08de005a809c35d1ffe191a6f5c0d100e911be80b817501a2068c02f826d00fa0c348049013048240644108097108e11bc0c1846d1eb511be068805f04da01f43458deb08de1ce280cc05302b202a442a85cb0b8a15fc2c781e085270a4c6a250179dbe33ea807cfdd0346017c136807d1d9a403c102820d17ae2efc60580530d5e05d40728f1b0cce3d4c1128241051a029420d8f6ca02b399c0f0500f9fba3b34186900f0daf2efc65381a304da00ec7df8f730c8e19246a88edd1e3a3b0c02981f11de20894114861304823c4c15880a10676056437081150dae03fc179500fa0163f741868017201e014c804501384da0894808cff10d61403e0ba80e102f6068c02f826d00fa403c4109011044a0904360501180be1ac47858f170cc23efc67f500f82ea01f40ac815b014233fc1208f1ea0133dcc804815b199540363018624a0173f740d1826d1d9a) (ReplayFast.packedGroup 6 0x1efc1b0cfbb06c11efe1b281cb003305e413e8273034601f402f8df302b200646c6866086c3361c14f401981022d6413e84511e36033c60580191f79024e13e8273190e022469580931daa31b41b08ed902d61efc0ba8f8f1af91efe139836100c6068c03e805f1bf6013c7738eff0d1606041ae829f04822dbc11287bf1e16033c22886609dff3c74777cf6b04493b9e13981a300fa017c65c810100820fb41f983e11b26365c7aa8d949bf735f46dd8ccb020201046fd8f6b01193b667c78d7d02ea018c13e86a11af93b5675e801d1cb1196e3398ed8812734ac02f81a304e63adc0498c6d00c6196c6f7c01b1cb1196e75b827d04e6068c03e805f019e114439c86610d163c2c1148225066a090476a829f1dce3432236cd15099636ea049c08904fa01f41b2829f0d6a090411286b31e163d4c34886610cb63fec046809303060104022846d19ee0f9c67d4c8999320e346774c8784e6068c03e805f1bde3e3462c8175185204041f683f3190e32340248c889dbf09f41b2830106b51a86768802904fa09cc0d18f4705c63ae434e86a11e161a440c08f5904493b5e2cc8f6b0ea93b56139807d00be033c2288f070cee3b841c682e31daa363a768c27300fa017c06784511da2390276ac0cf1daa0d6a768c35d1da13ade0ba81791a1937be031827d06d237bc7c7819b1d5e318c75b8c81040e1e1c765c545019d3ade72d801d1d79390613981a300fa017c78386670d3e3d4c7fe4def9bde05646f98f93186d37ce1b4827d04e6068c0bc81050d0a0cd41ad82e31dc219d46c6c29f1e16361e12082249ab709042288f1e82470584653404784e6068c02f8123008e03fc33a867b1d863c2c75f8115044a070475c4c6d81121ad25b4c1590c82072e0e58bc8834b005c6ad8d8d17ca0694636803901a637cc7208d8702ea2da40374e419c2a005a70cc29f04b6189270ac3691c1703d463c4df382b205746c380f51bdd373613a8f06834b36345f2801701d6069413e8dcd1e7e368a6e6c27d042a3d3c6f04cd984fa3d3a33cc065019d069600b80eb010236345f28d5b1b9a06946c38fad04fa19e401d8cd88cf3036c0ba805b00f63d2c036835d0c8e3c5c339867f0cf234840828ee11fd2050a33cc065019e114478382751be5069600b80eb1b1a2f946e68d5b1c1619e46f0827d06d2384c6d1803d034a02bc66c8f571e89384e1b4827d1e69069603686491d86336408081a48cf3382c6c68be5002e336401d86791c23191c03946799ab604041b586730cfe09f41968fe31a420d6c0bc86789c17005c0758e0982b237be1b481929b1b37346ad801701e23b346368d651b0e05d40ae827d1bde36326fdc6570cb219bc3488115063606026f7c0d50086091c04686590d2237ae76581809b1b3e3c6d14d6581e234ae13e8cff86d20a9263cc27d05492dbe12d85c50bfa06b42b882dd03c52b4613e8f8a8db709f40788f3e8d8715dc2e246c189f6126436d43638aa211d209bc371077501de37486a4802f01dc6b28dd7002e382c1b18bf51f4604da356c64700e904de6fd8273026e037c70a83d91c2638642cc8ef11d7e193c673803b00e504de0d1827300ea191c3248edd1e3a3b0c778822919ce00ec02f81371c26166470c4137820201ec1ee83d907a6385c70a8e111fb612cc39c8137022d0d8e03b8dd71bf6068c139805f1aca0d8c6c683f31c2a038c0ba807b07c20fd47098e1708aa154433087391e161a2c1128183048205640ae864118f111c632a868c86c701dc6eb80171c160d8c1038f911b690d8e03b847106c631e406c83f31c2911c603b8dfb1bae3594139836318f2396c0278ce71b6a057c1b0436380ee37ec00b8e0b1bae35942658eaf1a550b3602381a5859a045203bc1a5002e01dc6fe8d6306c6362c23886ad17d91abe01c815d1e951ab61af8efe88e337f4238820b1ac6362c0ae80891fc111c67668c74871b0b9c770436380ee0d8c06b80dd18ea3e4c5f64363834a005c03b8d6306c611c463a86ad016e37f41058bed007201b43238edd0dea09bc7d38d27071a00740978f47099213841718e0303e200541dd438d9bfa082c5f6803900da192476186550c8e3b741378fa71a4e0e340f8819d0022067c6d58ce317da00e40af81151f560232356cdfd04162fb401c806d0c8e09bc7d38d2700f6017c39c86af003a1ab409746af80be09bc03d8dfd04162fb401c806d0c8e1ce42288edd0cfe3e9c693838d03e207d400885970d5a04bc01883cf19c6380c0af8455028a38142878e5e8d5b1384701845d1c110e365f6803900da193c36286491d8637f41718f4701fa338c0af8115059a0e346d5447180ee06946b1801706c611c2349c3050c0117662348fc488e309bc6fe820b17da3e9c69381cf16de3bbc72086470c92193c671815902d23b7476186c5020200ec08a82c7059a36ac1c681f1033a3d921dac5710b890e3616382e3061e3df436141cf80f6017c01b805300aa01b46718dab1c021924080819f059a3b0c34b863702320e340e74363802e01dc6fe8d631f2631d472d8037009e338c6d5810102be0924166808d022a0626337865680ef06940d1826f00ee091411286b11e2e035c044807d002e06246b4820b0d5a0d741af8d45194e3f940208bbf1d6e05647314189834a068c1378077048a08947a9865b0d66)) (q (ReplayFast.packedGroup 6 0xee613e835b068e3a0c15a81e28597338c6b1803b00da191c33f82cb18ea057c1dc8d271ef20bac23643b986ca0c0476f83351f92362c07a8f8503350b2e01d806d0c923b0c323867f1ac604041b2827d1e6a36ac1dc8115059611b4693832d1dbe362c19a8fc888db00ec03686470cfe19cc0808179024a050c0a283390dca1ccc71843b981d60d940ac815b0326362a1bec0390ebd0d8601c8e6d059b1934037429381d60ee212dc19f1ebe3b1c0f841398032358c0d2801717da04e41498dfd040e36ac1f683f30db6380470283e107ea31d402284231c06381c12d808f08aa0dc432b865d1e061bc438983bb0722139c23a429384fa03c41b28ed51f1a0a7c6938ce318ea34ac120804102be362c7fc808c827304e45f6425b82be338a09ec2b305b504e66b18ce31aca362c0ad8f8d1fc1024e08082cc8033069400b81a304e6006413e80930272311c01c813d041e35a41b2806f0c8e3c7423741cd81f20a9209ec03904e601b43238edd1d723bc41718597027a35a41738d091aea16646b784e108d204c401883ce827b09cc13e83651ffd04e6049827d027208241078d511ad20d9479a4139812604e46b48b6f01d6020413e82731dba3ae477882e71a1219e42348d750b3235ba09cc0eb04fa0d9479a8d5104fa09cc7ab8f6e812709f413981a3012605d40bc813d0412083c09c81cd16e636ec6c78c8101ea0da414f824104b60df431281590ab206620e6c09302ea05e409e8209041e04e413e827303460d940e68c590d6a0d820e6c365012605d40bc813d0412083c09c827d01ea0a7c1208293034609cc61b837d02be326209cc1391b76384c6c7413d812605d413981a300fa017c0e6846d1d6e316401c806d0c8e3b7478e8ef10452165c09e863306de36642cc85d91b29192e23483ce88db11b40e6c09304fa09cc0e683691ffe1ab21dbce131b8d0736075808102ea02dc13e82731d6e19e42348d991b2a166431a8ef082730d9413e8f351a2a0cb46be409384e6068c03e805f012604e410781cd190200e41db80f501f2363c712815d16d238743258ecf1e0d192e22a83d31c410ede13e82a504fa0da46c7815d1ed60df20e6c1cd06ca09f403e86a0839b336407c836504fa07341db815d06c30d841be43b781f203d432541cd991a115c6474139812609f40e686d7181e03e46368139007200ec6144139834609cc808822900fa017c03686470c9a3b7439c8fff0d223bc41ae864b0d5e060409c83b70c6531b61399001190e00e4357901300d9303e0d18273202208941208b5d84fa0a8a5acc0291e8d1b5e049846d84fa09cc07a83691ffe191c036846d00722d745ac41cd834609cc8088229066a09f41b28edf1ffe0d6c32382e300da073401c8c3688db3d7c036803918c5024e13e8c6d08da193434880930412083c607835d06ca36ec6c78f151e19024e13e808101d609cc02f807d08da191c39c84510cf219cc36b8c8701263222643cd0d1f4e363a36bc46d0c8e09cc0d18f1d044a0904075827d06ca0a7a236c0eb04fa3d7c236820f181e0d9479f8dba88db3d7c075827d00da00dc01d8c871e7e020413981a300fa017c2368d7d00ca033c768845102b2199c36b80a0990f09f41b28f35199531b61b4827d181f03ac1524c07807201ba5b7c64700da00ec6534b698072108c03786b39e86023a1dccf0d04b2014c052853d1e6605b2091c5cb0b89024e321803b02b601b432686911df900660d2801700322efc07880931a123b546b48123040e354465383ed07e6013c36d8d6d1ae20fd41f08e5b188e01142118d731ade35140b0808f09660dc432b86f10721048e078827d054a03c4031827d06d2048c06784691aea3b5c6b74123994e35140408c4702d605843dc409381e209f4049817719fe3512049c09301e209f4152827300fa017c1b483651a8a35a41038d5107da0fcc36d8d6d1ae20f841fa8c47084635bc6b984550aa23932049c0f1012605dc6958d448127024c3598d45024603c4031827d04e6068c03e805f053e329c12080ff044a1d543588f0b0b2e19dc330812508a213241dc8d6f079e00b476846b3824603c4031827d1c821144067801b1cb5048e1ae836906ca35146b4818105ce3c0434740938d6605640498c47024603c40c946b382b2024c62383690247048c6a2409381e209f413981a30c82090411286b10d3e3ae41738f4f1ad1006613e8273034601f402f801901e203ac07a80f917062f24605815d02ea024c78d86a18cc23c2c237c22506c30904150409381e203e460580f5179209cc03e805f06ba11ba00cc27d04e6068c03e805f012600645d780650cea2ff43598bc902ea1a841038bd716d22e0c0ae8deb06c21a325b4c0811e6a3c34067835d02b23b4a350c0930d662f240ba8019175e019413e8b69170605743504b6982ea09cc0d1807d00be020476880cf1ab62da2359c093034609cc00c8baf0cea2ff4032827d06d21acc14f824120052d661b4827d0336064c29b8e188d670da413e80811c26033c5eb820708d2303c60385991eae1d5233ac3651dbe2e6419a82290d663ba47e482931791006613e8273034600645fe838d0cea0d867858eee8033041413e8273034601f402f836500322e0c5ac8bc902ba0d825acc3650f7f3dfc6f9401986ca041413e8273034601f402f80191792) (ReplayFast.packedGroup 6 0x32ce29e844a994332cc650815d18451e2e3c58f330f6d1f6631387d89e6b12042254f338c4e1eca25fc505097d3c963a086cc9e430aac1684d518102020c6a844f98a6613e278fccad02ba306a6f7c0bd1bdd1fce3dd813b0fe53c460e18ed69e03189c3e04efb8102020c4068d518a6e063c0b7478b8f163c340c787a18f4a18b43d9479f87f614423c5c0c5005607ec3cf8d510f063b44194878b0f221e1c3d0813b017a006c72c830d1e023c441b38efa9e2308247894f018102020c5bc816106ce2ed26a8c7830f3e3b44194830d0f1e35443c84ed1810e020c2968f008f3f0ca4768879f0f1d3b463c1878b02261e6a3cfc79b0f061e44194830d0f3e3546158878b0f420b4409d8f108f3f0ca478f8ed10a820ac418687a50f160b44367871d1aa21e7a78fc52b0f4a0ac4186878b05a21b3c38e8d510a8e1e7a78dc4b71e2b0b44787c6d10e3d3c36040808302d53c0624d85289dff08846aa4efd892638f277dc081010634ec64e816118793bbe110833d0b6e1d4c3714ee78e82161a76cc1c31ab53b5e2b38588901b18a4313880c9dab1b7c36a47b986321ee2769c6090c493b460438083094214a26b5c03900de3d0c3ac4c4982c2056c6244c5d82be3172642ccf31ad6057c6424ec784fe06bc0fe4eb784f6398a74fc055014906d60da81b70c013a0e03e826d0ccd398e0d381fc880311641ba83c11eee100272dc45b06ea16641e04e4181d6094c0524e1986860542709c0f5019d384613c82a29c1309e41288e05835208da701c27d06d20d6a27cc4f9181d38062b3858a9bf7107c20e8c249be718bc5ab4deb8c5e2cea321c6430775371e2e385cb08210bde07b80e918550bbe17785ed05ed36ee1b382e31b760ad41954c6984da09bc6344dbb86b6150c060819a828705e408281429b5709f41ad4d9980923f2a6cbc0850502033a6cace7b1c96172c2e0466d896619b40374d93821a0d042a38eac9b1f03fc0828c168cdb19b408b4d8d821a3ab237cc05d0df1362e02b80349b0f15e43004d7d853a174c04c82649aeb09b40d08243044935be1a1828106b535b61a18e889ad30974153c0eb01490a8615380c10541359629e809f02e5358e1b68ad10ac1356e2b285889aa3123427384b69a8b1d1c39d4d2b8aca3c3a693c533097d34561cf84c69a1b126c25f4d098a0e323a65cc6d1059d329e2fe859499331cc43838426991f14b424d84c0991b1c5c39e85870bde12d2644c49b0989321e0ec82de98db0e9462cc4990985311e1d284c6981f1264260481587561652403ce9f1e511fbe2b885be8fcf15d42b980348a3320543f388070c5e14643f7418d831a033a5f6c2310b81200638387308ffb0ab419e47e78c5a20523f0c07f00fa2f223b9c7730ea1146603d807f00fa15042a1834f069a20043fe87e10fce124c158833f867e3a6c28c4bc98ace16e25b9c48f0a2d2dbe02f86fd1e063afc783800d03e51efe04080e9019d1d7e1628755803a0772399c08102dd1b967bd859a8db7015405146d78caa1bda35ac0df01a6037463d46af877a3e0403646a188d213742658523031a153234ec0f71f0d1a5e2bb85be8d0b14dc0b94675807e0ef4321cf8100dd176602680a28997148c71c4471811a11c40c1446f8b260ec41f4852d098111b60ef81e1056e0b721dbc27303463ce21dac0d9008a108c04843838b920ed21b0c24303423bea196c0f905450b2e2bf8fc68527160430041cf8a7202ae3038624808f14ec312401987060e043004017802e006402380ab17da036c06f8d8b039e38120d2cec703e502ae0238019002e02ac6c580d51f1a31d2055c019008e3e4c63a80d907e63812023c019015e069400b804701b6034c0558d45188e329c149803b04fa0da47ff8e10852708241078d51052635a2055c019008e034c06f80db002e02ac62c8c8d039f09f40e540ab8032011c06f80db034a005c0558209041e073c6be82931b1d073e13e8369039a0eda055c27d0102037c06d81a3015602bc068805f039e32e46cb8101007611846cc8d950b323bc43aa869d048218dc1b88d9300aa3fd2164c27d06ca07320e7c0d11a55011e00c8017008e2efc7c68c4701b20fcc6b8404780320694023801681270974803404784fa011c0498b8301b203546058bc903970da40e6409381260fcc0e580d501c632320e5cc5901b2365a049c0d106d23f9c731404784fa02bc06880811d9a2e6404981cb1792038c605804717fa073c2658baf00ca2b420e7c2071e7e2f5a023c0d1015e02b40498bc90202068c342833504fa0d9433a8f35175e2f5c02382e306b5024e13e83691c262f5c0e78bfd040e3ffc3358e090125073e1b4832d0f7e2eba09cc72b0e5e144200cc019002e069409c81cf19c50a7e13e80f506d20a7a0e7c2cb1bfa083c6b18285020200ec03686470c9219fc32a8ec3039e024c08a811705920d8463a808d04961adc36e8e990672051c1dcc48f0a210d866b182cb1bfa083c01d806d0c923b0c0e780931b5609f407582591c26362c7b38642839f083c01d806d0c921a5c0ac815f18ea03ac0e78f0d014236ac120819f1e490b2e671836504fa0b2c1048dab1e6a31d40e68e051ac6057c5b48e0100ae164c1b08d2706020ee21b0c2cb041236ac1b2827d1e6a31d40e68e051ac6057c5b48e010b26015c1b08ee105c6)))) (q (q (q (ReplayFast.packedGroup 6 0x1dae22c876a897f14cc25f42fd83620bf27e5c0571f950ff622983fc9f1b01047c647a98b9a1ea226dc10709b53fe60838f46812703b4049475981a61d623f7c5c90fdd3efe2d08fbe9d2b13f474a4e4384fe390a7fac5990c692fd65fa8bd7041a36d25fac20504122fd27f5c1c904993f9e0d381fa9fcb07142c44fe38a0e394a7f0c27b04013f6e10d8d5b0e7a1a9a08cc4b302313f5e017801d03c5198e3318003001e190a17ec2fd03fd371e0d381fe9a93371c2e04c5d86ce3f5a357c0ed014d18d635786349897312c62e8d489fa314cc2604fcd920623341c788da9d0303c41524b6d868e0944740492980722db240fc10f103d249e2a884788bb3039c2ec4925924a24a41c789269f9709447c9c593035207826d0c57b00690ff61b9841d07f92db60698b6c8a4f043c2938eac924736841068f92923b172c2be840b0b7d244e489891d12460714494491d8382070c49a4913922624740e489149f8f021c03283071d5618041c380349f8b08c41314fbf8bee17ec755827b03f93b6e03d810502f23b6a639c59918e53ef629e81729f7705940514fb9891e12d27afc19f1ebd3eb6287854c9f5714940a94e8384463d4c7414fa785c635ba7d1c4ab0c01312e0b0815b18953e762a08eac9f2708246d94f8d82c203540474f7f8a76303a0c4c04101aa06227bec5fb09893dee24c84c497d709bc1398bea9eef09240484f738eee3daa3dac7b50c4e1ec27b7c71f0da20b5a7b5c8050c353d9e0d1869a9ecb3c942c64ef184e63bc212dc20904b53d7e1028d049eb305dc0c34f55981610845c24f4f8c0a173c7224f4b8c3618f43b74d438df63c0c7368f070016049224bc07b092d315e36482d6988b05dc69d418982c206225c6cb8d1a86057c62b4b8d82c2056c622440d881a16fa5bdcb7b171a2ddc0ae8b8a96f73d2c5bd815f17693d2e0b0815b16f106260478189022d1abe00a80070d5d3d162978ed29e7f11d431684769e6b174431241ef9ebe191c0f787389bab1334687467586e219d26d0cda104263752797c699059d3c6e0e28f0097f308141048bf89e031f0c6ad4efb9eba0a5a77ac2ab038a15946ad86131d813a5603480650932138a730c6ef0721053e298814f02d937f629886249b5f08341048dae9ac317440ec8ca705b51e8e3d8862d0f45355672c801f03f534d632686fb1de93416137869a8c6b18d40f944db89b604ba65cc53102e531d60cf8c7384ee07ca3c0c7810e1d30fe061819a987310cc61ac379082130c613880d71e0d207e2918eac903b3aac0fd470587fe176c39b87049033128c40bc3870c0120462928e4a901f1d4c39848058c1a183c31486270c562014538834f159120162a18a67069e2b0a401c6d10ef2186a3ffc8831066044c46a47f79992333c2668c948fcb01940978029019d1f8e03381fd0056033a3eec2b102763a523ebc4990c011f562f882d28f5b159c2c345eb8bd617b478d47098e121d0a3d4c571045a17023d2c2b905bd1e6e2eb85690b691e5e2e9809f04c91e461cc83a900691e3e00e8f9c8d87015405444cf810e021436142f98f0e1e3c3d687d70b5a1e2c10187910fae0be4062802b03f6133c3cb85650ad2203a3cbc4cf03da394c1f483ef0a1614243ea85d30f521e5c3d2879b08e60e3c6f447d583da184c040808504ce06e43d48d5b0e761d1c2cd85d70f5d133e0438085099d0be604380850fc61f5440b82b103da1f7417c84cf8b9a170a17cc811102e0204042881b0ad20be439d8d5b0b0e06e413385d30fea0e3c72985090ff10be640b881b0ad2184c3ea81ed0da61d1c31e859d1ca6140c17c84cf0ffd1f7604080850ba21e8413282670fba0a140dc83111e5e3c9a3ebc0c5005607ec101878b010e02142d783830f421f5c3f187d5102e207c40d831903da1f7e6e58de10b66379a3ebc0c5005607ec31388190fca1f5c40e87df03da175c1888de68fe7159c3edc5890f8732e43a247a1810202142e881d904cd06960d2806c84071e443d082030f161ee62858e5284071e846a8878f0f721e2c5ac87db0f86080c3f987db1aa21f0c06280850056020c09d87f7103a08846b08d0505ce07ec6aa47f7810e02042e584811cc1080e5ac80c5010e0204042802b01061fdc0458803044220742a08805027630c4101880d8aee171a401c081010a020c61f813b0fe7150440247d983da1b923e6c5031ca51f263e48c39083a30d23e4c41f084234d23e0c02b03f51eee151836c8a03140472947b98f72189c3f147b98f161f643dc8efb1e02181c3dd86250a6620323ddc6271da20204041880302761eec110881b0b961fd404587c918811eee313808501061f323dcc7d91df61ee4780880d0f162d642a087c10c4e021404187bb1006206c09d82210f9b35843e4c3190fa91f0631380c7018a021c040802d010a00ac04187f51006022c09d8c3f18620884101881b0aee371c2e147bd890215823ddc0870102172c79a47b98f161f6477d8087010a203429585350f8208843e487bd0f760fec3dc8dfc8f93088404280830f9a1fcc6b083190f911f360438081010a022c63a8c7307f60c643e647c18fb23bec40685350a561f02618cc4118620b9c61e47c1810e0204016801b010a020c31387c110361fe440187f5070604ec04583b110220e3c6214f39871e1d9e3b3871d0969) (ReplayFast.packedGroup 6 0x40e486486070a6e18942ea8a45098e0eb421c854514661582522c2b505ba432428390da94670d5c0f08025031928b6313890c868f0d341a34a1d891e123458b49bf891a26fa508c2ab216d28263b8861a868f0d1c315c6270c56230a3b0c48f091a2b0238ac62716190d1e1a387150ec113fe27f87bc8ec343242a1834d0ec1280e0b681350a251d8615d82b5219212162a08a030ec228242b38a1121ca12144624a11963212348334a0995f228245878a61157e2bf42498a2c8e2b28441a087149423432415d82b521cd0d1e1a385432191280e6f98ad28fe312348214715a1921a660c7853702d912d628587bc868f0d341a34485858e18bc3f84347868e121425a90e5142228cc1aa8699143a2b4c5798a7b071e40a482346998ace1c5455c8a0315ba1a6452e4a3395f228245878abf0ace1a641aa8a6094230d1c24284b5219214dc8718a11145718248574a1194661c5451544b5a1c22ce457e8a1116322b8c2b3848d071e12d438d87410b16070c4e34485a19214dc2ea900c868f3a3c6f590e5090a18243b083470c5e0d543f84a2d8ace1a623f8cb57143e2cac86a8a7d0ace431234cc6150d32411a1a3cdeb21ca1214304876115a62b142b38347026a0d5452c90c10e5e144a3b0ca2d0c5e2912242cdeb21ca4384864814b20723b2c300835506ae158c87482c7090a18bc50f8a7d1656431486a44858ac640e486489ff14b21fc456281c90c2a0aac242876121021d046ad8acea1d343a4875c62f122143a61aa90a71459438e55f862f162137ae8708deb158d419e53790c520cd3a3e87090c9029640e43018ecb0c06180474790c906aa438c873c50b20e13a3e01280270b5616021a3d0c920c20d1c74780250a8a365a840d0c90af6420404e8545031a3ef2872c48f09262be2242c37b070e1212871c60921c240e4864835705be399c0f0802100ae39942424ecb8956009c1bd838506ae121629b847d088e025c765447d890a11f406750e18a824322407c80f1c79437e3168b4e8bdb17b42c450dd8c0236862bc8da0a1b70d541984c0f89f6303a86ccec11ab5435e79d8474a1ab29148238a7ca11f3a6484750d38c6227fa741c26d1d053cbe15583131e5d434639e90bb1dad433e47a90cd8c5a240a865cf0f0971427684e86c6a1930d3483c47db9ca60c343ed5079a0f241ca322c6450e75431e19282dc829700bc0a550c58c2a1a661558698a18702747de50c18556185439550bf826a05b285ec5650ec542ee0dc82dea173070c41f50b783921fca85ac5690c26175c0f6859aa04f11ec81350b3901e16d2858c033095542be2ea8624a137426c8474bc9838642a238ac3fb071e3ee438a871b026a1d4c5e48346a15b0cac3e650ab80320f3a854c38f1f7240842c650a786620b72852c611214712343b350a18946180284fc2b506520b7284ece990a25426e39787191f71415615581c120a942662338412a12f18a48445095965e18b459d5093a0f623f2848c7211c791c1e383871aa11f123c289508d891e38f283ac2ab0c1e0bc218ec31d063e211218bc31b10b10c3e187887310ee0c5c4455039810600ac830430fa0ea0c3c81c508b88ce1052844c627147d421e2b485d70b6d288e307860d1445421644084eb10f9420e1b38172a1030b0401a814b82964182161c0c30a990b0616082c3006941fe041808102e141f629d84c4861f0c74187507b8c5a2442187c30f114140e681c8a58a0f318c431688c2a0ef05b40b880e9033541d6189831d111d40ce819844ca0e723ec31788baa0e30cac729506f8c4e23ea836c0cd0a9941ae08b8ec5030541a618988968f87070416745ed8bda1f0a81fc1c9207d419e5088ac7208e29ba832c9af0c62273a831c57b0c0141861a382810471417e1068bfea0bb14b424d80570989416e3a08ed89c030e3c7005059891a2c6282bc38f0e29415618882cea0a70e3c6465051871e410e821871b096940ee07480a09aab03c46aa4bc9843e2f2278acf1509753806089903b1c01413e1c78586a09b1b343a08d5aa0970aac309863ca0930aac167504785560c3c0e482cea08b109c384858aa0871d043d65041884e1c243d64817870a205a81fc1c5130140f602980a2a0771d0c3a286d10e3a0b542f9c5f3097140e618889aea06f07146ad500982264022591cb3f09ce2c8a81ac38f1d0940ce20c845f089d40c629c83ad09892b2e565862d0c4e2c0a565cb010c522c42521ca430c5e18ac564c6311691290e52186290c4e2b22521cad50c5a2b2a515ca430c5628aa817c279047d40b63a98bc8a05700840f150299e1e12d2813c483019d40961c38418a04714d480650218e3a1d0a80fc13b16e540760838152a0371dc4364871705a217cc25b501998ae1dc280bc4a50c011c562478b730e2a12d2809c1131051032601280c9047d404614e82688ea31cac3a885b8a0170e842ca50098da23c82803c5f1067940160898830a0070c4c18f88409edf3dbc25d5001835e09fc11f47738ee616e2382c45b0e0911be02b846e88e30354238477f81be1dfa08cc04902313ffe06f89269a6b037c69a4fa5841e3e92618c07918613d061378f409f8b115c3be463f81be18fa7bbc5cd1f89010e0218f769b5f083c6d74d5584f635523ebc6070fad3ff606c90169ff709f47094b6981b22da23b6c45b0ed9)) (q (ReplayFast.packedGroup 6 0x32432f5193810a021c1c14f7784623ddc8c8c26701d6028a0e9c57503a620528c7c6290c4e29c28c6c62d11f940fe43988930226209251ec4070b7d284e314884e93bf015c0f149c98a4a15324c3c987147a070c4ef4709a07e284c0e089c8885310a4384858c8be317c4167518b8dea1c8a8c4d16d11ed3e067c0823aa30f1594760cec10b0d46163138888a307026413446958e521a52278c4f10c5213ca727c4551c9e08ea21dc43b0db5460606f875ca2ff222c0e48904a2fb13b447d5119809244628bdc2ad04420cf28bcc3cd0b4d43562e691769e5b3cb486a51778aee1702023c607008d45d60e2831105561fca8b8d1710b4d45ce2d384d322e345c41818600a2e30a0c40e4385870a148420c46658cca15328b6c8fb0b5645b28b7c03303f545b631388fca1c3438401a516b88ce1a5a8b4c6051faa110c2e88e9ea2cf016c02e8061175945960bc8175173d4536311816e9ebb45341098f5ca0d703fc0bb906aa0cf14ac29b81529a7f188c1324c3d809a419a322c48f0ace0e3c2c383fb0c891346742848d09a11e7e249879e944b30f4512815f1a7d30f60b08a24881305840ad8c3c871310241c45163834e0c24884c28303f53fd622e8ff49a8313348834cbd81a601b265bc61303da442262ac539098d310e621815f02b63152621cc4302c23502652cca5184d32d66298c1c995f057464f4cab985a32ac0ae8cbc9947328c0ae8cb4994b32dc0ae8ca498a732740ae8cae9883309460e8c2708ba067c1b88eba944b314c0ad8c4093d7189c4e849dd93ba28940e089ea93bb07140e189dca2c3189c4c8515f8c4e26823e0c7c1019d453601e914ca2bb00f403740ab8a6602aa8adc039011945660828124a2af06d411b515588ce149461a515388ce30d27d9c1771f6545460da8e889ebb3d7414a514f899613028a6c21300d9452e1ba845907793cae7958186a293022c438433b85620cea8a3c9e11e5227ea898c057006a0e74898514580fa09b412186bea2871bcc32e4fdd81c63f7213fc1af04fe07ea8a0d12702163d1a89fc0f11e6d44f6083812ea27711941bf83cea2732dbc1de9137801e005434d511786f24262790c5c9222d0bd602e805f05e917b60898f208bd317a42f64efb81ba3bec036513580ae3e5c0f2513388a611da898c05703c944be2fd8529070e4262896c4670821431e2e5900c9d370acc8634707894a138a191c3231d4d04f6191813c8a273a6c289442589ce10943838e84a257174c150512980b63bb2893ceab03fd44960ee90ef1d110ebe01d810102b6036c0a283af00dd448e173820f1d71448622a84cd026d3e1e07980631f0d447e0778560a23b021413f80ce847711641ba83ba836f08ec11b81b70b7d446e0838faa8cdb00ec336511986e212cc1c851178ae2170288ac0dd00d9444e2bb8beca22311740cf8eba9d2704ec7494fb381b63eca887cbdf0b322fea886c3e90989442e154863ca2130ac41784f418ee21c5c7424bed8b9a2fb269ac4551a69350e1738f40896b14d425a48158b9e2052021c0d7008534362968d0c83df017c0f7444980ba350a223c4490c46111a75dc5991d7631ca883c17721d11d7601f806e8c8734d4736875d002600143215105809e3a8a881c29d0536033a880c73d0b191a260898f2882c7058c3448f28a1ff064487ec351019d43ee1348267053608fa808c095202143e62e08e430b4d11360408087089943868219016a0cf039c05243af8d021922190c18f0d090c761d79066862f0c5c870831d064140e60ed90388497088412550f78756113a87ac39d093a1312876c08721d943ce82184a10c0143c613c82369ffb01147fe50ef856a0b723aac02f0ea9385e6f88c0d041a385a876c379006941a68348880a1d303fc09250e78b660892872c38508210c2e097830aa1c70a0c0fe50e1863a21da86dc5310952053484c8528a0b3439482c8afca07341c416e4dafa08618023a6c03b00dd16de3a685b697a340e45e88daf1b3943560e08218a18b070479350af861637fe08586009b7b383c6de82431bfd42067dc8a0ca0e30adc15c8034a0cf0e748235043857a419a7fbc0551fed40e68219038a0cf0afc01a50478f4a0b7c15b8034a087084c1028bde890b12144624cb3813e32ca81ccdd11b5e2fba814c2c50c01198e0308662862f222c18b88c486430c8441f4f65918a228418a88589d9714dc8064e8f8b9a1892526c2ad055629326f9c10909c537ae30e8e1e9a2b02540b74b19831a033c04a8684958316b45214a458c0a37f21a5c34b019d237e3138e368f7b14dc3124485916a13a445b43ad91a213a446f4027868e009c864853709ca063c3de402786aa009a187c8d909d2239a013c347004e13948648a45075a43242a1830f10c613a4432430f890a185c27488e710fa22541878a10890b189c46d43ad8c2e052e15a90a6804f009c1a3814b09ca2b0486485430909052e013834709ca41c2013d0c9068e139415a90390c120eb42a1814b004e11f687588c4804f0ad430483570b56180423e8025004e16020a5d0e1029640e476590c8961f3d941674af386222162571c71308ed2b767a384e29253092449444398bfe13021a3d0c90a6e0d1c30386250baa10e4560d0c9148b14dc68a447d8a6e11f4519c5610a8a063221cd0c90a0a0d1a1d6c2b505be) (ReplayFast.packedGroup 6 0x1cdc12a8c1f04ea16cc2f0425584f609042338c291ee21bdc78591c304a209fc0d7825522d60d2487d51c39d8e07f460f819d21cf09d4873513f9aaa165c89f8b7721e6307413d8eb71d8e3f843f181fd054a0a8c60d8c1f08ce0674120803d185e30a48d082750b66174411285af0d620c9c78b8c23042a01b289fc6e91832470c3858c2908ce3dd460e90f38b3230ba224c44907753d661e9875d1849355606f80e31aa93b96128832c9cf306d411f4d9581c203746aacc190dd22dda2bdc5a303f906c601e8c1a823f11746174025835e307c03e81a7183630546aa8283033a165c5ad8c2f08ba00940d88c29023e30ac17b80f918323084109877a8363030c0d781b10af600cc83183858a4235241c24025983630540ce802b004a007c067846308ce30ac614811f1cb22dda08fc37500c200f47b8863f0dee047c31b4d55835e31d68e48c1e98bb114c1b983fe98830dfc043806916b6179461085a31f7e3b1c7f0913b21e63652293c6e91832038c1d983f507da30b46128c410aa20dc429389270bca308489f835d18ba30548908ee51eb131761ae86e918321544071845518ba165c1de86fb0d2235548e5818698bb0c247f0452780960dc4071845500c21c3c3898f03224204dc1de8c150992165c7638c1f00fa068413a86390cd203f48e5813088df3efc5ad83030c020fb46128371050611bc3748c190e1630a41de86fb1cda149c89f46e987c2309c63a8c2e8bbf1ba42ef44138bca039413582830502307460f84131cf6306c7788e7918b9472e0bb91c7861230526ffc1091bfd3fbe0788b7701ea306407c8c2b01823fbc60e91cb238e07f28e5c0f5183203c45bb817700fa016c068915d0c8e1ce48e4c275185d471e5ad845308aa30a461391b322753fbe03e8273041233fc3bd4f5d84da090c7ae8fef044547161ec8c2aa387021c61483f3185647061f0870b184d37ee03180f1019d362e1bd8d8a8e17038c030845300fe37ec61091bd0e161c3c783817702ea305460b8107237e249c7a88c2ca37f17946174dfb87da37ec61280f101c6114c1fa8e59185a00741b1870f1e0608ec89084c9025e3052385cf0304761324385817702ea305489e8c168e1746f4030807f08a6038c39c870b07ea038c2298c2d06c60fb46fd51bd84e230ba8dccc210426039413885e51d8e0a5c1218c1e9c1700f483b4cff88ae30ba63accff18ea308267fc3ed01de3e3c60d8e0b04f633fa705c3b3183a31041038c2306d6382a63ac0ef1cb203bc1f68c25237211740318021009e306c63a8c1d07e604dc61586f71e0617940728f0b0e1e11dc20d91ad08ce426488e85b11aea307a63ac205236a166437e8ebf18e93cf61b48f3ca3770d3c0cd51b9899246e47c48c14a37313348dbc3f5185941de06f806c98bb090c102829680cb1d6c7b88c5d00ca30a27c3c4670709149e17183690692306429381771b1e3be27b3c07d1ecd3db61718f53983e35bc60b4e7b840a083460d8b770e23104c2edc3f31855104e13b859908ba03942f2875716ee0fd47c88c2d1832249c38787111e061cdc1de85db06de0dd462e85b11852119c03b84128efb166422e8f030d3e0ef400a8c728eaf039413b820d1fe911be22c8455185230ac0438f86834b149473d400d800600340d243619c8a3eaa03bc17b02ee05d460a8c171f7a446a032c45500ee1d5c3808f030e160ef43be836f002a0dc420d8065184901de13885e508aa177a032c467010e09c42f2845522a6426429285210b62305c237817502f2306c60c8c1500ca30742cc82050bb601dc0f9406580ca09c42f280e508aa0a0c18480cf028e03bc6118b77042e0d8473fc27f183d31761ba8c2906e23094007836f04e21794072845500c219a43338f6d0dd23d4c20d8c5d0bb6165c2cc8c1d22a614842378c1b1aea3b1c60f4c5d88360dd4614836f0b6242620a3d1b918323d1c01880fd0212041c8db8133182e30842648e7f06ce317461380c101860bdc617835b0bca150c2a38335032e056483b853d082230a411d86f70dfa3c0c34087370e1e051c2ee83fb1f8946e60ba8ff9182d46de7fc8c1702ea04cc60c80f518b946d62cc837108ba0f02403c8071ced434e04a81729943434c50c4a25944a32828d9c4dd1d55060606d8180a363218c411811310b546be24990b299f337ec67c51ada35a33ec2108c2aa35b108c20e8c288f03037c3c09132924f115449351ab88ae468a8d4c057076135ae0698d6aa34f107489985b3234b1c3438183fea26710748994f978c0a181c00f8f96904320fc42481131041468e06f84791ec601ba8d0cec71d6e099a37cc6f90892004c1dd451d8a3a05520bfc84f108a05fc410442f885e146c8a94f2f8c1e3cba8cfc53b20fd32ae24684e9096d11362e7844c9897312c655444d8a720eac2264f7b874a3dea623c5330a0a311a8cec01b0056078a8cdc5051fa142ce1fd90b30a213f06123824519853c7e2e684ce9a7b174c72246b7810e021440645b7849608842db86b6996302040428fc104c931466588c5102be34f269ccf1f193531366268d3902be32b27e0c0810036021401585d103c60982652d0c51f82092a627c15f189d2e365c68ca4a33304741795197818a080c1ad45298a5614a28cac15d03053df601980310589205629c83ab1efa2052064c26704d2))) (q (q (ReplayFast.packedGroup 6 0x306c704824106ba1afc61041f7985e168460e8003184e114460a805d015e16642d28f071e061a7c0fb45a58006309c2d08c1d0b32001c60b803100fa01fc28c8c1f1852119c29284190b7a169a2d0c283000e305c0878031003a008c014802f16b607ec0fe85a11b5d118623389c88783153c23a41498b2e07f2093cb6f226e0f02003c007185d01c61fa8b76800f049c60e8451182a05e403d8003184e02bc2cc845d000e01c461087110cf62dda038c27d000f00340018c2708ba049c60e8451182a05e403d805d015e199c75f8071184239ec3888c7316ee001c776407188a230540938c1d00e20b9c6118003184e11740bc80af00f6017433486ff0cce1cdc330868108c2166407e803106ca0d6c19a85e1029216c42878e8116ee0a940e680c3185610647b88c2880e3000c613845d00e111860018c2708ba114460a817900f602bc07e82e3001a3bca093c003184e00bc141800d03f60b8c08f807188a230540bc807b015e03f4779400d804600a42d2400387c22ddc093859700060b8c2288c15015e008c01485df183a0b9c611800d015a05dc0bc8c19182e11a41b38d6f1ff6307c61081a3041a07cc76e86ac801b114460a80030bbe30741738c2307c22ddc23581270b2e0b8c02e80af00620074011802916b619ec0068c2108c20d94615835b1aaa0b0403882091836167c3008c2f021e305c03d86670e6e17842d88b6c80e300a42288c15000602bc093859708d60f845bb867b05c60b9c611800d18420d942308c2b1aaa3d9c60f8d6f182e01ec038400d87c22ddc23581270b2e02bc6ca820d001a01c233dc27d0502308460f8d95041a3d9a2efc5a3024d11ae1ec8cff18550b36011802915a1049e8e2846908a23054011802908d635541f08b77024e02dc0bb81791832305c7fd8c2107a630943ae86510e2646fc23b841b102246b20fac03f1aaa1e0423b8c2908362042093c03108d20f3c22883e116ee35542648c1501fa0494736864d1eb1000e23481271cda19341f08b7703ea30740018c211b2a3d62001c00304f63b7a0fac3e116ee049c736864d0cf63afc05781f51eb23084058800283eb083488a800703e1049e2288c15059a02dc0bb8003183230843748b771bf63074106812703ea4712093c451182a03f4264812683eb000c61080af00620f3c2cb81f5185e1a942f285de9bf70a0c7af42cd88a2305407e8ef8800709f42288c15015e03f40118029019e37ec06880f516ee30640bb8ef91de639b400182cc9ebf00a401180cf08a230540178b5b02ee05e460c8c170d4204340d881fc9dbf474c617445188a230ba237c19b18311146228846f04fa3082237c45108de0a0c60e446f88de083473d8b7718830f8461347119b2a16647af8711183511be237845708ba30ac254c3d9184d11be02f8d95095211440838c1700f6042c08480af0062199c75f80cd0502307c0d18c7308de309a254c451019a041c60b810b021202bc0188023005202b40ba8c190dd23fec1418c2f16ee308460e820d08de3fd4613446f96b612a2228c10b021200c45ad845108de309c254c4e11cd60f3a237cc2f095200a40118451019e03442378c1d020e305c057859908ba310460c81752271310606886e91fea2dda254c0290046114406780d108de307402f8107182e01ec05784a9184e0f4c1ec83e1184a30ac5bb803f041a30847fd8c1902ea470c3238cff0e7112a6014802308a2033c068846f183a017c0838c1700f602bc07e8031185e166473d845d184237ec7fd80f916ee3064615820f02ea308c05d86670c7e3b7c774873718520cd40a4850f0bc216c420c445188a235542544ae3841e0b24611445188a211bc60e8107182e02bc5718175183211a43748c2f184e2ddc2cc8635041e308c0a3c301028d2b8e2338107182e01ec057845108de307402f8c2f1e0e3c0c6148469184e16641ba83bc8b4b03446aa80cf0953118c61541f783ee00541de446f861247720d8c5a50c0102be61791d904d600bc0fd8275183e09c461081b1184e476405c80b5015e09ac07e802f05c60c2460a81fd0b2e12a45bb83f308de30aa254c6751df230947368fcb0c9a457460d41b1985e09ac8ec802f03f600a413582711842118461581b11852476c13a8c1f0b7a476405c80b5015e03f400e8b5b05c60afc1848601182a12a477c8e4b0cfa310420d8ae28363476c8ec826b005e0fe40d88c2f04ea307c74485cd0d2e07f20d8c1b107c22dda0d8d1c5016a477c8ec8309182a0b8c07e82ff1df239b432690ef07f230bc8ed801d005e09d43f78c1f046247440f281b0a3bf476413591dd805e07ea8edd1d904d600bc0fd91d9185e09d460f83552001476660e91d784ee30ba8e5d1d516b646ca8d2c45708d630a48d691cb0b660dcc8d251d58066192a8e9c45708ba116c6158c271852021c23051d19aaa01ba8e7c20f00e9473622e85990779445610691149f8f085460d4385810e119c1c2827d1bf50e160438467185e309c6128b5b16ee47342cb8599183a3adc13d8f751f7e306c02c8ec71fc207f460f802f00663fbc1c28fc71829473622a8d550ce946ae6aa91ab184e46fc49351ab984a15441f08b77185e00fc2f291aaa39735542358c29235a114c23a51c381b601ba772cc1b183e09f4772425584f60a8c152845508ce44fc6148f710dfa) (ReplayFast.packedGroup 6 0x2ddc0168065183a08346ca84d7185a01d41e9812884ab138461341cb84aa05346138069005a019460e826f00ee2ddc1068d950396307c14b8c25007e44a403f8c2908ca365a14bc14d04f70f4c61341cb84aa00b40328c1d04de01dc5bb8d9500b601f4783807716ee00b403281cb183909e60bb8c1884ab05340fbc46b184d07360a684a883470d840a6cc2f00ee2ddc0168065183a09bc1068d951fe904fe3ab8c2e8197016c7ad406585060192033c0570b263e846c5406580ce00b403b8b7700ca30ac77b8c29027e309c0e680ca827f01948e240cb80ca30ac033802d00ee2ddc231911d019e307c61785b3029a306c73186b70fa50196016807716ee032c613813f0b2e30bc13885e500ca068c0e6c213042e306c7758c228347365403b8b7720ee00dc004803f007a1d6c6128c1b0dfa164c0d386c503c2090414b406580ee2ddc32386f500c904fe016828500ee2ddc7318c1b007a084c83b864f0d8a46e4617405984da0d7a016cc2100b200b460e827b0197168c0fb402d80ee2ddc016820f18463364610402d98420164034802d08d2197a016cc2100b201a4016827d019611a406740cb983e021c3e88c290b3e171c61785b30fa501660168c27027e30bc0e680cb183a0f94612837100ee2ddc1f28c25007e11741de81a30dfe083c3288058819730bc065806704f61f8c7ba865f0d6e021c60f8c290b661eba0e6c3cf184e04fc1f28c2506e230bc03b8b7715c6068e22e8ebb2222068c772413f8196309c0168c2b04aa30a409f8c1f010a3dd460e827900ee2ddc7b886ff0ca235541b291cf184504fe613802d18560e1409f81cd183904fe1c2821f184e00b403b8b77185609546148f710dee1c0c06580671f7e09ec3e08f750b8e0d24617808304ea16cc3b58c170c7e04fc3f4438584aa30a46138c2b070a0f3e79b8c1c870b00b403b8b771ee21bdc78581a3185e439c13e8f5684ab30ac63c80cb010e3dd460e8385184d073622a807716ee355413981cd0c69032e61380cd054a095460e80cb18560e16617807716ee09dc1c281cd841e07321c2c07716ee35547fa4255985e01dc5bb80cb04aa30aa0e6c3651845032e06680cb018e3e2a016c1cd183a30bc2cc802d184d09e613c82a4805b00b461783d907ba0f4c612846900d2197c60f8c2d070a021c13e80ce870b30ac8d2854f0aa211ba016c02d16b901668e18c2306d63062016c1cd183a165c03b8b7700b60a6c1c28c2b1aaa1004613806907a6309401f8059183e09cc0d18469019e020c0168087182e0f3c61484e108a60dcc76d8c1480b30f4c03480770006094432f805907860f248ea8e688803073460e8385227e30aa1c2cc2f0b3212a20e6c59704f63adc7638fe1070a30ac0e682a304ce17442d783ef1d490e162cb8385227e309a1c2c27b03ed0d7e1218296868309c4783407798821ba460c8077182a0fcc6158d55068230848de91b7059b11540bb84cd059a003c37c434187da0fcc61586e918320f84613870b070a30a203bc5db06de1ba460c800316b60d7c0ba8c1709c2309c3858c2908ce01dc29284111d5a0d0440c435f86de0d7c61083ed080213841c244018dd230648e08c2886df000c097435f86be0d86613800309c204ba1afc35f07da30921afc0031ea21ba460c8d55185a15441b78c2306be0d840c38c1d0d1e082c3be8c2e86df000c75e4361a37a1ba460c8c2d06e211546aa82cd182a458c60d82110a4e30ba166c177099a11220fec4551e9907de8e5857a83d711a40fb827b03d61f8a0fbc46916b630840fb83cf2366438a0fbcd5506de0ddc1bf8c251852114c7638c1f185e17948d341eb9fc23adc60d8ec7183e3fbc8e3406d807a03448e1806d1832084c07a8c20839708346ca8ff08253309401f820d237e1e0461486510e26191c339820d00062d6c89d83d3099230948d58c1909c2137460a91bf0396350c0948125184636ec6c78601102206942dd8360839702dc0bc81f5182d06662b88594829b00f41388d951fea01b460e864700ce3c741388d751fea307c88e8c1c824f307c057ce19182d01c60018f46804701d45bb400d84f6003461381fd0b2e30bc8e986751aaa036c61581cb1831003613d857a800f173413440038006309c08f8c2f029a00340388007182e000c6138451182a007401180af18423e6c61581271832190c73e8b76824f05340578f3d184102be0018c270b4230742cc814d001a01c42288c15015e008c0148e7b024e05dc60c86e90d3a2ddc3ab8c2a829b01c42d08c1d0006309c0a68c2f0b3209f41408c21183e39ec2098ef118561a9437f8e5b236a30a42158c24829b30bc0038c170a4a30a428780710b4230740018c270b3210042d98281183d01c60388d551b2a30ac1668c2080e3000c6138451182a133461684c90b4230740038c17004600a4038817718321ba42ad8b77185e053434e8c2b0eae30847098369187d05362ad80c1019a15341a8814d033101c62d08c1d0006309c038827d0502308460f8c2f00fa068c2cc8e7b1a0901c603885a5185d01c62288c150b4230740fb82e718460b8c0018c27099a30b40038c1700ba02bc3308f0b21e6177c0f5807118420d946b7835b183e0cd41118241054101c610680708bbf168460e8007182e114460a805d015e00bc7b3869b183e067c1a18d6d1ade)) (q (ReplayFast.packedGroup 6 0xef6773871a871b126c82e9014870b1524067436f8d2e171c2e68e4280333df400c4361838a0d7e82682d686830fec40785b4861304ec19d43078aca413a181c1c521510bde2e58e44833317240cc4299842e2f9a08fc11f0b810a5e158876284f7115423b4045808a0e448a1808e84f3072439e86c90be21622139c4e72069096e1c7823c84ab1154321423d855a2c3a05fc467017d08c6602841f180507ee3e48d3283ef03040c941f5849209146d441f3906a235c089888483e303a405340b18dee19241dd80b100dd07be141835a823712cc08d41eb9fba3b146cc41cd820219b20e5c05302e106c61109086835f173480641a38fce0764036419f994e0b7a0c0c5cb081905fe019891d047905360a6817f178e08246c1417f842608145e2414d9af62f0c1068d7882930d0c40f4147805e00740f0413f8b9a08c413341298e7a1b243ea8588824f37ac71641218aee008400f85a703f609fc0668d48823f087c19c40cb8ba609a205fc379083102e622f842d082902d60438467019d02ce46f88fd11ba139c47540af8c0a3cd203bc2b9190d01d61cf8c5480db17442ca406989d240d2032c1d705bd016607680a0807b174c659402d8bae15a42db4025977a35641048d4e801b03841a0400980aa43b2002c42d014d000e00182e300b2307400291c91cfd000e002800d000a31d402c8c1d0012019460a807716ee009401680d1000606bc0348c171ef200dc01e8c1b1dd609448924069868638646b68ead0a62434a02cd1d70009008e65c8eac8013001403b8b770012307413782730412083c6108c1f1836308c1b2806c8013001405c807716ee008c17f80091f8e308a012c005005a03d4006d1bd18410016002811f03ed002601681a7017e02f403b8b7700062d6c17f83031846362c10b8c25001a3082002c02d017e02f403b8b7700062d6c0048c1d000a008c17f83031846085c10a8c211836069c034800d1849008e0328c15005a0344060807716ee07ec1008eb51836084c61080f901ea168c6158c19184e0094321400b856a0b7a002c065182a001413c80050046193c36286470dea019460a8179182e002460e800b016a308401682f700ea0c0c0578c270166306c02c8c1f035e0d0c6b680072001016601680d1237e0162059c02d05ee030405f80bd00062d6c0d38069184a05240fe40af805a0bdc0328c1502f2305c5ad81eb0d4206c203ac02d000a008c3238f1d00ca30540bc8c170012307400580b518420344060807716ee000c0578c1f00ea3ad460d40af9c32062c6b7407583423d72002c009183a002c0328c15005a034403b8b7700b63bb4002803d1de6306c17180748017000c5ad807d00fe01ec60f8c29182e06bc1a18d6d20023ab42e6851f0c4900260328c15005a0344060807716ee000c004800b1836067c09386470c9a3c7476e869103e20b8c1738c23019630847ae8c1f01660d741b38c1902ee06043bd815900f602ba059c07716ee002c60d819f005a03440608009024e191c76e81f105c63c740658c211eba307c0f98065182a02cc6b781ef02f2305a005c00900ca305401680d101963084005835d024e191c326864f02421a443628c19053205dc7d741278012008a090cedd0ce6019460a802d00ee2ddc00183670316308c891838d024d002e0658c210012019460a802d00ee2ddc059800b02ee306417b80230ca21c4c090813f184d04860168065182a05dc60c82f702f2305c00480bf017a01dc5bb800316b61a840908c25237e07d2090c05706ee3a8a005c009001600b2059c065182a00b4068807716ee01f403d80b3183e305c7d386a2819700240328c15005a034403b8b7701ea30640bb8fa50d46308c1718365016a01f403d8f52816b019460a802d01ea30640bb800b81a201dc0658b768013019460a802d01a201dc5bb805b041a08241078c211836308c07c80f506ca30ac60c817700161ce478386471e061d7405a8c250012001477981ed0eb609ea005c065182a00b407a8c1902ee01f403d8f6d001502d601680d100ee01bc5bb4075834e00b406081fa80e3156c2304069834e362a005c02d00ca3054068807716ee01f40058c1f1df23f2c7368c250c9a1d72032c065183a01c403b8b7700d2083c1808c2280db0944150406980ca307403882e300da3b7475c8c1f00ea0d7405a836f005a01a407a8c1906020d0c61190ef02d60c5c280817e816b019460e806d1dba01c41718eb9183e00b403480d100ee2ddc7048c1b23ae096a03ac065183a01b476e807105c63ae460f836f005a01a407a8c1901f230ac060807716ee2d6c422829d00ea43c48ab819d09aa07c461680b50efd01d61a4807080db00b403b8b7700d201d460e864701a202fc05e800316b601b43ae8c1b184a3acc0d383071b1501d6323802d00d203e4615836f0992034403b8b77004608241078c1b18461d746128fcb183e0f4c1398c2708aa051c3314023805a034403b802280d30dbc12a8c2100ca3074137807716ee08341b784c900d2191c37a8edd21e607cc00a83be80d301dc5bb8c2100ea019600183091e8d00b60a68c2708d20534613807716ee00b40328c1d041a072c0d18c1500d2365c60f8129039a191c76e8eb90242212a0e6c07716ee00b40328075983a08346ca80748253053461383cd039a30ac0a68c2700ee) (ReplayFast.packedGroup 6 0x98c69c82648047007404d80229af7188c2b04af3985a2bcc0674d798c522d024b7c62912dd35be47d84eb11d134a66948f289adb30b42b045b78c4e18d2185c5b7061532e62518cb89ac703ac78447c98f92389a6acc4931d39355624790cb1e511ab609d84930d59353e0e186bc9a8732f47e84c278a6a309a200c18f1aa2100219fc2b104420cfa69cc05303c51b8e2b386e10dc61cfc35d87530b163fac21085b89a6f1cbc71e475184421d42699c2ab1e010cfe1fd849302760cfa694c13b2139127626287a3093e12740eb81d1006934560af837c9a1714ec263817300aa35a2682c54b019d320e29d8c8f0982127c66c4c8196ba0db263fc2ad216d03ee07d8c789707320c5c1841f083a31fa5c1ce1d08463202118c2311eaa10742118b829907320c71284211c3d340e1a7919718f133fe6a880970a8a31e266ccead02e133462a283511631330e83f80cf031a3e0c5194cbd8bfe429a65dc0a1088d2bce0c88560946714dc5194327864e2bca5a5c32716951a6e193869a957b0c9c55e4401864e10021c2c3270709068e19381a2816b0c9c05a4cb9864e4372659c3271ded00261938008994f0c9c6c54067864e019a3f3c3270fcd3236193913099130c9c8814c79864e43f263ac32721fd31ce19390ec98db0c9c81c434b864e0d2a632c32720e10c76193831c98bb0c9c8234c5b864e410a58cc32716313136193902685830c9c1604791864e1e42622c3271c2531061938d96987f0c9c7fd47bf864e1efa0c6c32703191a76193869c95a30c9c5684c37864e3e2a617c3271c8d033e19380ce985b0c9c71d4035864e00d2615c3271c6930a63a78748984f174c7694a33864e28ca17bce5505ee009a612c48d09ce4142611c71d195530862b2861121b10c0618081329413414c5044c1d8ba6403231fc13b0c7d305e140823e978f15dc87c4b6f8a7a431a3d7c09706411af635e8ed68ecf1ebc3b8858519191af635e8744866f159c1fd848f071e2dbc81a87670e360cdc816446f864e43f4881846e8f9f00bc85847cb9c9645c2361c0a90d86014c0cc42cb8c020c9c16547c79bfe04ba118c23117011f161078d0a8f6b173c29a8ed28f573a6474947a7891a0a5a3d1cc1705bd1e7616f85ff20f91e6621c82de8f27307416f478d99a22e541048cc28f132fd46d18dd704262f923c2c5330c49104e2b290a2864f1ed41938bc71ca50c9e3d184130f260ca419385ab0f3a1e643c6848d0b5a1eac3c487848f47150c3d144138f46142472985ab0f561e4c19485330b5a142475284131d2a1e9c3e787cb0f8e1f142b2861105563b041c584c68f4f1e4c19485ad0a123a94209878d0f131e2477a87a688271e8c2458412983f14fc3124c1d8bfe3f4260dc52d19111ec61048d1a8f271e4c3d84c198a1e051260bc5ff098930562e88046980f1cf43d645f38be60b42065c09f01953016056806e9807177c764851e97d341f42ff82dc8f2718bc3c94bcf84162f3a1dec38f07792f1e28587a2978b13a47424bc384262fa25dec18b1a290d16300834522ad11b602b846c976b18b455b49878a76131a384c709130d1be637c8d38973b2e740af815d19752e76001815b18b52dde2ec86410a6a3ec25a5c083019d1be6626816102b630ea35ec6bd049511260458002801f1be400784488a43148423390e4959b2b343178b4e8c6b18a459e45b38b6618d2575cb4b16622c148468aea96df0fec82b4b6d88a6107c23a8f3b01212d6e76b87411ee52d262828b0f8a66131a579ce3509892b8e1b88a20957b42848704a2180c211747824a0389262af24e4c627150d1f2671585e51c1d1a6e2fd869a83f71f240fd8c37084634da49dc05d00c234a2493c9db130a0a3c4d7491d88ae179423c48278ad2175c85946db88821b6a40cce3716922cac2738b10901f203c0ba81791a15203e6228d028fd345945da817717391f562e6857f0fa708bc2e046d789d2236a1dac5f10dae0ed23e8c5af07ba394a3e0cdad18ca09146db47af9d52186a3c0c839022622223bfc893114213a444a477d9f82000a011c02302d51dee737851e8ed701f41368f068683124c09d83408ebb030c0c9475b82761a2484786c68e6f3c3c3b2463f86763b5431f467b8c5a19ea388c3a103311c2e04082608dfb087c86a46e98276123c84e8f288d7f04ec24786ad8a260cea352ce4b21ca138a351ca211276044c524466d8cda21d2350c62f156d1a7e46e883b0226222a34dc1111b4119ee461885706362222336c82702262292334c3d30b29199e31486271639198608481308cbf18b457a452782ea149a1b7c57706dd0ebe0ba83ae859b038c166464381c6249a31fc315196d009e2c18026868f160c1a34635883a3172209c533082517c622a81368bc3174c7a245df81a6301a2edc0391979171e27d8c6c887703b421d406380c644122ddc0db1fe516de15f90ae89ff14d427f45b586262bca2d2c31320e9168e15e90628b43077c0f181a91a7d167e07486da8af703a47dd452781aa465228fc17922b1140629a856089ab09148ad44a98a4a3992222c5350b9e12041d0844485070a0c10043bd8aca13a41de42738aca09cc810904e88df062c1b643bd877a3a12235c4cb09c5114615487628827141c260440d8a0e04bc0858fd0880314dc6b143cf8a6e3a5a1dfc48f1405))))) (q (q (q (ReplayFast.packedGroup 6 0x2d5c58883090562123430a85670be90cde56690eb14b22ae45628a7f158e2b4c2428abf0c2a0cda74eced11d3a306a414c8390c5e20a2350c6a114fd0c264bd8ab714fa0c2459d4c4f856204ec6274fbf9f7e2bd279ccb271616139c5a14ca38c5e18b445d4c439886328c0014acf914222c41588f388ec327fc52c8acf157229fc3b08ac715a6184c71d4f399142233c48588eb11ba184c649c565091a3ce2645c911119e242c47588f3121e124c4134c7d8c5e2b3a19fcb5715ea29f45958a1f12f62cec19f8ab68683175c1a04ad5985a2aea564cac915a931c63178ab8881f103c2df44bd897a18923abcc9318fa2e1c6488c8b0eae31c2660c77d19813e8e1bd8fa2964b2bbc59280691611166e2b2859aa007189c53b50018b9638fa715c5cb039d38961e68e248f4738ac3d14f7789f60f347128f769ff7189c6b74ff58dae24427f9c1930ac1102e44a88931136224444c8273112d05fe2be817f08153fc62469186885311cc2144fefa322098a639c1990b9231cc2df4e578902172c72b47058bca1c127f5c58d1ab60e3c577440398f2118c20184469f9f3e9c7e5c9111f8f18b458f8aa714e62cfc5978b430562124c6104fc18c5223ea57ccae709da2b5a56cc96515fa2a5c56c834115f1102e20581229f7f0e3c5884fbb879615dc6a44fb1871e23727d7c62d165d3e9e314906e9f4b098413485cd1cf13e86784827d1c3f0a8c075832083af0b840eb8e1e989f175c6274f9b912e2896316889e899f133c65c4409881228926d2cf9b042a083c6d2440996f6083c2044f9b97b2081c5f34f8b8c4e260a7c1c62923113d9e7b38b7a936726cc4ec4f798c5221626ebc6090c0242846eb4cb98aee32e267cc1ed106932e680b8cb9006933de8d68cf919ed3dde2bb87d69eeb2e3c1028b909ee70fec820439ba33e0e6c5f44f7190ae3db6316884e9ecf1be410484089ebf189c4e94f5d94e63d6e3168a7c9eb309fc790432d84fa0cb26edc6271c5d369e7a8885897f307b42044bc397862fe45ed820d1b712f0e6ed8bc31b4d157e2af8fce930318a44c042479b3a31ac1238dca9eaf243c7aac62911f13d4e31389d69ea3189c42b4f4d8182065252dc62714b53cf62118d6a9e77276c31689ce943318b450c4f378b2e244431691889b37085c10a820f1b353c5623491709a0700ec01c8002830f036c0c3439b8736340a787c5cf039d1eee16f85ff0985033606680c31ce61eea782c62d11ed26ce4d983fb138d353e1468d4e91833bec460448981ee122263ac5451cb631d42b04efb921e0ca4729850b089b11344864ef996ae18b45a34ef78d4e0872226c62d11f1074e40a844d075614e42e790f52066014c19381d30142030c07684191d0d3bd64ba813b166101962748064897317bc25c4ef389d22822778c0850102099a777d183019d3bb60108418833f3ee41c5819e88a3186c3b8856708a24342775d0090e8938d62b4848f1c693a162e88a449ac30c64504406583b201947424a0383b21e846b082db07320ea46324065871601923b0c761140507460e88c5c9dcf159c7604ee58756306a643c5d11da51e4e5a4857903a21e4a03bc7a103b201dc64385fd056e1e440364d039a060b72416c82d09d220ba76fc1d9074a019265ec53b197a1302236c39d08d93b760e2904898db0a2450549fd851a27f21cecbe9233e0e746364edb917a18bc4814ed584ce40bc1344ecfa02622d265ac20d196911b6170846d17d139f62a3853e8f031e0446d41a381c641aa032c7a5034601b42fe80649a0717fc73e491d869a340a17bc53d05ed1e76072891c89ab034c26a436381c60d8a12ac0db04a90c7618e919f0f3938b68cf8e2c8f3314ec3cc4ec98062436a330c3050cc13b1622991a69d7f06a48924ebb80763b3a1c6c6070719046e024811a9d7317347bb4eb79b2a242a75ac0e922d10d8e22a836283471e840d14c6d98da0b82759c5671d650c768cf831c9d67123488590d0914b229427488a69d53189c36b418d831a05b2751c3cd093213ec56e49ad8c4e26b274ece2b05bd3a5e2a18a429d2b025c7de4e7f89260a5a73ed03118c92aee27285610165280e5018aba8af30e9c615919a894f152c63c43898af20f1c1ca84a7071139ee0ea8e1c9bff18a4538479d8f3a41f40ed8dfe9cd30cbc2004d438a0a14ec6a187991692063c1908daf1da6434c7e94e2f913e0c6442b42a784b20a9a098c131093e3f42647c4fb079a389416e4a578a0a323a4d6ce2f135a0c6452b4df39be6180236bc6d711d125be313896e9cc7044c6554e5b88fe121c63c4e478c5228fa722c60d0c1e299a721c2ab14a534ee27d8c58996b09bc77d4c4f8ad23bba204ccb50812313c69d4e3b8ad238d61fd875094cb182c5324e2d97d20b74715c3a7072e3192713d003107d128e01884a315b938962ff82b915b9387e63282dc9c3b0adc16f49418c5225023a8c2b10ea12996306860f14c925b6314896c9c27044c78a4dff83aa30aa6fdc6050b9e38fa6f5c5cf1e89375e2528c2e9b7704d4044816e9b5f0f3c7fb832098471a240898c230d9d36b68be88da9b47030406684889b4303040514d97a276111a6cac8d709d22392295c52b0c490786019802103c1170e00e80a4836f06dc2e14d8f8c521c226c5c607093618026c1c359019d0d4e1a980ce9a73) (q (ReplayFast.packedGroup 6 0xb6c01685d103b2280c28680b3050639ec87d8ecd06ca2f0a032c5af005a0b6c59c863f077a309c53286090ba20764501852b061a0c3c46c89950efe186c3b8871700ca067c5314995932a3adc1d6848f0f0526560ec85d10c361dc43bb87170e9601940cf8b13216a2c5a46ccea90c4e299430d87710e5a2bec6458efc861f07642e88a65061e186c3b8871711b2067c0328b14877b309c4528a65132a0ef44cf899d135f189c529499d8632186c3b887770e96267455490531505267685a88ae877b2a4c5558a8515620ef454e499594ca18242e881d9140614ac186861b0ee21ddc38b874b132a2674032819f1531267654a8a49216a2a424caca9300ca2a7231fc859142645840168c2705b62ce47a98a65135e26544f5863f133a123431389c2933b0ac4773838f108d26564ca899c935f3d4c30485d1140614ac186915f0c7e25ac3c18f5e92d7123c4df47838ad20a5c31387710dae3daa31fc62713750c265218b3905b600b461385410c561e8c82c87830c7e25ac2b4830914d229541a0c94914fa29741a08a6e86131a84158830892d731f45aa430983da15a4372872b0bae1b8418447838c5607521ccc62716810b6e304802d0b9a0b6c2958b3907321e0c3d1896b135e2824525865f14c1292e30485cd0a561784204c2b110322b2c316840916862c7c1c78ff094132c8c58349af92d61e0c3d18609005a173416d852b16720e647ae86090b9a14ac2f0841385622b2c4b689af16aa2cac7df8412935f18b42048b4319262c7a4b6d0df167d25ae304802d0b9a0b6c2958a470f072ce401682db0c12173429588df005a0b6c30485cd0a56463c01682db0c121734295896d0f0629940168b3905b618242e6852b073225ac2f087a78c361dc438b86270b6e414c5928adb0aca1e9a4b5c6090b9a14ac56547838c1200b42e682db0a56274a16dcb39005a0b6c3d08a09148e2414525858512d61e0c4b8496b9496197c40c87a320b24254316896a8cbf26bc5344585948e292c82c858485c306e417045858cbe3d743d1909502761f7484d85650b0a3f1c5aa496b92d62d0a525c7a320b22c2c4b28a6112d62bf2523cbb5154d282659c82db11be00b459c82db0f4228242db8979128125b618c8a129283299430d87711596291c4b6856512ce0a5c4a04967891e12344b34a4794ca186c3b8872d0c4e2874523829714da3a4c5334a478aca35e23d0c5cd0c121e8460f4a0985b6274e31389cf8c522a924cfc62715291e860ec871085b72ce430490010f420b6c45889050f6b22843d1905905622b3c75b85651d8223741c788ce85b71e8430490011672299416d89970f6a1dfc6ed89991412296a4ccc62714bd1ed675487b5063226644cdc6271361266631389bb13860ef44e947b58562186c3b887170f6a189c5928a1d21791ed63138717164a2bec3da8af6932f189c48142db8c124004546899505b629245258a51077a291a16dca650c12400416d8319055222944cd4995932e267c4cc83bd1329266e540861b0ee2266c2478a090ec61594541499b9522273c54542db8c1240044528c4f061a0c6416d8997133626540dc90a8989f229453286092002186c3138771152a414c5434a8d8c4e2ab2540ca8d15323bcc54047a1805a0e663d081d903320ea41cc8c5c985f18b45534b39805a3b7c2d74b2789d6229a4e7c49321791ed62b28e7e8f471e8c534861114f11e8e3098615164d1e1e1c6852d0f45100e5038eb314150cfe477848f0c7a24042b488fe805b16bc01682b9056e11f410187910f0e076c617833f0f6a37ac2a680c30142100a19fc9cf067e424a4e7cfa7067f273c59c8541067d273e23e8203005a17fc15c82b70f2212fc2a089cf16731e1c0ed802d05b23afc79047878f0e00b415c8c4f08fa080c2a085ff056e1e4425f85fd0b2a173c59c4c739bf6290a0e9cee503a5313e15c82b70bfa06641d48c7292f325e45094b538cce32ac56549798632463a31fc62b14f62b4c31f89789673273c19fc33f13b7313c48749cf9bb63c3a0eac1d513b5219643484eb10c926be2738a7292d715943ee463f956a2ce431f8b528f07139c4b541d58c5e26ba016c5af03aa00b416f87830f0f3e9c84947838c121644295465f92f618b44b844098cbe2ba20eac0830056006c04080bd05f207fc0c98e5906621e1c2048782805b0b7c0dc81d51f4e24447e382dd06620b7c0dc81d51da23e9c790891110e23bec316802c83ab07542d748c1959e24120eac9cf05ba0cc41ae830d0f6a075478788c1067e313e41d890b116222844798c4f10e13c3e78786271fe93c3e532861b0ee21cb43138efd145a23c41fd88cc99172c341fd8ad683ab0b7c0ea8c8a9dfb236c47888af203e20e2645ce891e41273e16e8331157e0b7c0dc89cf1e1e3f3a4e7c2dd06622afc16f81b9061a273c7e58ffb2029273e16e833120122afc16f830d03aa076c1d28c2b0986139477e8c8a805b273c5a18aa7051a00b277eca650c361dc439686270c5225bc7aa866715ce2cb4552813b1df9402616f82dd06622afc0dc900920423fec7e55021861a3f2c80aca650c4e186c3b886290e7a273459e8b411db2285a804c2df05ba0cc47908ed186a2381255fc5331573141463a4a7f83aa076c1d2832688fb18ac23e47a596060e3c57445f58f4a3a8a242ca7d1656) (ReplayFast.packedGroup 6 0x2fa465e85cd0979047601686090f7a17242d74099836a305a016c02d08fa07641e6860901321e2c16e85ff0bfa45c204cc02d08fa07642a1811d0a8e0d442d4854b0c1210a44888905030238940908d05121e02642044181805a11f40ec8543023a10a448885a9120a0d443048181121e0d04204c40910b110a601683a18a863e9a090c3cd0b962f1c09087d5099d02662e98c891afa02647b08c168683134c6828e791af9076e4fc89f513ee27cc247845083b300b42a183410b5e11f4016811d0a8e39ec0ed8c1703b2189c4ed43419f8224420ecc1d914060d947da41db88fa04741d08deb005a0be42a186c10ae21e840cc817f03b631946eb411d823a2444016811d0a86463219dd1a905bd0bce2bb836f22f106061e686090aee45ca08ec181023a00b42a186271b5a201431f411d805a11f41a0854b030218242a1849909f63e547bb8c0f1d4617d46478e250a8e316408e8b590c4600bc0dc8147061a405c1c58c17191209942b1808905e63bec19d8af5169e3dcc59d433b8b1224142c3873b0dba10a419d85e2885325c4214895a8677161419d4589954e2a242148aae85e7189c4e7918f0c1e0ac417986291eaa1b546038b3c8b0b04ec7d743418b5e060601685431cf616a40ff85c70302151c60b853f02aa321c2c2858906822d545ab8b3b143e29f455b897b03da04ec77f43418682178e3168a72868316243168b4716862ba459783fb068116264ea8993134627644de89c7136626143098569091e1d422c2c02d0b52171c2a181810a8e14fc64384858c4e0e0e6ff860f0c523d545658a1716822a945968e3515cd06062e48e7d1da5033610f83f9070500b60c0802d1e6e150431a8589030200b40668c270b0a16a434d8665090a243c3508ff50ace16142a28c27082a178c32288f28bc705542f1469b956a2a5c5518a890c8a2aba31ac02d019a16142a28c27082a16240c090590c6a1994242890f0d42414434d8b108d43309c467469b8ace055482c90510bc71fec4b28afd15b2396c09d83fb0bc635c2242c69b0909199601685a90302241231ad059156a2a5c54490510b522aba2c4c0cd03023b7c29985410b12139431a86650d421af459d8a7d12f61ab459546bd819a309c01685410b0a1a6e317869a8d4314cc350469b8d36296231ac81318ea2b322c4c181019a309c01685851dbe151420a81550c6a16243328b3b14fa25ec5958b5715ea04ec24982b10c2a159c848458983020334613802d02aa16142a284151dbe18d4332802d02aa03342c28545184e105431786bd113a2524537858914b91af6299802d019a1614613869b0a0a1a863db8c748d370ac46388953158a2b4c56386150ace04ec24990908ccb14cc3f68ab90d4118d65a68aaf12ee2ccc576858982760fec2828d72830306042c488df005a03342d486350bc216240c0865f8c4e391431fc6291426463c5658b3d1ac22b9a31ac02d0b5216240c0863f11be189c31a8e45231e284c7aa8acb06322874228463f8b12033401685770b9a170413f86648b1315040c08ea9019a309c01685850b5206042c4459792ce2574249895e8b0b309c30485770b9a1a5c29585210f9506060c08fa688072c9c45440659ff616dc3138e4500ca18a47aa918f0cce1dc45528b2d0ace39fa0c0c62b0a0a14cc7998c74819b060420180cd0b0a00b2204c409143103360668403030200b42d48f550166189c7228e2f0c522b2c3338b3d091a1142212c5fd0d35100e0c080cd0a82100c2128859121e150482c8911120a165c4968d4f129d165e2b388eb11e622c445086150fb9100e2128181019a165c3138e451c5e1b5c486861b0ee21dbc39e89031dae070c20145978302033431388051c5e1b5c48689bb13a225ac22845899bb63dac3b886270e7a1cb448685891f9a1eb22c4caad1dea2baa212c5a90059060623e80cd005a165c2bb835104e60b6c2a681810b52162440683f91f06244446e88eb120a233c8c4838f0849162611b8e051c390b6e2bb833e84e715dc30485450a8208cc01983c72212169a119c5771a923a241199157005e12aa066c0cd04e600b416d85858b52104e482891110b221c4487840983860a3435e8c2e85b714cc14082da877b141403a42db819a09cc0f3854102aa0b6c15083311eca0c2648886a10c5e27fc569828d044237e216dc2a1130a27644d18921124e271c110813b1abd09ce01682730611033601682db0c5616a41c6854d019a0f2c186918f1ff6183c2db80650ee21dbc39e86d313a60ac417881e90b4e158c2fe90bb0b110e361c68e9c861315dc35b85a90612153419fc3cb08ce0dbc2d343098f0e362a16dc5330c560a061018ab884e709cc35b8abe84e715042bb81ef06b6169c14083c71f7501964bc861a805b2ce40168065067e0c2416d8a6114d229e4539865f14ea09cc2c285e114b90b6e0168b3900ca0cfc1848a4705b63be43d1863f05620ef42e98f4520b224142c288190ace3ce42eb87d8877b1e8c4b6840908250cfe03282db0c7e2ce40168c27121e22c419f89050a821ed21a0c79b185242d219fc8b10c12174429590590f46242c2b4830f068229a2187c2b103da15a437285d7122101960328b3911be01948c78b390c7e0b6c0328309005a274c5658a6506320ac43d3861b0ba63d143b78941067d0c2631f83091672))) (q (q (ReplayFast.packedGroup 6 0x28fc17a839d1c6e123c2a38b2c854f189c307819907a60fa41d4838b0b9215c48c9836f052e1814184838d027e3fbc295821f045e1e44153839b073a0b6c4b484e91e82186a1cec113219617b21cdc48b1be62872153c963152a2bec16d813b15ee0a9c2498512871b0c2431381990b520e2c7ac836f0d860e341cd891f12560cdc274854312d10e6e1558e1309d2150c474438d961226ec56b8a0712c607b40e0808b18bd0c26313819907a60fa41d4838b0b9215c48c9836f052e181449c8a35061204fc7f7852b1452087c1178a3b0f2204ec16d82a7146e1b8438c8bc4861328c449c86c313c2022c1844389937617b448f436f988e3e9a1a0c32f06d90cf63148627142d0cde307880320a90cc67138319063b0c7c439430f855a294a184c78100050bd68c783131ed61dc44b786c90626185c2f68aca85bb18a483442db894a37ca09fceb900aa04fa153c7fd067a0ac451342978c2e0742149cc4d089d0a2e3e78eaa84e715dc8bc42339d9a0fcc223421b8b9e402a0f8c86510e1075e1f9856083ab07c4357856083a300b40e5c32308f9018e47983fb119d00b6016834d00c5071e211841d18c5060631388588297189c573411d92462f8c1028bf280ef14bc7db4063829600b603b8547023a01dc2f081c7005a047403b81811bd615041c6850d03a20e241a882030a62182403185ff0bfa319486181cb03163c545a540639bd6051c1a8860903aa0e2473380631cd6313465383f683a300b403b81c70302080c08e838906a207420eac5490a463a3448e41d185be3194861809d074631340c58447080a033a0e3c11d00ee37ac2d741bd9cce0a4a0c0c02d023a01dc31581d70a82060208ec0770a8e047401680770a6206f410d8ec903a202cc0ea823320f6071a119c1bd0436047401680770a623b240e880b303aa197a0e8d19f093a0e9c1cb81d10069086e01680770c1217346fe41d5805a01dc2988c87037b01dc2a38077005a07540de8531145506f60ea8077037a15dc2a0838d0466060410d85a7076625b47ae8acb016623f43168b2b1f7e1854268423380ee15040ea838d03b7463c30781da84370d44304836f0a4220720eac5a90379071e5818b3f168e2c7c3d287f0837b16bc0e381bd005a01dc2988ed3040604740ea85c90a8e3cec52382331eb608cc56587a31df218b45aa821b165508ce3d18a7316862c0c5a38b1f0437123418741c7838e16ba0edc0b30c4e18fa0e3c02d037a080c08e81d500ee14c476985c90a8e274c3138e2f0c52299458e8a7116022d045a2848d0f0506f6521811d8a8201de03b811d005a18240de853d1e9e34f47e182030436104a0dec077122201dc8c6811d005a3544668811d005a350c2a18537031e01dc0de8a5514ba29bc4f88a690efe071c53d822107f61e7c39887350ea61b9c0b685b9026a401a0e3c07713e229bc0168d4314c2264c30487bd0b922f2453a41bd805a01dc2a18d431162216430487bd037a17542d482b120b21e8c479890f121615a414b81390e920fec85a8af4837b00b403b811d031e14dc6a885431a8618243de85c904e60d4456a88c080ef376c304811d005a01dc29e8fc31a7a0a2c0de918f0a7a063c27f83bd0902227455d8f6b16b61dc439681c7038626341df898e838f279c1df89e2837b0a2c304811d005a01dc29e8fc31e9e34f420d82a70466284c0ed8f550282159c158860f1ed62d6c3b8876f0386071c0de873d0e9e0a5c36987ad0fc20bd424a86291419076e509860f1eaa05040ed81c316b50a9e08e802d0c1201dc69e820304350a2e304811d005a01dc7a78d3d0406086c2db42338a7a38b41cf84c5103e0d9c0b6421b8a8a0d443d780ce8243014c15340778c5201dc8b6812083df0b6c2a641418c4e36b203bc077023a00b430487bd1aa2150c6a1812106a2151458c82730ba904862d780778b5201dc0a08121005a047417c81d509090506090802d023a0be40ea80771426274c0f786271b5a05040cfc629142d05066bc8629165a29c4405880903da0c64247860b0b923dac3b887770e2e1cb414b86a91f72067c3b282330ad615b402481b9028218dc10c821b0c920a2c03742338b9215c4247851707f216fa0f7c02d023a048417c8acb03ab0c7429d8a7e824300b408e85431a8618243de85c914ca174429b818f03aa07bc09082dd200608cc6ca83191ed61dc43968627143a2cd457790bf1c790b763138b508467189c5844121824208cc44e8a5b0ad21dfc31389ef14da38bc11083fb0ee63daa119c319145a189c50e8782824304843138ad68243266438a86270ad22bdc57d8121140d07be4e485430c121ef42e485d103aa267c4d786090f7a172429b818f0632189c5598aa1153e13a47b587710e5a076685f908c83ab457c7af899b14ca07548b0896b14ca3e2c31389d71c7627120eac9b912fa26344db89b50ad204861fd84930ea10476521802d023a18ac0908f65066218243de8c2703ce44ac0ea41219486048401681d9023a18ac2a18336824316a409041d5861207520ecc3311c59075e198839a824316bc6398e970241060628680b3030104860168331073a04743158a0321d61d8208ece97005a04841988609023a15dc0f786b70b4e0f1c1e581d7046506068328f6515920cc41508ca1051a383a08ec11d14850486198860908da) (ReplayFast.packedGroup 6 0xa06311817283df185c0e88cb10b9a40441348c7908ce16fc2fb8fd5068107561a6809b011614c40ea829d1c06152463c80830e6507560458531069a0d4404d861703a232c42a48c7920222ef404a8621103e3e9204dc06d011607bc1a6809b0baa011c30b81d1212e07542db409b8c2e022c140809a83df0a04045861706a20d3404d831903de15dc179917922de44b204dc34d232e07441908545065e358c04d428180da022c30b81d10a8e0a042ea80471bfa150419780b30a1a2dd2140c54700da022c298861703a215041a8834d232e0cbc1c2818b06da03ac0b7881f08c216bc34b880d0c4245420edc61703b5075614081c50c5229340ea87c30fe61b345728aff0e820e0a140c401130218a485b89ca81170d3c1408a130502022c1df834d061e07143138629231e3b748ba8aa5149a2d143638f010b9a1b745a08577023d0c3e2048281811601b414089eb061e0d3431389911342247c4d88337071a150c52b89d7138627142b384930276430469b4337923e26ec1c4838f0d9a0e743a085ef0b0d0c3e30b81d1078d0a06140834d080a189c20984290a660cdc3b88f6b09ca0c3c40d8c74861f07148ba830f0fe50cde0e2873d0d923b5c19b4429838a227c8ba8b0d15e2096c559441381160a041a684050c4e071430b81d1071a04a43b88f6b07670e342a18413055a3c9c78086c70d9e1b7438e900f0dfa2c92094c1c50d9204a47938edd0d450cde76e889c850301b41d9834d0a86189c5468b21055a150477a8d591661022e1a78281011610245098617038a0d34313862912de463c5738aa5142e0cdc11e8f1309ca0e2c1c7813b1596343459644098c2e074484b41d593d245d450a408b85020d341018405081210a4299854102aa3e2c13c81c90ee2189c7b589a1123e26c44e284e5011604ec0ea8c3a88533e2c0e486271376268412d89b0881315141a882810c4e1024299886f04f21dc47b584e515e5102614086170c4e071420482790ee23dac2a18ff488272a7c2748a94881328044fd825b140d101630b81d12309100615582ad13150f2e0e48d32878f189c4c443bf80da16da140c06d050216da1d4c4e9091a3d2a140c34f00da0ecc1a683a90a660a021d4c5430752189c4ba8b2118462c121d9c61703a2189c52043a992962a3c54d84e904990e36303838c873723e427588e6871b17343c243838c520e3c384858c86df06cc2e0409b8d320d2c04d433d9efa205a18cc06d0c2e16ba16dc0d916d90a9e231856080db01b431541d98a4216fa0ccc1130be504fe491811d17a904e62828d6c80db0d3c036409b9d5a170c190406d852e0cc40368627113d01b604d806d1425026e04d813f052e13943158f490801026e09f8605013617443de409b8c4e04fc04d862b0c1e186c3b8806d052e26244eb818f0dbe14dc0b68135130645ec1a689a08137172416d813e80db04fc036809b027214ec7bd8ffa827301b409f809b054e305419b833c813704fc315806d052e185c1978f0904fa305470f406d8c4e026c0ec85d10632066409f82a70556181430b836f00da15bc3de813915f10dbe0cc83190136139409f862b054e0aac30b836f15f216a409ccacb0c1e13b45a28b2d16820fec247856902710dbe1f283ce8137189c09f81990c5607642e88605054e0c64307861b0ede1b4c3de87710e2e0aac1a6862506de0e2c03685fb0bfa15d42b790fb05f2059c04d919902210dbe30b862915963ee45964199863207642e885710332454c2df431983b23a1409f409b8ba215d43f3809b21f50766313839b03b20dbc1c686170b520e0a0ecc39b027e0dbc31582a7052e185c0ec8319066d07660c7853703b2189c50384e90a86282a0ecc60f0c361dc4396862703b10e6e153854107360cdc31385471c6d0e6e2a0833c871b0d3431541d99436280450381d9141d0dbe09f831d03320e2c153838d02820dba1c6c5c914890dbe307861b066e1dc438b836f0c5a281c7dc8a0e86df4204502431d8b920b6e30287bc854f04fc30282a70a763cd414b9097027e18ac14b8617065e3e82153c297212e0a5c1538887027e18ac307861705b60c662728e6885b7186c3b8872d027e063c29b82970a820c2418c81d905b50c663138a3a8613189c51842a78b9204fc14b82a7008e0b6e3138a34854f172409f86050f7a0a5c15384ed21110a9e14b813f0b9218143de81990716183c30d87710e2e3ee46fe8a3b0c5a28e209fc13f052e389c153813f052e0c72153c13f06260a5c18c883e849b044c2f5901b0c3504fe313889f06de189c09f862b052e181430b82a7137628d456b8acb049a17442958afb19160b6c2d48b0885b70aac586860f0ad2150c57b8493027109364b18b0d140e415404581c10d9a1aec1268221069a2a52153c2970c4e22241b78627054e20e430785ed0da21de416d861a85eb15a479742db8a861b5a153c627027e0dbc315829712de391c30b85ed022618a436686cf139a2b9c5a286bb0e3a2d4c1538a17011607041268221069a2a92153c6050ba239f4312413f852e0cc40cc838b0b920dbc14b8605054e189c513894714be044c3148a7105b604fc2958a531aaa29b216dc627054e06641b78297144e297c4a3862914e2044c4c8838b13de07047b784e90a86299a153c19907160dbc14b86170c52189c1538acb12de)) (q (ReplayFast.packedGroup 6 0x102601f806f2302036c6c443c78f9e399a19dc60906f60cea1cfc409078e217a08ec39f081e104c102811d099a2e8a209cbd5099a2e82207c923042608346ea4409851a0a24461439f873e133468887b1174d101e1fb840588d242aa201c8e9080318bc45b439d8c5a215a147c39d12fe269c14789c2873b0e744fe8ac2878f0a24148886e877f12ac0de43b799f2209213fc27f1fc209821d9c81708210ea6079911e873f04746d9439d852231b21cdcf6710510e2642283418c5e215a193c041076d0c7e40a806c863745fc4384319a21a130218bc11105950c4e5ce8d47173a3124654430b98b62af2184c52f18390bde3168b1a853f180c69e4293995e000a09cc5330271096e43888cf0d3e029c224883a849f0c7c42741cb849e072c127834f062d093e127830d0f71093e1868ea7069e19ec42788bb06362202117c0030efa092466f4211842208ba126c847071e2122117cd9b179e2f32108c211040e08545ee4103820620f40e2885a84071b3436386bb0dba093c6dd8e7683e31f1c748812e83d3205c20b41e78a0e3a920d8c62d1211067e2fd85ff061504a631788be823f06d47f74103839242e204dc221013645ea04ec61703a20cda034c0850e15012e315802d852e00b201ec04b007900b6198802c8097062c2e58e8b025231e201ec5cb1d1608ba016c02d00d214f401e86071caa01a4016804b19fe0c82025c02d04b6062c01e860700d20bdc10183511a0a00b412d818b007a181c03482f7040631e471581e7053e0d9c1a88047026606c40818463016a11a408f804b073e111a025cf6b0ede1b4c3b884ad005a14f420d809d02ca110c21284c5098e0c9c2d3848b033a07a41fa9167033e012c44382790b4a27b20cfcced19ca33846788cef19ea0a4c2f280c8820700b412d806906a200f430382f7040631341cf818b016a111c016825b007a01a429e80470886131c04e860705ee080c193819d098a122c21b8e2b031631e42318a6503623dac099829f06ce12b420d8469033e3d5402583f522cd012e7b587710e9e1cf42b38b5b0f5a1f843b1804b02061bb41b983711c41067e6728cf119ea17940cf41b18c2e100c1cd81f118fe42120cfc7710d9206c48a3403d805a01a42c1819f069a00f412683691ac909363cb81990195067e126802d00d214f430b858303be0cbc0cf86251b1e2d920cfc02d04b6160c034853d20fe062c12685cb219205042538617065e077c29e907f0a1a0d441b481e7189a1f246de819e8527039406e8bfe84b7185c1a0802d00d23a545ae41b18e9e09e44438875111206c4442422f9f7a025c094891c807b14f483f822f053632246268407007908be2e9809f0a7a1e5c065822f045a078c1d18292849b00b4034814b005a151419080971239052e04f832080d300b42c1806500d206e47eb834d0296181c29d8f69049a1394641424d8a763dac3b8873d0b1a0e2c60d8cd88297185c032824d069a06e484b86270c52052c565825b15490936016858300d2019430b824c84e700cc815424d831e14dc197817304b23c220e7cd5119a106660d48c1680d3077c032402d805a01a2094c5cb147901a619880690c55047e0e78a2280d301a4016c617005901a6034811f0c0e14e472a8199025209343138629231e284450b424d8332425a0e7c60d0c1e09cc4f2419980d20ef408f412980d206642e981cf023f047c1a686170252189c314896f15962a9412681131c6e151c3748b2c8253150c3138805070a0c247548f6b049a1dc452f86c902520e22184c963129a25a427483a90ece3daa08fc11f212d06660cc831306123d52189c069077a0662184ce2b00d109ce0e485e88333066418480690c2e3d54313862912de2b2c2e5824d063238dc8bb827f04e50c2684b8199823e0c240cc8627140e0934495430984f21dc440281990c35047e2a0811f0333150c754411f8c4e3dac51a8a3b0ee2123c38b8781096d01a62c1861703a2047c034814b8c52052a08fc62b023e01a40cc813d0372189c4ac8541069a2b847918a8683330c4c52d411f861201a6315833100d204f40dc91850c52189c0cc81df231e284c155904922ea3c043638f5516821b7488985cd0aee047c5524199827a06e4313819903be0e342a1834d14ae0e143f982cf16522cdc55987ab0d8d0e161568e42833304f40dc862703be20140cc8385113e0aac82487f30d9a1b443a087790b1a186c1c78b0d22260eca1c2cb0914ee3bac7f541998c4e3c046ad82ab0e861d1452f871d0da20e3c0cc4069870a0efc1c2806912de04f40dc8825073a0aac3f9883680d301a41dfc313104901a609e81b912de01a482486270d9a1d042c6838f12c501a649e838f0b1a1d0c2a1871d00d224fa1cec13d071a077a1c2c62712710e0e2a28d82827b04f431543198c32189c8c78a1707962d0209ec319027a019419bd185063e3d4218ccddb00c90c3e1888edc85e715f420741efa13e07420edc5371985063629b818c81930dcc762409b83921b8a045c1590cd901961a78064810707441974065869a026c036808b05e6019470181ef06320c3c041854b03b5020e1a68c79010602048a680c8861f173478f916b191107be29d804703ab09740b9406580da022c04d834d03aa0bcc30b81d1196231e40f785450a9601920edc54503b50bce0c59011012a) (ReplayFast.packedGroup 6 0xe407b81851b0a095404880d117be1024323864d0cfe1a44082c1830a9e0b0c2878661028a041468e409782b201446ee803901ee06146c282550bfa17fc0488de301a203045b5824517be016c2048b691e2e31ac0758479012a025c6e883451022372c6f084530ed509160ac80f380a237740488de3011f03c40738dd118d6108c7fe865d0e263f146f3405181e62f7c02880f317be039c63581851b0a02ec0798bdf049202446f181851b0a00e407b82551fba1a3432a855101e62f7c0738c6b01e237440688471011e091420f83791bc109560bb86611a3909260738c6b0082334a079c1851b0a02446f184171a3a0fa46f280f3099a09520c2c1851bba02f406180c1188a37443df8c6b01de2f7c0488de3050e106c20f8de106f212546ab824507fa0df2122c039018202f41208249048a36746e581ab00ae0b0411b4185818603043df8c6b01de2f7c0488de3030a355c5b483fd82be334a0c2c0c101861efc63580911bc6108c05e8c451ba203bc5ef81851ad50c1628783fc830b00e42fe85ff01822dac1208245060903de0488de3099206146ee80f717be460432386f50ce617c46ef84e109da34721fec3fd1bc103de26480911bc6034407380ef087e31ac6c28ddf09ae13846f28d1d0aa203da21fc1851bba039c63580911bc6108c26485f10dee195427441858122378c0c2845501e50c161a28dca830b132401c80911bc606146f284d709b2377c68e83eb17be34d4736843e830b061427280390bfe0c141ea84e2860b00e42ff83050212138456e418580722f7c26f81851a39137e0488de309be36142a880d102ee13b433e86770e261a3c7cc8ffe89db132421f803889bf132401c80c301821efc63585df0c8e19cc20b8d1d087f147c6c98d56882f00e40c2c30502123d1a028c3eb1bc9010e2a88f2a8073010c6f2805117be00e463580e91b0a02446f1855101d637440c28ddf08aa379c2f284ff234506160c283d187a637720c2c0431bca01445ef803918d603a46c280911bc615440758dd108121944389879d1bcd00e60c280bd0186030401c8d85188a37440288bdf0122378c2ef86510e2610fc6f34287882e35aa0cbc4531bc1061605e80c3018200e46c28c451ba201445ef80911bc6106c20f84231bc2377488b85b11bce115c13885e50bbe191c38085dc81fb2dac312403980a22f7c01c80431bca02446f185512386192432686550d22149c6ab80fd1bba137c0aec41b083e145a07ec05117be00e48e186490caa02446f1842309bd014607380ef18d6361402880bb82c2334a028c0e718d602446f180511bba108c0218de501de36142a880d11ffa196432e86910e2611d405b8fdc80a301441ea8dde80a3039c635807901de36140788dd1008637940488de301a202f45b583d11bba01440cb841b083e37841bc8521222e454c24a850f1aae05740ba80bb028a03f416540bb88aa01842a886871dd219fc38980bb0d16190c1438184832f02446f180ef1b0a039c63580431bca065c1b144e981ce31ac07784df1b090f460778d8501ce31ac0488de308460d8c38786f12232334a021c3f50085065e386865509bd010e2768c6b0122378c1ee8ddf0186030405e8bdf07a23614622850d008613a40dc80bd018603046c28c451ba202446f1803906e2065c32b865d1e061bc438985f103fa0e4c7e286110b3635146ad4197817a030c0608c451ba2156c01c80d10eb2023c120824502b2372c0cb834d1c090a5626485f0808737446ce82951e86010a286c4ed18d602446f1842309d10f466358bdf0122378c22a80d107a21a3c387850d1bba144c23a85270836107c6ab8517a2aa3782289c0910aa6378a286c45508463cfa27fc03b19a513b61ee847909d30fa46ee447981d637440738bdf0122378c6ef80d1007e01bc32386511e2e1c4c23c85e51bcd11e60488de30dea17c426480e91b0a03ac6e8845500c2034489984791bc2153c2308d5700f605d40068de6882f090412482451b3a372c02b8f9287a33c5c2ef429597be08447058d9c81ef05dc66981610cb6441a079c3d31bbd02466f380f901e603b463580f71b0a2f7c01c91c31e2e016c6e880911aae05d4618845d02fb0f646ef40918c921954323817d1bba03e46e8827101e62f7c02d80ed18d600e403c80f71b0a034414a873902ee3474083809108423784292911b02ae056426a83431b950246048808f048a056470c8dca852b03b463580f71b0a192432a845d08b6377c6f084e9102105f607c8dd104e203cc5ef805b01da31ac01c807901ee36140688b6b07a2377c22e91c30c8e192432787390caa1b140ba81771aae347420b8d9d1f3e09240be82110529105e08380bd1e8e44f41828417194d13ae26c8d1c89d3106c26fcf8d19a5088615681c91dae088439d86dd067104463ae81f7169619e408840cd8d121b1c74c86dd16e603343fe44b98b161c7425c4203855a07043e1828d0405134e0e588a089a30ca43e644cf81b63f62262cdf51c36083460844bd823a2f0a24ec6fb0e4e13d224ac5252259121623180ce88fb18bc444422f845e330203ec07d1b9911b614681ed1e5a4152228c28d03823292227cd0300dd1126030807f08b23c1a214c1cb135a3d92108c21117a10e7e1cf8388884b16ac0e8441789be399a209c4dd1ccd103e229841d0ee9)))) (q (q (q (ReplayFast.packedGroup 6 0x34669807b0992135c26c8ddf1a3a115409b8e6f220d01ee0388d85001a334c03d8ddf1c96204428783df1aae0ebc5ef407b80e200345b5807b17be176461e808f0aaa05b474785252115023e03d8bdf0bb201c4230816d0a62153203dc0a11bc6115403c8ddd06e201840388d8501c6334c02483f9230219d432386f50cfe17c4308808f0a9e11846ab807b020205d40ad8769028a3f243198e3109260ab42b68720811f02846f1845500c201c46c2808719a600e4067826b011e355c2928495082a00c4010838701a9023e03d817502b6133a038c00d07de00346f180a7011e00e40388d1d02660d6405a407188aa003404780791bba01c45ef91811e2e037c02d80390ab6118405a8d5704d601ec0bc8f06811f01e46ee808f0c8e46040388bde811f132403c8ddd001a1bd42f884d71bbd01c6038808f18d501c603c8ddd001a01c426480b7015a377c1f88de30026036421185f108aa0564781870f0782397205bc071011200345ef80d309ae2f7c26480791bba00346698ddf089e191c37a8673026e02dc87484ea815b01c426b800c80e3003403c8cd300e2355c0af801307e20f5a038c0710019029e1ee8dde81430fbc006407987d20036006807918d6005621b843501f900362338cd3002a355c080807918d6379401c80a11bba003405380a5187a05640108bdf1b320734208866b015a143c5b8400d99a602846ee8049002a355c080807b00f231ac01c8241001a0084026805321322f7c6ce85b100b602d4135822d1b96068411286b11e2e18e48c0837102fa378a006c0a11bba14842338cd3002a355c080807918d6379401c8b6b014605646cc866b0cfe00346c2816901721054764912f0a1e05140bc8d1d0d263d1a006ccd31bca00546ab81011b3219bc0ba81eb001a378a05ccb6b1d1d028603c8c6b00722dac74f842f1d1e445a00ac07918d6021c01c84670a4a033c00a81591f560554017801d006243bc05180a1095210dc115827d0f5234e200ac0b91bc6379403c8c6b08ce149461c8ddd19a612cc0248039010e033c0868d1d01fe366433586711e3a1bd437991211bbe392c0d2841b07220054088815502ca36142a881a2822316c41358335046a08a46e5410d8a4a119c0438039020f041c0ab83531e8d0386378870f06c502e603c8c6b007210b42928495017200c4010857d01ab3ab45f680a480f3379466980390112010403c8d8501aa0584009845f01c2355c292842b19663774259810d1a3a03fc83581890a9e106c3528460821b149488d81830d0a368a070c0791b0a334c0b080131bca04040ba800d0cde36640708ddd0d1a10ac3408c18801b1a3c0064079810e045c5ef85df060a045c5ef8de50bbe19343938cd30a4a01e42158e5f1bba132425984f080f3149408684670026056471c911b00f239c2086c1170072119c5ef808702ba355c29281bf0026056471c815302aa04341a58110837f021c2ae8461094e179a0aec37f19a6057c2074117822e0f6c08b846519a600e4009815902be355c5a5852506ae055208bc3f319a6004c0ac815f1aae446c03c852508ce132c738407996d614947d58559006244b47e18e64808b3e040374013808a2f7c0098cd300f204046ab8de30082057414340798026334c020804517be0a1c2ef837d083619241208ec3022e045425682c700f2164c89a40798482022401c83fd1c22091a022c3ed0027378c6ee8ffd0cae19bc7818b6917be334c02084171bca004c2588045022a09147fe86570de23c0c329842300f201841b885f103fa0e4c3198611037e0abc695404599a603fc0808d1d1aae136c89e82951bbd004e7fe86570cde036402080450026045a20bcffd0cae19bc06c84b31b32004c022440f810e334c02085df050e106c24a8305860a355a1fecbdf1b3a37441088928860b192432a830487af334c6ab815f17be034c6ee8b69039a04146f1430599a6057c01c8467188230fc18241839f7a4072070ccd302b604046f2840f1b322f7c1f38ddc801b00e4659800d04fa3742006ccd3020205d434181450a1e379c070818307fa379400683d71bbd00360ba807b00c2117400643fd8a9e10ac6ee8cd30202117c1fe8d990cd61bd42a68e750992377c22e8136881f334c0ba8fdd1bc6036c0e68ddd0856143c1d743fd82ea334c08083fd17be036c75d81cd0d0637740a2850f08550ff668e8cd302020f9c6ee8d990cd619cc6a083db1bbd0de68c08f63081d0dde03f8453083a393201fc03f23850d161f38bde832f106c219819708e90c166e584d51ba1050e0bc86730cfe1ce4770814304d63fa2143c5df01a61aca092c6f50ce60eec009812484af0ddc32542558ef617c2124c5ab0c9506168c0841d06e63984324410587de379207bd18b09e503ce23d854c81cf133405dcf810bbd025e2ec8e550c8102461ae8bdf01be2dac312805500723f4c2218d9d1d3e35a412b8dd1042245146e5408f809a00e472c404588460112028c42321ae3ff201cc0390122034407b81851b0a09540288ddd012e2f7c20486470c9a19fc348808f1aae04140c28d85011e355c0ad8cd2811f01446ee8091030a025c5ef84090c8e1bac04780391bc604340a98fab0609025e0c28d8501ce31ac05d80f2811f01446ee80911bc605640478096848b0f7c6ef4097812e355c0ac80511bba) (ReplayFast.packedGroup 6 0x124c41388551fc60c343178845065201c41c681e7107a0f2c42040e7862211b2070cdc704fd03561f68232809300ec024400581da0012069c5fb03b1016e1a6805a819b0fec09d8f290d8e3a6428a40c98c5a22a205dccf10c3a340205cc1c5051209e477b40b78c5e3b3a028c0d900a101260208049170102b605685090a0a424a05ac2d705aa072c15588a08163072c0168428815b18a4313850511f5029e7b3811d105d01860538883230a018444540a79112189c2d6888a812315940f6859d099a0bba030c07100c101ce8c2888b012201c62c1807110f222240538e530a1601ca053c367096a01ca03cc54506b22c62038c34d110601e40568039014e21ec2d58889110a15940388881071a15042a1888710fe21f42eb91ae815b01e444180ad10f6029e05385ab110902b603c8875107e220c1a785090b5621cc7298885061a356c39d86d3196d029e2b2904f0e76029c1a68874814f0d3c2b288730c260ac431e848d091e21f42a3887e80c7018c48740a58ae61652050c8cf229220ea04bc13b019900e6081803881270f3475184fb0e0d02463178876811f1a7c001408d8a0a1e4a042c1cb0662222c2da88a080ff115c03e405b86a2016a03dc71100d901e68c2888a80e718b444040718c5a2222030c47d10ed016e2b785c91e422f1c7028668809b00ac042801b010e07942e685c4808b443c600403f8b9a16fa01cc86b1106070442840158a6a04f2009cbb71a9608346a6401183163a52006c4910bb5000600083d100263794669801117be00ec000800d1bc212cc0c283d91bc5004e1ee800080230f84000c00107e62f7c669803b000200e40ac8015001a37846ef837500c200446c2807f16d602ec11d80b118d61bfc76181650ca2355c039874d0202037431b81151ba206ec7ea8d9d00a6024a000c039002236140ac801318d6378c000804501be00fa022c00d1bc200546ef823b0dfe194401c80111b0a05640098c6b0002334c3a6803f9d5e2f7a01cc0151bbe00446c2800d1bc2334c01c8de3007e39745ef803b01be011201fc0391bc600546ef800d1bc22dac2a7803f009a31ac06c841f1c9d01362ec809708822dda01fc0391bc600346f08ddf08b2016c5ef4039802236142ae80111b0a00e40ca40158022361401c8015032a00fc00a84c900022dac099819f0099016e0088d85001a3784669803b01be0de40378ddd0ca21c4c23a841b083e167c635404d9fa237940088d85001a334c01c8193026644f41a48ea50646355c294869f105a0eb409d88a4807f00540088d8500723ea200ac4c90022361400080150266156c0088d85007246ea00ac4c90002005400e812e802b13240008015069e04ca00ac4c9002a00fc0088d850072066a01fc159002236140008b6b0a6e1574099812f00260fdc0cf803118d60c6475a8fd508860ec200ac4c9002236147c480019bbe00446c280391a3a005400084cd1bca3ea40ac8ecd18d60fc40094001801a37846ef8d1d000208ec0068de106ea11645b586f70df61c0c73683ff0a3e16c46ab87df02920d0c04c40159a3a377c0068de119a62f7c01d801500b608ea00acbdf000234746ef84cd1bca334c01d800d1bc2377c1ba845907de378c06f806f0c8e194437a86eb0e26452c1ff801508ed00066698d1d001a37846ef8459083600046f1803f1bba1084635804d17be01c4266810480e3012409b805b8df61bfc7368651180a43a2026ccd301fe00346f084590022361402685d90af60fc40ac8d571bca05e42668d99024a19aa01fcd1d0002378c6ef803f18d60d140068de107c6039c6f2403f9a3a00046f1800d1bc2377c22c80111b0a334c5b5843b02ca355c0bc803f1ba20f9c5ef803b01ba01541f18de480ab133403781250c8d00fe21d805501263f52000c41b19a603fc0068de11bbe0dd403080111b0a01fc01c841f083a31ac6ee80550b3e3a7c2bd815902d2355c0bc803f01be03945ef8dd107d6094c12c8de51b9636742668001034218ea01fc1791bbe00346f0803f0cee11246f3827104ea37441298dca807f05e4669800d1bc2377c22c806100fe43a42668de507d62f7c01d806f0122050c3234011801a3784008845b1bcd00460388de5001a3784669803900f2118c6208dcb0022377402484b306e601ec5ef805b01b600fc32386491e2e1bac3778391084231ac0408de700fa1db40ba81770a1e355c0838d1c80f70fcc03c401180f20d1406d8cd3007600e403c84631882372c8e186490caa00446358161011a1354120832d1ba100463248ec30c8e3c7478b80db19a600ec02d803908c631046e5800d1bc202047fb843b090a2b4412081591bce1f7c1358dd121ce01f41138d75002205d47ef407980e237940068de119a600e46f1807901c615446358de700f62f7c01d83792386468c6ee86470ca2179402a8f1d0e2637440cb80a51c8204841208dcb1b3a0684873407b80f231ac0388de51bc6038c0068de119a601ec6ef83ed1bba1074070841d223101ee01c80811bce00346f08469019e310413e8dcb1ba2179406483d51bb901e66698161002501c61f483ef1bba00346f083dd1bbe0dd422c8de301c610741fa8bdf230219d432386510dd61c4c1ff827b002b175c6f3400d801a31ac0388d8519a605840508012801b005423380a11bc601c46c280791bba)) (q (ReplayFast.packedGroup 6 0x187416f832505723d1c2a18127065200241ec810702920b24071400983a2038c16f82b5064a0ca46d580e303a201f416f832505723d1c2a182b51f3a109415b81270c3a0ca42a78617058e005c00480250a6a140481180e908860d6c7f9826b02b2004a012c1d101c601f430e82df064a0ae47a38543024e0ca401283d302ad009607181d100fa187416f82b705720c942128f470a86005c0048081056a3e74093854f0c2e0b1c1fb864b00420f0c0128159031a09ac009c0fd1786028c00981450966046c27b87290ce1004e009806f00ba017c5fa820517b22f4c5d080e501b901765f38be517462f84072805d01bb05e41bb40138426083406e8013039a367a051c78d1eea084c1068cbe804b0744071807d0c3a0b7c15c82b51f3a049c19485410a9e185c16380a301a203a408380c9178605344148025014e04ec478862f1171029e64e8b8b041a327a012c02502b601be0098bbb040a2ee2012c74d0ed219340128727096613da004d13b00120fda00bc0e303a201f416f82b90a860ad47ce84250c3a150402480172276119c61a83f68093038c0e8807d0c3a0ca419285350a0205c40fb835a802f074403e80e305be0adc15a832505723d1c0038e891f3a049c30e854f0c2e01241e9806f0b62005a037c1d100fa038c16f82b5064a0ae47a38543000e18742d68f9d024e0ca4304835b0baa03047658e49014e03f2003c2b5056e09840038c168093038c0e882df064a0ae47a382b5056e049c30e8329058e3a2407e8bc302ba07ec67b8231073e03fc02486b500de05143248ec302310576430822f073e231c259814482af03f40a4c4bd0805005e00b80fd028704fc5e184bd08b20dd424e83ba814f029c5e1412783a2038c19281218b560a0a071c1d10f7201f60e881210c3a01f203fcdab06ae3a0203ec1d10b5607440ae815702420a0c0a487cd02660fa41fa807d073a049c0a180e31c2a01fc3e28b9e80ff01fc071c0e30416083c5d340e39746085c68d407f80fe34941078bb280ff038c0bd81d10fa2459c3e681651a3e2e8c10a8d0f230205843238f171a321bac03f85b3101e1184690416581c605ec107820704ee2eac5d68ba106e216640b091cd0a322e9437b8ae30e061fa42d98461175d050e093812102ae05740a481d100fa0e743e6813307ea0fa469681d1050600043e6813317521f446978143144905868778e088287037c22a81ed0ce9049e0e8815d0506049c000812102ae14241ce814302920744090850902ba0a0c093800102ae0e743e684e502ca0bac17681ed11fe2394246817302c223fa0b2c15d144a055a093c12102ae05740a481d10a1201f41ce84e5024e28940e887cd05d20b940b2816902ea11cc481816b121105d618a81d102e622f4464886b03de0c2414f80c911de1afc4194173836205ae24681d10aca4294395872f21de03243168fcd10de0c2414f88f11d2620e20b2c1d10f9a05940b4c62d11d1059624690cd02c3070c69581b0824f18b446d407d82420fd41f7815d0506055c03e839d022f045c105905e822f0a64000407d83a204840a483f507de0fa40ae87cd02661f44141815709ca045c0b2839d03a238541418161024e36940b4807d041e2ec460482e70b32226a03ed16717ce37b46f48d231b9e036c22e817700fa3c5c204416984a238241a682a0824f00040938bff1a62388c13b80db02ee0dc42cc85191441059609083f507de057414181570c5a215c6098df7041e38a20b0cd911796083c6c4411797ee376408b8e0c82bb3a6c0e8415783a23a6c0a4812103a241cc19481ef09a2142445488d311ea462444b88e10c260ac424682e11a5505262d681d0828b2fc46e982091b61002e005817302d60b7c2988d8c8287235c0f68892826f18bc447412591fe20cc5fc889882430744729832920f1047630185ad201a18041d885cb0b01045e10780fc81af1ad407280d71709045612e8c808223030c06384a6805700ac00d81dc821b3c4407e41058a6615e426340c98222041407e80c9021a16ac45640c9865222bc3dc80c8821b04344558061038a356c3a286d1061e0d3c446410d821a16b445841119162043631388ae820b228c31788ae82030f3c0c78ff702dd03f66d3810d00ca1394729830d0222041442880fd049a2124423810700c21594183873b0e861d1438e86d10be612bc82588411d4a0e2207ec857020a214408888470202369a032c8571b4e01940888847020a2144316884f01fa0406080810c81fb15044268107020a214442488210c8a42a429b8855035e00e2032cda7022204144288065049a212425d871b0e8204144288849108e0c1c086406580ca212c27c8f7080cb03f41868111020e018408a885906661834032861b0372406208ac0fd061a04444238107020a0e744278d090a0e2c3c426811522a600e467e83fb071a215207ec11701fa212a08bc4f9109e187c7bc40fd8222211c083810510a202b467980850b5603f208ac10700c20b5c792810510a2356c086411187123d4442c8111107a174c8118f70822304441a6884282233d4442c8f71020e0184156810510a207242a08543109a212c2498c21021b16ac429410790ae3db40838341108a0ca43dc4107852e216207ec0fd10a5041642b85ad0301040607e884b0c5a213c2998ea081fb3dc442b8541109a) (ReplayFast.packedGroup 6 0x1fc0ef80a31c6607fc755801f0916128481d808c80ff008c1a68ea51ca60ca42d6803306d6037c0a880d500fe0c3407181b91b8e029c072800301d2325c6018b9081d307b403082d70d9a1d046ad8a4f1ab6250c09d854714d503967528e5306d6038c301825f01d23922071c0a31c6607fc10080e11f6a007c6d040d59e8e04b406f407f9ca60dac19485ad1d4a01fc0ef808b8a8639747a68201014501fe04584e309423a94729817b065216b418680e31f0e01fc76683ed07e6035406e8cf7150628bc0b18ade80ff3a94729836b00fe0a0c051407f9d4a128c2d680f70ba60394074807e81ef46a41fb84630aba1222072ce5306d6174c0cc826481c7394c1b585ad0652180c74785cd0ab201fc2af8e5d0a7e03a41fb83a30b4209a2045c6031d4a394c19485ad06d60f841e983d9078a037c07181df01ca078c162805309ba06f43008fed0b7a022a072c6030825038e30180a3236607fa06fc02f1fae07fc05140dd80d625844b98945126e071462b82ab0d4e01bc10e8957050a174c0258c1c817f2e3462183b5062502c60ef809580721be2045c44719ee232a024cff908d500ee00181df007632fc37c83b68077244c4ee81ed18a500ce2d680231ca60ca41868ea5007631640f9903f0ffe01cc019403b8b5a008c7298329061a3a941c5803b03e640fc3ff80730aca161c39d86d3196e0d3404589308077394c75283d307ca0fb419480230b5a012430184ad09f2126475084e30c4610bc7fc9127007601840e290ce8077008c7298ea500762f0c5ed8d5306d616ec6c0403b8c06185c01d8bd517ae03dc11d403b807613cc393864d0e9a470c06880df1c9235fa024cfd7012a12640248c58812b0c340f9903f0ffe01cc030409181da40f421e900c811b08bc03080c9104634a4433407f8c063922037c1c5071e0b4c36686cf0e8212e2011c5ab004601bc48485431e0901c60c784b480df008c2d588e4804700cc2d68e5300463a94186806f10ba01cc435406f9ca60c34752806f00e2431403ec34d019101c607386cd0e823b6444c406f913e415436687411db2240a02fccdb0006335c1da8cd4804700cc729830d1d4a180c2d6805f1efe008c4818d3d113e071430982ab03da0bc47e691010da9008e729805f0b5a00cc186806f00e607b415586131ca60ca4186836706ca0bc436c874b216a24040d785cd1e1a04441a68c79012a404401185a080df073c752806e80bf16b447480331ca60c34752860300be01c403987bd05ed01ce0f682ab0c2615947f2873b0da60bc2038c6030f7a01ba02fcea500be073c037c62d112d017e2e6803300be073c17b405f8aca3f9439d8747216a239a02ececd1e3209a2025c269009e1682024c3d315b900ce729832900c100960f683110001005e7fd8025002e265a012cc471d51005e51686271ade3aa41de8017000e222200dc34f0c55005e0258617016204f40dc87f3055a0d5406440138026120400380170a0216bc3dc801b0322012200dc0130902150c2a280170a0216bc3dc85fd0a82001c620801b004a00cc22387bf06a2012617d832a8067004c2fe85350902150c2a285411882005c280801b004a048c2d787b905fa0ef41ca83a307a600cc2e9804920fe3b8a024c00703be17e42fe87c70a820b0462d8d8d065604041b480fd014612f479887ff112a45d403840338bf238fa012d13b07ee10c42e080be80373b341f680d51cb2395c77640178a1616ba009c5af077a14d424085430a82153c00386030f72142c25a9023080a400418685450ba607c400d8601204a03541fb837b074604740d980130716001c0ef8daf069a005a00dc0072046174c0ef86030a6a12042a1850b200207c43dc830d080a12d41de85410a9e17ec3e78f8721c603541fb838b08863e8c087817120c2004c00bc36901fa028c25e87810ffe229c03981030479004e06a85d30c2e44ac0ef80fd073e00e40a18db4800f18240e8807d0a82038c30e800705b210942d68013184e01d4800814703c2150c1df401383a2038c03e85ad084a03f4009800705b206e40938329064a0c342a0801b004a0e7c00b80330aca356c39d874700921e5444788b7116622e404681ed0c260cec45a859d071e42a42668d1e8093356c39d87470da60a4447487b311e2227c4668611011a236c04890a8806722f41488902804b10940e880e30b5a001c0dc8329002e00946ad8eda804b03f400381b903a2038c1948325061a1d14355821903da04dc44f401b8a8601f200bc1291211004e07181d100fa0c947c2400b8c5e245a003c00701c6074403e83290c3a1e64299800b1fe60f943dd400b83a201f4003854301c618742d583bd064a04c425681270a82153c30b80bd0182030c082813900663944077864b082203f4004cbc3027e12f427787230dea08ec3c4400783a201f407181270c3a0ca419282df05720ad42128f9d0b5a00241f98ecd07da01fc003800b017a03040778a3301fa0e7c09288291896314437c8c430526070c2598862801701f40048ecd05be0ad415c8f9d00160744071832916c601f2005c1d101c60c9403e82df05723d1c00483e1065201fc7668007073e24ec15a8e59006e008400d8f9d07e601241f6861d0a82002c2a2912d019e20a41358c4b062631445c682cd08aa07ec61984971a0d00260e880e300fa))) (q (q (ReplayFast.packedGroup 6 0x303c049802f0052188c0848cb90b56152c74b834d1912026469c40499a760e942d7800709f6010c02490ac809b00b42db404b8b9a078c0d687d28087010c30385c71a7612647338057000e078a021c04b0b8e010c2d7404b89f612647ca812b009a181c6c385a3181e34ec311804a8087010c1d2806680873a84033804d0086126430386230a7214ec3eb837b0b5616040de801f023d01be1678888809b013469d406789fa3162026c2bf057a0e9c026808100cd01361d382bd057e0134033c3970069013603382b3057a0e9c0264067857a0aec02185d10b263b52026cc0f0c46078c778404380860e9c69d404380860af415f85cd009a3bc40338034809b010c15e85fd000e181c026830b00cf0e5c69d404da326013202ec2cf00c1012e77883a70069010e3eb85710afe001c27d8c5913be13ec62c84990b9a181c7788043074e0b2a021c3e902560f4c3834019869e2b02002c5ab0b5a394c19480611d4a001407e804300320124033804b1d4a394c194800501fa010c00c8049219a0172033cea51ca60ca400280fd0086006402481b100bb018447b88f50097132481b87450da20c3c20540498092261c75281210b56394c1f6804b00923a9400284c90266010c07e8257097a011c1b58d0a8097012c0248591008d01661a68eac8097394c19481df009214ec3018f6921050126752804b02420122025c019009614b4729800509920b0c1b28e53008640f40dc8329061a0d3403080c9055a3c9c36386dd0672087c69f805e8093180c729804b0c46001426480190a5a0b0c724906d1d4a04cc07e832900920d343c5815518f201cc2338ecd00ba16ac2d681b700c200e406480590249012e7298365000a132400c84c1093641b4752804b1fce019a025c00509920064260849b1ca60ca48a7834d05863a9402180fd061a019c0dc903d0096131c057838b0b560d9c092808d00c1019e263800509923a9409980fd07da0f4c09084bc8097077c2c984c6803303f400284c91ca60ca41868ea50b5601bc31185370a6600640358ecd026601c42d683e100ce00e41b2804a80e30064729832900de188c03f805e803301bc02180050992394c1948071000a13247528e530b560ca4301809f0c960d3400c40718a66155c2d68273235209241fb406f9ca60ca40378561054e121c2d68071233a31e2038c09100e2027e00284c91d4a394c09985ab01fa027c1b284bc813f3a94141409180de075a038c06f07b21582037c3671ca5019e3fb903f03e61ffc0f68fda8087394c19480610c06010c29a8e551d4a394c00284c9008614d409980fd0652180c033806f00e216ac25a848103223f0c1de8039012244ec3258021072a32ea048c7f7207e1ffc8ba8f30811b08f4064407180e2010a045c221019101be6fd804280cf394c1948dfb03bd010e729832900ce010c02fc5ad03bd010e021804986ca394a021c5ad0b56019c02f80751d4a394c194800501fa00e4186806f008640fc02440438086412427386cd11aa218c82d88d680df03f472983291d4a01bc0e091b119d608141418cdc80df333c6dc91b1051a1e02033c5d3183a01bc03f830900ea00142648e530652180c2d685ab078e46747eb81e300ce014c04580f307ed022e1ec8d9680ff394c1948ecd1f1e16b4025406f8ba6394c0378ecd06ca09a2037c5d31de20c2403a80050992394c752860302660b0c037836500e703f400284bd08d231e2037c28b2211017e72983290a7a43247a7805f1aca0c2404f836b19b23f5c065405f9e9e394c8648b6f01fa0ca4186803901920ab402f886b0fe621b202fc0c900b22404228890280b30ab422685670fb501563018404809322641af889a808723dc47d80e710d100ee12f8fd480671d6c454400581fa16ac2d68e53000a0ca41868ea50047018444a88e500e6238a002c0330046001201bc061038a2322011c4990b5a394c1948ea518b20f4c1f68add06ca037a002c0330b5a008c72983291d4a180c03f80051ff200dc7668043228200ea021c03707c20fcc72983ed1d9a3a940028ff900fe0ca401180330b5a0c3402f403b807602c441a40379ca63a940028329006616b43019141006e077c1b280a2806f394c752800500660ca41a6878b0b5a00dc14e829b1a0900de06f8ebc800b01fc7528e53069a1e2c1948023006616b4186861706ba022c03080c91e520ab436687410d52001412080370006038402183d307b20f2402488ff113207b45c88cd51e7a336a024c003038a01246b5806f1ab6235a024c21d050a03ea021c0030092138c092848b0942010c5c88b7b076d010e1568d6b06fa01bc69488d0806f3a9401b804301c60a6c61b404384be024201bce53065216b4301803704e6014c7b4804307ee11041d840438c06394c19485ad00a6104c0f140379d4a038c14e825d201a1b6c1fb83c9191100160ef8039171e333c6568c9501b605dc0218005199a154427a8695030d00161ec8059000a332401b8ccb08b20152021ccad02ee036c6678d031f66010c37c8ccd07b20122045c07f1ca60ca401180330b5a0c347528ecd07da0fcc1f0804900be077c0588913198e33246668c9b04aa325202fc0030482038402f80bf01ba07b44978361128501fe729802300663a941b5807f1f22022a03fc02300660d347528e53065216b41b5830d0c06) (ReplayFast.packedGroup 6 0x455a019c01b1a7900b600d8f688057006c73340298b56004a011c01b0c49007e297805c8037180c00ac015003d00661868e5309ca019c0324015802a18aa00bc5ad000a18742d580050a060d3c141855b0a12001c00b80fd00c2102c0338025004623fc48388f711ae30944654017803216ac00b4019803600642d7401b869a001430180190b62001c1a782f905060d4470183670ab61a743e883f507d2006c2338e7301fa056403382110002077c120803b170600a408b826f041a2ff46008bfb008a0dd4382402997de0df463b401b800a0d3c70182f906a21a7400c83670a121f341f483f50fa2156c1418603000e033c3df854d0316006c07e8067042200045c181df048200a41068d6b18ed00a65cb804503e5006e28d8e8f03be08447b840198b5a005e00f8015869e0d3400d83a1002e00b400c80af1f4e00f400a401b805a3e9c00c834f069a15c46fd85d10c0a012400d87ef000e016200dc2f3225a00fa00cc02d0052006c2a180188037006c015848308f6247200dc02d005600a41a685430092006c7a780070c0a00d40268e8700ba0cdc00386170c5225bc5658033212d00d62a58029805a01240158f4f003600d418f802900ed00d600d802d00563d3c0e9834d005a1814024834f0b1e01d200dc01b069a00b403d802d006a06a47904035805600b48c98043006a14e41d58c2b00a631541f78072806b00b42b88605009201d4016802b1e9e001c021805b03fe06e40bf804902aa464c2a184a5006a014c0238617065e021400081411ee232141db40478c2e001c2728085008d010e01685710c0a001c3af8600805700b43028049000e0d341a7802b0b9215c42df833d225900ae0158543002e00b41a6834f00da00f60dc809d008500ae024802b069a00b40368ed1000e3c84041805d0b5200f4247862911a500ae1a6802d00da3b440038f2103721814041807f000e1d5401584e5002e12647338c8d0985020e00c802c80eb001c3aa8074807b01b40dc8617212e3d5c8c782f5007901d61e38075205100b61a7802d132d010e0038f6b0ee2189c3648042809b001c19e8418809301242a0834f0099010e021888880ef005c003809d1ed61dc44b787170c2e199c5658e63212d01263028077009216446fe40498a82020c00380890106185c0248077037215040038629212e234c12782d70bd6200a044c629212e401446940778c0a01dc0364083863e164c60d407f85ba011e00380471ed501f603380fc80eb3ac43aa84aa80e7173c87b40718a8a3102037c1130e6e0b52033c007066e0184033830d1ca60c440e5850b1f35019e18884d280c739e43e7823e80bb017447840478c521dc43648046805301ec014806d0ae63994222405d80ba189c00f405d8c5e22e4002850b0c5a23b202cc33d0821011e0308a4d00b9010e1c2806e807b18a41cc4029843601b2013c0070655007e849803d03a2011c01380290a82018c02188710142016434f825b011e030406180a901d6105400f8ce7199608e41218ce280b3311c0e8803d004e00a42a080430142018c467890f120a0c6c2b3807d2089010e87588c50f6e2afc2a088f3004e233c014883b007a243c87588c503a2018446e869f0086241404280cd0192019c36585ed06922282021c8dd0052074401388cf107600f4487806100e23802014c5410052244401388cf007a243c479804311ba01642d4890a80b3123c413404380520e9487588c5097e127c0c7853700b205b2014c03d121e241487588c5031e14dc01388cf064205b40448135008600a446e854111e6018c0394029a1d6231429b818f02da04d41908089004e00a403e88eb0a8200f448788cf11e6018c2498427100238f2039c38f19324232021d0eb118a14dc0c7816d026a0c84044803d121e24142b38027119e074403088710636026c064814f068e018c27290451b5e261c7d84027a1d6231401e890f03a20184021814b10e237ec48280270115010e29a804703a201840218dfb120a01d40398e5480eb00f44878dfb120a010c0e8806110e20c6c05a86cd0e820432039c07116bd010e0e880430d3d011e0dc81d100c2011c3a286d100e601d2023c047120a06e401e8ed7121d01f61c58b4880eb03240428f26808f011c302859103a218943de85330d3d011e0dc81d100c2011c36580b4808f011c033c6050ba214ac479872f007a37ec055806307722372023c04700e60322023c8710d7200f448789110372092c1468858807b41ec47e8067008e00f448285c90c0a07446fd862501421b0c299808e80cf011c41d8073019200f448285c90c0a07440308085071a14ac46e809711e5011e01e890512220c748c6403da1d6231403e8047114200f441d89110c5a23f42a0854311e61ab44754047a1d60d3c462403da1d623141a781d100c22444450806710e200f448580e710b100f6033887100e6032487588c5122207443db8577007a188c023833f18f1011e030818b01fa0214101403da1d623141a881d10f6e019c01e88cf0b060c6c039804722ee1a5c46e82371c0a14841c781b51f2e2d9a033c08321d623143db85cd00ce45ac23740678b9a22840e88067121501ce875834d118901c60e2885880cf018407e832f004a3b1c1b781fe809315042a380b2808702b403a4029808612643038d3b074a0e9c00380491d46)) (q (ReplayFast.packedGroup 6 0x3e00a83ef0009003600680098c5a0022006c00b1071002600a8003001620c400a800d00ce00d40018031069a22a415688d3000a139408986890d9e1c7425b848d001216ac007801311c9003e00a8003001216b458d400d802a000c018834d115200d400588d3000a139448d811300fa1d6c34486cf0e3a12dc246800f1381002e00a800b031e005c00d829f1e9e2dbc00688a911ea21a401a822111f1003600a800b002e2dbc7a7829f003618b401a80c9121a21bc11089028017002c006802702dd003600a807d0b5a16ac0088035006200741a7834d050603f406482ad00da003401188ff004a2262011c015006a00142728302801b00d400388cb119200dc780400b86da008c0758281002a008c061800900163eb40064023802a00141f485ab069e0db413e82831e1a2b4403e8011006a0a8c06784670066008c0b38b83119603f4012889080670db431181d4802300cc1b6827d00220a8a01ac00700c100c600a8509000900be2e98ef119123bba016c06710ad007e00f803a8057174c00f844a805306e4037402786da008c07581148043152402e401d8a62017200dc0032191004e0338f1a801f151c02e400d807a0172005c50b0009002628180048007142c02d800b07a6394c17f800b0a860c04004800500060fb415080fd097a1004007400b8a86002c0028e53000e0cac2d582fb00a9002e00980fd000600141508e53000e0cac005800907ee16ac243847f001a0d6423f84870fca12f420040138a8616ac00d8003000a394c003832b061a192c02685ad07020aec69380130072018448180c91f9a08f200dc0fd0006001472980070656002c00483f70b56121c23f800d001e0d643f2400f854212f4474400da1c607e43f1400b87c2394c002800b01de009c6f7838280170fcc28085610a6e14cc2a1800b0a8200c4896800d000630f47298005004e0d5428e8028801b000c003800d0b5a244a006c01d005e000c61e8e53000a01ac004830d000e153c2d685ab0542003c87181331cb2042c0218355018203442d88035001a36c46308cc71b3e36a40fa8326801b249400687c0801700140018d7b0a8615142b085330a6e140461e8e5300d60024186854100ba001c2a79067025e00840148597014a244c00585ab0036003c49283f900b21444154872f0d961cfc1678915126e3b6449a40298012000c00386f90b5a00e2010c0071ca615842998543000a04bc83385370006140461e806b00120c342a0854f225a16b404a800f8542244c005801b001a36dc6e1800f1a2d006e1508db11b7e344c007c4cd051d00364898925038e255448c8951017224ca005cdc118ce37146e4845500a10026001800700bd000e00480070a16394c0058003233a30b400280648017000c2ab80ae8007002400380030b5a09cc2a182488007142c00d83f70012015c2c980071ca609cc01081e30056122c0d381a903563f5c8ce8005061a09042a085ab00520ec402580450a66150c206802d0a8a30fc01f81530006002c0068bb11812302c5f38bc117ee133422c8beb02f2035c007400d8d6a01046378c7b041a0032020c0411ae2345467d4041801a01041068dcf1aba37b4691826d02f211642668662808333a468a8d66801b01740398856801700146088df51c3632446bb80bb098a340c65a815f0015000e28580070012394c00d83f70b26467402b81e3035606a41398029076214cc01680210a8a30fc0028541009601140d382410006003201fca3306ae320a006c54f007e340c01382e30eae0b6c7038e17001a37c201fcb871736011c60640298012164c01440038a16006c1fb800900ae164c00382730042078c0d381a9035606747eb919d0482150402e86170a9e0ec40258045095a14cc2a1840d005a15148b38c3f007e05640a984f70e4a1c9c785864d00061ad42274003800601045bf8b7916fa31a409d82228083057c02082db177d000e0018b8b17322e545c98b8901b205e409d84531d05011e02082da807f150400380090a16394c02585ab03c600ac245800500ba009c1ac81db008d008628085610a660ec200dc0090a1615040038f91009e0fcc2b085330a86014c2d681e28013142c004803f01d603e407a80f1053a02f413e8a330a0215846bd85430a66099c2d685ab2342006c32583f70f1e419c1cd80fc803714cc2a18e530a8200c40109067025e006a01fc00904fa142c00282a4801300fc1308071007e018c28583a9090e0022023c049106d00262858069018228cc01f800900c6150c13085ab1d8e16b402382a90872001c729830d000a018407e80a300da1e043179012809320d441c8827105500fe01f86230a6a14dc29982630bb201d42d580051d8e001c03080fd014602dc3c0401b800e0cac1aa82fb0036034c02440758aaa00fe285803e80e718bc4d289a9104e26aa036c8d51e36235a01fc03f00d201e402d403f80d200fa032c359065500fe2a28005007e03b40678e5306b2009a01fcb610ac100262a185ad0052150403191530b56001c1308ec707a60fb430b854f007e010c00480fc80c7188c1344009897a0024051882f0226018202dce53000a009a00dc01b00c5016600d83b280a7006c1e3404d80361012024c01b062d011e00d8406808b006c0f44043803607c201fc01b1d1d00f600d8dfc8077006c72a40358036) (ReplayFast.packedGroup 3 0x1800111f618c4002400380060052000c001194500164618001802a001430e8015001a0024018800b000e00142d58019069e16b41fa87810506215c0ef8b9700020824662400d802a0024006841b10ae019c0058007006200142d683e90f023f34676400d802a003c004800d00620d3401a800509ca00440408087018a031c3fc87f50fd600ac01782ad0051004600a8011003e005c1b680211911004600a8013001200d41a6834f070a004400284e50eca1c7c368802d05a1004e0088009001a00c41a68035152a2b5c00f88570276019c4034011801200c400580070f01))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28937 : (runProg 6 (evenMask 217) (s28937,get4 s28937 0) p28937).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1.H2 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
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
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  intro h12 h64 h74 h76 h79 h84 h94 h95 h100 h111 h116 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u31 := (R u95 Z1553 95)
  have u36 := (R u100 Z1818 100)
  have u47 := (R u111 Z2401 111)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u111 (R u95 Z3247 95) 111) 127)
  have u123 := (R u127 (R u111 (R u95 Z3256 95) 111) 127)
  have u119 := (R u127 (R u111 (R u95 Z3257 95) 111) 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s28937 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4631,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z968 u84 84),(R Z5265 u120 120),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1897,(R Z6847 u119 119),Z1897,Z1897⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),Z7661,(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4792 u12 12) u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u95 (R u71 Z1169 71) 95),Z5534,(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨(R u100 Z2067 100),Z6995,(R u100 Z2067 100),(R u100 Z2067 100)⟩,Z3443⟩,⟨⟨(R u1 Z392 1),(R (R Z4890 u12 12) u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u95 Z1373 95),(R Z5771 u120 120),(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨Z2274,(R Z7163 u74 74),Z2274,Z2274⟩,Z3661⟩,⟨⟨(R Z779 u12 12),(R Z5066 u84 84),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u65 Z1700 65),Z6723,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2556,Z7407,Z2556,Z2556⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R (R Z4733 u12 12) u76 76) u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1032,Z5313,Z1032,Z1032⟩,⟨Z1931,(R Z6890 u74 74),Z1931,Z1931⟩,⟨(R u126 Z3204 126),Z7748,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z294,(R (R Z4811 u12 12) u76 76),Z294,Z294⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5563 u120 120),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u121 Z2121 121),(R Z7058 u74 74),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3503⟩,⟨⟨Z512,(R Z4919 u84 84),Z512,Z512⟩,⟨Z1412,(R Z5804 u120 120),Z1412,Z1412⟩,⟨(R u111 Z2332 111),Z7221,(R u111 Z2332 111),(R u111 Z2332 111)⟩,Z3716⟩,⟨⟨(R u1 Z817 1),(R (R Z5112 u84 84) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1750 100),Z6750,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u116 Z2643 116),Z7494,(R u116 Z2643 116),(R u116 Z2643 116)⟩,(R (R Z4020 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4753 u12 12) u76 76) u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1076,(R Z5405 u120 120),Z1076,Z1076⟩,⟨Z1968,Z6922,Z1968,Z1968⟩,Z3328⟩,⟨⟨(R u71 Z321 71),(R (R Z4834 u12 12) u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1279 121),Z5617,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2185 u74 74),(R Z7083 u74 74),(R Z2185 u74 74),(R Z2185 u74 74)⟩,Z3546⟩,⟨⟨Z618,Z4959,Z618,Z618⟩,⟨(R u95 Z1485 95),(R Z5844 u120 120),(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨(R u127 (R u111 Z2430 111) 127),Z7299,(R u127 (R u111 Z2430 111) 127),(R u127 (R u111 Z2430 111) 127)⟩,Z3780⟩,⟨⟨Z875,(R Z5158 u84 84),Z875,Z875⟩,⟨Z1791,Z6774,Z1791,Z1791⟩,⟨(R (R Z2767 u119 119) u125 125),Z7542,(R (R Z2767 u119 119) u125 125),(R (R Z2767 u119 119) u125 125)⟩,(R Z4112 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4773 u12 12) u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1123 u94 94),Z5471,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2010 71),Z6951,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3384⟩,⟨⟨(R u7 Z342 7),(R (R Z4869 u12 12) u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1340 u74 74) u94 94),(R Z5729 u120 120),(R (R Z1340 u74 74) u94 94),(R (R Z1340 u74 74) u94 94)⟩,⟨(R u111 Z2233 111),(R Z7108 u74 74),(R u111 Z2233 111),(R u111 Z2233 111)⟩,Z3593⟩,⟨⟨Z663,Z5016,Z663,Z663⟩,⟨(R u64 Z1624 64),(R Z6146 u74 74),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R Z2506 u128 128),Z7333,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3833⟩,⟨⟨(R Z913 u84 84),(R Z5205 u120 120),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u116 (R u100 Z1854 100) 116),Z6810,(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R Z2851 u63 63),Z7591,(R Z2851 u63 63),(R Z2851 u63 63)⟩,Z4351⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4661 u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z973,Z5275,Z973,Z973⟩,⟨Z1902,Z6864,Z1902,Z1902⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7677 u119 119),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z247,(R (R (R Z4796 u12 12) u76 76) u120 120),Z247,Z247⟩,⟨Z1193,Z5540,Z1193,Z1193⟩,⟨(R Z2080 u120 120),Z7016,(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3454⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4895 u12 12) u76 76) u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u95 Z1384 95),(R Z5780 u120 120),(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨(R u100 Z2282 100),Z7182,(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3677⟩,⟨⟨(R Z784 u12 12),(R (R Z5085 u84 84) u120 120),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1706,(R Z6731 u74 74),Z1706,Z1706⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7418,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,(R (R Z3986 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4738 u12 12) u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1049,(R Z5337 u120 120),Z1049,Z1049⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z6895 u74 74),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u64 (R u62 Z3276 62) 64),(R Z7762 u119 119),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨Z298,(R (R Z4819 u12 12) u76 76),Z298,Z298⟩,⟨Z1235,Z5572,Z1235,Z1235⟩,⟨(R u121 Z2128 121),(R Z7063 u74 74),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3512⟩,⟨⟨(R Z518 u12 12),Z4931,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1433,(R Z5811 u120 120),Z1433,Z1433⟩,⟨(R Z2346 u125 125),Z7241,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3732⟩,⟨⟨(R u65 Z843 65),(R Z5122 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1754 100),Z6754,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u116 (R u100 Z2695 100) 116),Z7504,(R u116 (R u100 Z2695 100) 116),(R u116 (R u100 Z2695 100) 116)⟩,(R (R Z4028 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4758 u12 12) u76 76) u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1088,Z5421,Z1088,Z1088⟩,⟨Z1973,Z6927,Z1973,Z1973⟩,Z3352⟩,⟨⟨(R u71 Z328 71),(R (R Z4853 u12 12) u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1291,(R Z5635 u120 120),Z1291,Z1291⟩,⟨Z2189,(R Z7088 u74 74),Z2189,Z2189⟩,Z3564⟩,⟨⟨Z625,Z4964,Z625,Z625⟩,⟨(R u95 Z1580 95),(R Z5850 u120 120),(R u95 Z1580 95),(R u95 Z1580 95)⟩,⟨(R u127 (R u111 Z2441 111) 127),Z7303,(R u127 (R u111 Z2441 111) 127),(R u127 (R u111 Z2441 111) 127)⟩,Z3786⟩,⟨⟨Z882,(R Z5172 u84 84),Z882,Z882⟩,⟨(R u100 Z1796 100),Z6787,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u126 Z2803 126),Z7557,(R u126 Z2803 126),(R u126 Z2803 126)⟩,(R Z4148 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4777 u12 12) u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1128 u94 94),Z5479,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u111 (R u71 Z2021 71) 111),Z6959,(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,Z3390⟩,⟨⟨(R u71 Z362 71),(R (R (R Z4873 u12 12) u76 76) u120 120),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1351,Z5736,Z1351,Z1351⟩,⟨Z2245,(R Z7123 u74 74),Z2245,Z2245⟩,Z3613⟩,⟨⟨Z693,(R Z5026 u120 120),Z693,Z693⟩,⟨(R u95 Z1640 95),Z6378,(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨(R u57 Z2518 57),Z7356,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3840⟩,⟨⟨Z917,Z5215,Z917,Z917⟩,⟨(R u116 (R u100 Z1858 100) 116),Z6814,(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨(R u57 Z2939 57),Z7607,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4408⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4684 u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z981,Z5290,Z981,Z981⟩,⟨Z1919,Z6874,Z1919,Z1919⟩,⟨(R u57 Z3032 57),Z7706,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z270,(R (R Z4802 u12 12) u76 76),Z270,Z270⟩,⟨Z1200,Z5546,Z1200,Z1200⟩,⟨(R u57 Z2091 57),Z7027,(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3472⟩,⟨⟨(R Z436 u74 74),(R (R (R Z4901 u12 12) u76 76) u120 120),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1396,(R Z5786 u120 120),Z1396,Z1396⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),Z7204,(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,Z3694⟩,⟨⟨Z804,(R (R Z5099 u84 84) u120 120),Z804,Z804⟩,⟨(R Z1734 u36 36),(R Z6735 u74 74),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u116 Z2599 116),Z7448,(R u116 Z2599 116),(R u116 Z2599 116)⟩,(R (R Z3996 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4744 u12 12) u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1058,(R Z5370 u120 120),Z1058,Z1058⟩,⟨Z1956,Z6901,Z1956,Z1956⟩,(R u64 (R u62 Z3280 62) 64)⟩,⟨⟨(R u7 Z306 7),(R (R Z4824 u12 12) u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u57 Z1248 57),Z5577,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2145,(R Z7071 u74 74),Z2145,Z2145⟩,Z3521⟩,⟨⟨(R Z543 u76 76),Z4938,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5825 u120 120),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u126 Z2384 126),Z7252,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3738⟩,⟨⟨(R u65 Z851 65),(R (R Z5145 u84 84) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1763,Z6759,Z1763,Z1763⟩,⟨Z2719,Z7514,Z2719,Z2719⟩,(R (R (R Z4038 u12 12) u76 76) u120 120)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4762 u12 12) u76 76) u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1103,Z5426,Z1103,Z1103⟩,⟨Z1977,Z6935,Z1977,Z1977⟩,Z3359⟩,⟨⟨Z334,(R (R Z4860 u12 12) u76 76),Z334,Z334⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5647 u120 120),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R Z2210 u47 47),(R Z7096 u74 74),(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3570⟩,⟨⟨(R Z646 u79 79),Z4980,(R Z646 u79 79),(R Z646 u79 79)⟩,⟨(R u127 (R u95 Z1588 95) 127),(R Z5863 u120 120),(R u127 (R u95 Z1588 95) 127),(R u127 (R u95 Z1588 95) 127)⟩,⟨Z2472,Z7314,Z2472,Z2472⟩,Z3805⟩,⟨⟨Z895,(R (R Z5180 u84 84) u120 120),Z895,Z895⟩,⟨(R u100 Z1845 100),Z6796,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u126 Z2816 126),Z7578,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4172 u84 84)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z4782 u12 12) u76 76),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u7 Z1139 7),(R Z5491 u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2038,Z6967,Z2038,Z2038⟩,Z3420⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4880 u12 12) u76 76) u120 120),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1363 u31 31),(R Z5747 u120 120),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R (R Z2264 u12 12) u36 36),(R Z7132 u74 74),(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,Z3635⟩,⟨⟨(R (R Z703 u74 74) u94 94),Z5040,(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,⟨(R u1 Z1663 1),Z6510,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2538 121),Z7383,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3859⟩,⟨⟨Z938,Z5220,Z938,Z938⟩,⟨(R u100 Z1862 100),Z6831,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u57 Z2946 57),Z7619,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4704,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z992 u52 52),Z5296,(R Z992 u52 52),(R Z992 u52 52)⟩,⟨Z1923,(R Z6886 u74 74),Z1923,Z1923⟩,⟨(R u64 Z3090 64),(R Z7722 u119 119),(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨Z289,(R (R Z4807 u12 12) u76 76),Z289,Z289⟩,⟨Z1207,Z5551,Z1207,Z1207⟩,⟨(R u121 Z2112 121),(R Z7047 u74 74),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3491⟩,⟨⟨(R Z464 u12 12),(R Z4910 u84 84),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1403,Z5794,Z1403,Z1403⟩,⟨(R (R Z2321 u47 47) u61 61),Z7215,(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,Z3710⟩,⟨⟨(R Z808 u79 79),(R Z5106 u84 84),(R Z808 u79 79),(R Z808 u79 79)⟩,⟨(R u100 Z1741 100),(R Z6742 u74 74),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2632,(R Z7478 u119 119),Z2632,Z2632⟩,(R (R Z4010 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4748 u12 12) u76 76) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1072,Z5390,Z1072,Z1072⟩,⟨Z1962,Z6912,Z1962,Z1962⟩,Z3321⟩,⟨⟨(R u7 Z316 7),(R (R Z4830 u12 12) u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 Z1271 121),Z5606,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z7076 u74 74),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3530⟩,⟨⟨Z605,(R Z4949 u120 120),Z605,Z605⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),Z5833,(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨(R u126 Z2391 126),Z7293,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3763⟩,⟨⟨Z864,(R Z5153 u84 84),Z864,Z864⟩,⟨Z1782,Z6766,Z1782,Z1782⟩,⟨(R (R Z2744 u54 54) u61 61),Z7518,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z4052 u84 84)⟩⟩,⟨⟨⟨(R Z87 u74 74),(R (R (R Z4766 u12 12) u76 76) u84 84),(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1114,Z5441,Z1114,Z1114⟩,⟨(R u7 Z1990 7),Z6940,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3376⟩,⟨⟨(R u7 Z338 7),(R (R Z4864 u12 12) u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1316,Z5715,Z1316,Z1316⟩,⟨(R u111 Z2222 111),(R Z7101 u74 74),(R u111 Z2222 111),(R u111 Z2222 111)⟩,Z3577⟩,⟨⟨Z652,(R Z5009 u120 120),Z652,Z652⟩,⟨(R u127 (R u95 Z1597 95) 127),Z6006,(R u127 (R u95 Z1597 95) 127),(R u127 (R u95 Z1597 95) 127)⟩,⟨(R u111 Z2484 111),Z7324,(R u111 Z2484 111),(R u111 Z2484 111)⟩,Z3823⟩,⟨⟨Z908,(R Z5188 u84 84),Z908,Z908⟩,⟨(R u116 (R u100 Z1850 100) 116),Z6801,(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨Z2831,Z7583,Z2831,Z2831⟩,(R Z4244 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4788 u12 12) u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1158 71),Z5501,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2055 u36 36),Z6986,(R Z2055 u36 36),(R Z2055 u36 36)⟩,Z3427⟩,⟨⟨(R u71 Z370 71),(R (R Z4885 u12 12) u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1367 u31 31),Z5759,(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2269,(R Z7147 u74 74),Z2269,Z2269⟩,Z3645⟩,⟨⟨(R u7 Z716 7),Z5052,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1692 65),Z6715,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2547 121),Z7398,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3864⟩,⟨⟨Z954,Z5231,Z954,Z954⟩,⟨Z1871,Z6835,Z1871,Z1871⟩,⟨(R u121 Z2953 121),Z7633,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4580 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4640 u120 120),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z969,Z5266,Z969,Z969⟩,⟨Z1898,Z6857,Z1898,Z1898⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7667,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4793 u12 12) u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u95 (R u71 Z1172 71) 95),Z5537,(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨(R u100 Z2069 100),Z6996,(R u100 Z2069 100),(R u100 Z2069 100)⟩,Z3445⟩,⟨⟨(R u1 Z395 1),(R (R (R Z4891 u12 12) u76 76) u120 120),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u95 Z1378 95),Z5772,(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨(R u100 Z2276 100),Z7175,(R u100 Z2276 100),(R u100 Z2276 100)⟩,Z3663⟩,⟨⟨(R Z780 u12 12),(R (R Z5070 u84 84) u120 120),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u65 Z1701 65),Z6725,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2560,Z7412,Z2560,Z2560⟩,(R (R Z3976 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4734 u12 12) u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1044,Z5318,Z1044,Z1044⟩,⟨Z1937,(R Z6891 u74 74),Z1937,Z1937⟩,⟨(R u126 Z3207 126),Z7749,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z295,(R (R Z4813 u12 12) u76 76),Z295,Z295⟩,⟨(R (R Z1231 u84 84) u120 120),Z5564,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u121 Z2123 121),(R Z7060 u74 74),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3505⟩,⟨⟨(R Z514 u12 12),Z4921,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1421,Z5805,Z1421,Z1421⟩,⟨(R u111 Z2334 111),Z7222,(R u111 Z2334 111),(R u111 Z2334 111)⟩,Z3725⟩,⟨⟨(R u1 Z823 1),(R Z5113 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1751 100),Z6751,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u116 Z2649 116),Z7495,(R u116 Z2649 116),(R u116 Z2649 116)⟩,(R (R Z4022 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4754 u12 12) u76 76) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1077,Z5413,Z1077,Z1077⟩,⟨Z1969,Z6924,Z1969,Z1969⟩,Z3339⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4835 u12 12) u76 76) u120 120),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1280 121),(R Z5622 u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2186 u74 74),(R Z7084 u74 74),(R Z2186 u74 74),(R Z2186 u74 74)⟩,Z3547⟩,⟨⟨Z620,Z4960,Z620,Z620⟩,⟨(R u95 Z1487 95),Z5845,(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨(R u127 (R u111 Z2433 111) 127),Z7300,(R u127 (R u111 Z2433 111) 127),(R u127 (R u111 Z2433 111) 127)⟩,Z3782⟩,⟨⟨Z877,(R (R Z5162 u84 84) u120 120),Z877,Z877⟩,⟨(R u100 Z1792 100),Z6779,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R (R Z2769 u119 119) u125 125),Z7547,(R (R Z2769 u119 119) u125 125),(R (R Z2769 u119 119) u125 125)⟩,Z4116⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4774 u12 12) u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1124 u94 94),Z5473,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u111 (R u71 Z2012 71) 111),Z6953,(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,Z3385⟩,⟨⟨(R u7 Z343 7),(R (R Z4870 u12 12) u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1341,Z5730,Z1341,Z1341⟩,⟨(R Z2239 u123 123),(R Z7112 u74 74),(R Z2239 u123 123),(R Z2239 u123 123)⟩,Z3594⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5018 u120 120),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u64 Z1626 64),Z6210,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2507,Z7337,Z2507,Z2507⟩,Z3835⟩,⟨⟨(R Z914 u84 84),Z5212,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u100 Z1855 100),Z6811,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u64 Z2886 64),Z7592,(R u64 Z2886 64),(R u64 Z2886 64)⟩,(R Z4360 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4663 u120 120),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z975,(R Z5282 u120 120),Z975,Z975⟩,⟨Z1903,Z6869,Z1903,Z1903⟩,⟨(R u57 Z3020 57),Z7691,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z267,(R (R Z4797 u12 12) u76 76),Z267,Z267⟩,⟨Z1194,Z5542,Z1194,Z1194⟩,⟨Z2083,Z7018,Z2083,Z2083⟩,Z3469⟩,⟨⟨(R u65 Z428 65),(R (R Z4896 u12 12) u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1391 u123 123),Z5781,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R u100 Z2285 100),Z7189,(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3689⟩,⟨⟨Z798,(R Z5088 u84 84),Z798,Z798⟩,⟨Z1712,(R Z6732 u74 74),Z1712,Z1712⟩,⟨(R (R Z2585 u54 54) u58 58),Z7428,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,(R (R Z3988 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4740 u12 12) u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1051,Z5348,Z1051,Z1051⟩,⟨Z1951,(R Z6896 u74 74),Z1951,Z1951⟩,⟨(R u64 (R u62 Z3277 62) 64),(R Z7765 u119 119),(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4820 u12 12) u76 76),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u57 Z1239 57),Z5573,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2131,(R Z7064 u74 74),Z2131,Z2131⟩,Z3515⟩,⟨⟨Z535,(R Z4934 u120 120),Z535,Z535⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z5814 u120 120),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u126 Z2377 126),Z7242,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3733⟩,⟨⟨(R u65 Z845 65),(R Z5123 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1755,Z6756,Z1755,Z1755⟩,⟨(R u116 (R u100 Z2700 100) 116),Z7506,(R u116 (R u100 Z2700 100) 116),(R u116 (R u100 Z2700 100) 116)⟩,(R (R Z4030 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4759 u12 12) u76 76) u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5422,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1974,Z6928,Z1974,Z1974⟩,Z3353⟩,⟨⟨(R u71 Z329 71),(R (R Z4854 u12 12) u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1296,Z5636,Z1296,Z1296⟩,⟨Z2193,(R Z7089 u74 74),Z2193,Z2193⟩,Z3566⟩,⟨⟨Z631,Z4973,Z631,Z631⟩,⟨(R u95 Z1581 95),(R Z5857 u120 120),(R u95 Z1581 95),(R u95 Z1581 95)⟩,⟨(R u127 (R u111 Z2444 111) 127),Z7307,(R u127 (R u111 Z2444 111) 127),(R u127 (R u111 Z2444 111) 127)⟩,Z3789⟩,⟨⟨Z885,(R Z5174 u84 84),Z885,Z885⟩,⟨(R u100 Z1797 100),Z6788,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u126 Z2806 126),Z7568,(R u126 Z2806 126),(R u126 Z2806 126)⟩,(R Z4154 u84 84)⟩⟩,⟨⟨⟨Z141,(R (R Z4778 u12 12) u76 76),Z141,Z141⟩,⟨Z1129,Z5482,Z1129,Z1129⟩,⟨Z2030,Z6961,Z2030,Z2030⟩,Z3412⟩,⟨⟨(R u71 Z363 71),(R (R Z4874 u12 12) u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1355,(R Z5740 u120 120),Z1355,Z1355⟩,⟨Z2248,(R Z7124 u74 74),Z2248,Z2248⟩,Z3620⟩,⟨⟨(R (R Z699 u74 74) u94 94),Z5027,(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨Z1649,Z6410,Z1649,Z1649⟩,⟨(R u57 Z2521 57),Z7358,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3841⟩,⟨⟨Z919,Z5216,Z919,Z919⟩,⟨(R u100 Z1859 100),Z6818,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u57 Z2940 57),Z7612,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4412 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4688,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z982,Z5292,Z982,Z982⟩,⟨Z1920,(R Z6877 u119 119),Z1920,Z1920⟩,⟨(R u57 Z3033 57),Z7712,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z271,(R (R Z4803 u12 12) u76 76),Z271,Z271⟩,⟨Z1202,Z5547,Z1202,Z1202⟩,⟨(R u57 Z2095 57),(R Z7033 u119 119),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3473⟩,⟨⟨Z459,(R Z4904 u84 84),Z459,Z459⟩,⟨Z1398,Z5791,Z1398,Z1398⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),Z7207,(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,Z3696⟩,⟨⟨(R (R Z805 u76 76) u79 79),(R Z5100 u84 84),(R (R Z805 u76 76) u79 79),(R (R Z805 u76 76) u79 79)⟩,⟨(R Z1735 u36 36),(R Z6736 u74 74),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u116 Z2602 116),Z7462,(R u116 Z2602 116),(R u116 Z2602 116)⟩,(R (R Z3998 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4745 u12 12) u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1062,Z5371,Z1062,Z1062⟩,⟨Z1957,Z6906,Z1957,Z1957⟩,Z3317⟩,⟨⟨(R u7 Z308 7),(R (R Z4827 u12 12) u76 76),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u121 Z1265 121),(R Z5581 u120 120),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2151,(R Z7072 u74 74),Z2151,Z2151⟩,Z3522⟩,⟨⟨(R (R Z544 u76 76) u79 79),Z4941,(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨(R (R Z1446 u76 76) u84 84),Z5826,(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R u126 Z2386 126),Z7266,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3739⟩,⟨⟨(R u65 Z853 65),(R Z5146 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1765,(R Z6763 u119 119),Z1765,Z1765⟩,⟨Z2735,Z7515,Z2735,Z2735⟩,(R (R (R Z4040 u12 12) u76 76) u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4763 u12 12) u76 76) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1105,(R Z5428 u120 120),Z1105,Z1105⟩,⟨(R u7 Z1981 7),Z6936,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3372⟩,⟨⟨(R u7 Z335 7),(R (R Z4861 u12 12) u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1312 u58 58),Z5648,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R u111 Z2216 111),(R Z7097 u74 74),(R u111 Z2216 111),(R u111 Z2216 111)⟩,Z3572⟩,⟨⟨(R Z647 u79 79),Z4989,(R Z647 u79 79),(R Z647 u79 79)⟩,⟨(R u95 Z1590 95),Z5864,(R u95 Z1590 95),(R u95 Z1590 95)⟩,⟨(R u64 Z2474 64),Z7316,(R u64 Z2474 64),(R u64 Z2474 64)⟩,Z3806⟩,⟨⟨Z897,(R (R Z5184 u84 84) u120 120),Z897,Z897⟩,⟨(R u116 (R u100 Z1847 100) 116),Z6798,(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨(R u126 Z2818 126),Z7580,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4176 u84 84)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R (R Z4784 u12 12) u76 76),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨(R u7 Z1141 7),Z5492,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2044,Z6972,Z2044,Z2044⟩,Z3422⟩,⟨⟨(R u71 Z367 71),(R (R Z4881 u12 12) u76 76),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1364 u31 31),Z5748,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R (R Z2266 u12 12) u36 36),(R Z7133 u74 74),(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,Z3641⟩,⟨⟨(R (R Z704 u74 74) u94 94),Z5042,(R (R Z704 u74 74) u94 94),(R (R Z704 u74 74) u94 94)⟩,⟨(R u1 Z1666 1),Z6546,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2541 121),Z7384,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3860⟩,⟨⟨Z940,Z5225,Z940,Z940⟩,⟨(R u116 (R u100 Z1863 100) 116),Z6832,(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨(R u57 Z2947 57),(R Z7622 u119 119),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4712 u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z994 u52 52),(R Z5307 u120 120),(R Z994 u52 52),(R Z994 u52 52)⟩,⟨Z1924,(R Z6887 u74 74),Z1924,Z1924⟩,⟨(R (R Z3095 u52 52) u58 58),Z7723,(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨Z290,(R (R Z4808 u12 12) u76 76),Z290,Z290⟩,⟨Z1210,Z5553,Z1210,Z1210⟩,⟨(R u121 Z2115 121),(R Z7054 u74 74),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3498⟩,⟨⟨(R Z466 u12 12),(R Z4914 u84 84),(R Z466 u12 12),(R Z466 u12 12)⟩,⟨Z1405,Z5796,Z1405,Z1405⟩,⟨(R u111 Z2323 111),Z7216,(R u111 Z2323 111),(R u111 Z2323 111)⟩,Z3712⟩,⟨⟨(R (R Z809 u76 76) u79 79),(R Z5107 u84 84),(R (R Z809 u76 76) u79 79),(R (R Z809 u76 76) u79 79)⟩,⟨Z1743,(R Z6744 u74 74),Z1743,Z1743⟩,⟨(R Z2635 u52 52),Z7490,(R Z2635 u52 52),(R Z2635 u52 52)⟩,(R (R Z4012 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4749 u12 12) u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1073,(R Z5394 u120 120),Z1073,Z1073⟩,⟨Z1963,Z6918,Z1963,Z1963⟩,Z3323⟩,⟨⟨(R u7 Z317 7),(R (R Z4831 u12 12) u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1274 121),Z5608,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z7077 u74 74),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3531⟩,⟨⟨Z609,Z4952,Z609,Z609⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),(R Z5835 u120 120),(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨(R u126 Z2393 126),Z7294,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3775⟩,⟨⟨Z866,(R (R Z5154 u84 84) u120 120),Z866,Z866⟩,⟨(R Z1787 u36 36),Z6768,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2751,Z7525,Z2751,Z2751⟩,Z4080⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4768 u12 12) u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1115,(R Z5461 u120 120),Z1115,Z1115⟩,⟨(R u7 Z1993 7),Z6941,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3378⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4865 u12 12) u76 76) u120 120),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1336 u94 94),(R Z5722 u120 120),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2224,(R Z7102 u74 74),Z2224,Z2224⟩,Z3579⟩,⟨⟨Z653,Z5010,Z653,Z653⟩,⟨(R u95 (R Z1600 u79 79) 95),(R Z6030 u74 74),(R u95 (R Z1600 u79 79) 95),(R u95 (R Z1600 u79 79) 95)⟩,⟨(R u111 Z2487 111),Z7326,(R u111 Z2487 111),(R u111 Z2487 111)⟩,Z3824⟩,⟨⟨Z910,(R (R Z5190 u84 84) u120 120),Z910,Z910⟩,⟨(R u100 Z1851 100),Z6802,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2848,Z7584,Z2848,Z2848⟩,Z4248⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4789 u12 12) u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1161 71),Z5504,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u100 Z2057 100),Z6987,(R u100 Z2057 100),(R u100 Z2057 100)⟩,Z3428⟩,⟨⟨Z386,(R (R (R Z4886 u12 12) u76 76) u120 120),Z386,Z386⟩,⟨(R u95 Z1368 95),(R Z5765 u120 120),(R u95 Z1368 95),(R u95 Z1368 95)⟩,⟨(R u100 Z2270 100),(R Z7158 u74 74),(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3647⟩,⟨⟨Z758,(R Z5054 u120 120),Z758,Z758⟩,⟨(R u65 Z1694 65),Z6716,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2548 121),Z7400,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3866⟩,⟨⟨(R Z964 u84 84),(R Z5232 u120 120),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1879,Z6841,Z1879,Z1879⟩,⟨(R u121 Z2961 121),Z7637,(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4584⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4644,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z971,Z5270,Z971,Z971⟩,⟨Z1899,Z6858,Z1899,Z1899⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7673,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4794 u12 12) u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1182,Z5538,Z1182,Z1182⟩,⟨Z2071,Z6997,Z2071,Z2071⟩,Z3446⟩,⟨⟨(R u1 Z398 1),(R (R Z4892 u12 12) u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u95 Z1379 95),(R Z5776 u120 120),(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨(R u100 Z2279 100),Z7176,(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3668⟩,⟨⟨Z782,(R Z5071 u84 84),Z782,Z782⟩,⟨(R u65 Z1703 65),Z6726,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2570,Z7413,Z2570,Z2570⟩,(R (R (R Z3978 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4736 u12 12) u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1046,Z5321,Z1046,Z1046⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z6893 u74 74),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z7754,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨Z296,(R (R Z4816 u12 12) u76 76),Z296,Z296⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5569 u120 120),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u121 Z2125 121),(R Z7061 u74 74),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3506⟩,⟨⟨(R Z515 u12 12),Z4926,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1424,(R Z5808 u120 120),Z1424,Z1424⟩,⟨(R u111 Z2336 111),(R Z7226 u119 119),(R u111 Z2336 111),(R u111 Z2336 111)⟩,Z3726⟩,⟨⟨(R u1 Z830 1),(R Z5116 u84 84),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u100 Z1752 100),Z6752,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2655,Z7496,Z2655,Z2655⟩,(R (R Z4024 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4755 u12 12) u76 76) u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1079,(R Z5415 u120 120),Z1079,Z1079⟩,⟨Z1971,Z6925,Z1971,Z1971⟩,Z3341⟩,⟨⟨(R u71 Z325 71),(R (R Z4836 u12 12) u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1282,Z5623,Z1282,Z1282⟩,⟨(R Z2187 u74 74),(R Z7085 u74 74),(R Z2187 u74 74),(R Z2187 u74 74)⟩,Z3550⟩,⟨⟨Z621,Z4961,Z621,Z621⟩,⟨Z1490,(R Z5847 u120 120),Z1490,Z1490⟩,⟨(R u127 (R u111 Z2435 111) 127),Z7301,(R u127 (R u111 Z2435 111) 127),(R u127 (R u111 Z2435 111) 127)⟩,Z3783⟩,⟨⟨Z879,(R (R Z5169 u84 84) u120 120),Z879,Z879⟩,⟨(R u100 Z1793 100),Z6780,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R Z2770 u125 125),Z7548,(R Z2770 u125 125),(R Z2770 u125 125)⟩,(R Z4126 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4775 u12 12) u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1126 u94 94),Z5476,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2016 71),Z6954,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3386⟩,⟨⟨(R u7 Z344 7),(R (R Z4871 u12 12) u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1344,Z5734,Z1344,Z1344⟩,⟨Z2242,(R Z7118 u74 74),Z2242,Z2242⟩,Z3595⟩,⟨⟨Z680,Z5019,Z680,Z680⟩,⟨(R u95 Z1637 95),Z6362,(R u95 Z1637 95),(R u95 Z1637 95)⟩,⟨(R u57 Z2509 57),Z7347,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3837⟩,⟨⟨Z915,Z5213,Z915,Z915⟩,⟨(R u116 (R u100 Z1856 100) 116),Z6812,(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨Z2888,Z7593,Z2888,Z2888⟩,Z4364⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4664 u120 120),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z976,Z5285,Z976,Z976⟩,⟨Z1905,Z6870,Z1905,Z1905⟩,⟨(R u57 Z3021 57),Z7692,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z268,(R (R Z4799 u12 12) u76 76),Z268,Z268⟩,⟨Z1195,Z5543,Z1195,Z1195⟩,⟨(R u57 Z2086 57),Z7022,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3470⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4898 u12 12) u76 76) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1394,(R Z5783 u120 120),Z1394,Z1394⟩,⟨(R Z2291 u76 76),Z7196,(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3690⟩,⟨⟨Z799,(R Z5092 u84 84),Z799,Z799⟩,⟨Z1720,(R Z6733 u74 74),Z1720,Z1720⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7438,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,(R (R Z3990 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4741 u12 12) u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1053,Z5350,Z1053,Z1053⟩,⟨Z1954,(R Z6897 u74 74),Z1954,Z1954⟩,⟨(R u64 (R u62 Z3278 62) 64),Z7808,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4821 u12 12) u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u57 Z1242 57),(R Z5574 u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2136,(R Z7068 u74 74),Z2136,Z2136⟩,Z3517⟩,⟨⟨(R (R Z540 u76 76) u79 79),Z4935,(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨(R Z1443 u76 76),(R Z5820 u120 120),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u126 Z2380 126),Z7249,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3735⟩,⟨⟨(R u65 Z847 65),(R (R Z5124 u84 84) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1756,Z6757,Z1756,Z1756⟩,⟨(R u116 (R u100 Z2706 100) 116),Z7507,(R u116 (R u100 Z2706 100) 116),(R u116 (R u100 Z2706 100) 116)⟩,(R (R Z4032 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4760 u12 12) u76 76) u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5424,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1975,Z6932,Z1975,Z1975⟩,Z3355⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4856 u12 12) u76 76) u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1302,Z5641,Z1302,Z1302⟩,⟨Z2198,(R Z7090 u74 74),Z2198,Z2198⟩,Z3568⟩,⟨⟨Z632,(R Z4976 u120 120),Z632,Z632⟩,⟨(R u127 (R u95 Z1583 95) 127),Z5858,(R u127 (R u95 Z1583 95) 127),(R u127 (R u95 Z1583 95) 127)⟩,⟨(R u111 (R Z2449 u79 79) 111),Z7309,(R u111 (R Z2449 u79 79) 111),(R u111 (R Z2449 u79 79) 111)⟩,Z3801⟩,⟨⟨Z887,(R (R Z5175 u84 84) u120 120),Z887,Z887⟩,⟨(R u100 Z1799 100),Z6793,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u126 Z2807 126),Z7572,(R u126 Z2807 126),(R u126 Z2807 126)⟩,(R Z4160 u84 84)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4780 u12 12) u76 76),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u7 Z1132 7),(R Z5485 u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2032,Z6965,Z2032,Z2032⟩,Z3413⟩,⟨⟨(R u71 Z364 71),(R (R Z4876 u12 12) u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1361,Z5741,Z1361,Z1361⟩,⟨Z2254,(R Z7129 u74 74),Z2254,Z2254⟩,Z3632⟩,⟨⟨(R (R Z701 u74 74) u94 94),Z5037,(R (R Z701 u74 74) u94 94),(R (R Z701 u74 74) u94 94)⟩,⟨(R (R Z1658 u94 94) u128 128),Z6426,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u57 Z2522 57),Z7371,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3854⟩,⟨⟨Z926,Z5218,Z926,Z926⟩,⟨(R u116 (R u100 Z1860 100) 116),Z6823,(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R u57 Z2941 57),Z7613,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4416⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4699 u120 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z984,Z5294,Z984,Z984⟩,⟨Z1921,(R Z6884 u74 74),Z1921,Z1921⟩,⟨(R u57 Z3034 57),Z7718,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z287,(R (R Z4804 u12 12) u76 76),Z287,Z287⟩,⟨Z1203,(R Z5548 u120 120),Z1203,Z1203⟩,⟨(R u57 Z2100 57),(R Z7039 u74 74),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3475⟩,⟨⟨(R Z461 u12 12),(R Z4905 u84 84),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1399,Z5792,Z1399,Z1399⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),Z7209,(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,Z3707⟩,⟨⟨(R (R Z806 u76 76) u79 79),(R Z5104 u84 84),(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,⟨(R u100 Z1739 100),(R Z6737 u74 74),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2611,Z7468,Z2611,Z2611⟩,(R (R Z4000 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4746 u12 12) u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1064,(R Z5379 u120 120),Z1064,Z1064⟩,⟨Z1959,Z6909,Z1959,Z1959⟩,Z3318⟩,⟨⟨(R u7 Z314 7),(R (R Z4828 u12 12) u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u121 Z1268 121),Z5582,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z7074 u74 74),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3524⟩,⟨⟨Z599,Z4946,Z599,Z599⟩,⟨Z1447,(R Z5829 u120 120),Z1447,Z1447⟩,⟨(R u126 Z2388 126),Z7267,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3741⟩,⟨⟨(R u65 Z854 65),(R Z5148 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1776,Z6764,Z1776,Z1776⟩,⟨(R (R Z2740 u54 54) u61 61),Z7516,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R (R Z4042 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4764 u12 12) u76 76) u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1106,Z5429,Z1106,Z1106⟩,⟨(R u7 Z1984 7),Z6938,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3373⟩,⟨⟨(R u7 Z336 7),(R (R Z4862 u12 12) u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5650 u120 120),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2219,(R Z7099 u74 74),Z2219,Z2219⟩,Z3574⟩,⟨⟨(R Z649 u79 79),Z5006,(R Z649 u79 79),(R Z649 u79 79)⟩,⟨(R u127 (R u95 Z1592 95) 127),(R Z5866 u120 120),(R u127 (R u95 Z1592 95) 127),(R u127 (R u95 Z1592 95) 127)⟩,⟨(R u111 Z2481 111),Z7320,(R u111 Z2481 111),(R u111 Z2481 111)⟩,Z3818⟩,⟨⟨Z899,(R Z5185 u84 84),Z899,Z899⟩,⟨(R u100 Z1848 100),Z6799,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R Z2821 u120 120),Z7581,(R Z2821 u120 120),(R Z2821 u120 120)⟩,(R (R Z4180 u84 84) u120 120)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),(R (R Z4785 u12 12) u76 76),(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨(R u7 Z1145 7),Z5497,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2052 u36 36),Z6976,(R Z2052 u36 36),(R Z2052 u36 36)⟩,Z3424⟩,⟨⟨(R u71 Z368 71),(R (R Z4883 u12 12) u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1365,(R Z5750 u120 120),Z1365,Z1365⟩,⟨(R (R Z2267 u12 12) u36 36),(R (R Z7136 u74 74) u119 119),(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,Z3642⟩,⟨⟨(R u7 Z707 7),(R Z5044 u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1672 1),Z6554,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2542 121),(R Z7387 u119 119),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3861⟩,⟨⟨Z942,Z5227,Z942,Z942⟩,⟨(R u116 (R u100 Z1864 100) 116),Z6833,(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7623,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4544 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4716,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z996 u52 52),Z5308,(R Z996 u52 52),(R Z996 u52 52)⟩,⟨Z1925,(R Z6888 u74 74),Z1925,Z1925⟩,⟨(R u116 Z3117 116),Z7742,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z291,(R (R Z4809 u12 12) u76 76),Z291,Z291⟩,⟨Z1222,Z5555,Z1222,Z1222⟩,⟨(R u121 Z2117 121),(R Z7055 u74 74),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3500⟩,⟨⟨Z493,(R Z4915 u84 84),Z493,Z493⟩,⟨Z1407,(R Z5799 u120 120),Z1407,Z1407⟩,⟨(R u111 Z2325 111),Z7217,(R u111 Z2325 111),(R u111 Z2325 111)⟩,Z3713⟩,⟨⟨Z811,(R Z5109 u84 84),Z811,Z811⟩,⟨Z1746,Z6748,Z1746,Z1746⟩,⟨(R Z2637 u52 52),Z7491,(R Z2637 u52 52),(R Z2637 u52 52)⟩,(R (R Z4014 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4751 u12 12) u76 76) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1074,Z5397,Z1074,Z1074⟩,⟨Z1965,Z6919,Z1965,Z1965⟩,Z3325⟩,⟨⟨(R u71 Z318 71),(R (R Z4832 u12 12) u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1276 121),Z5609,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2173,(R Z7078 u74 74),Z2173,Z2173⟩,Z3534⟩,⟨⟨Z611,Z4956,Z611,Z611⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5840 u120 120),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u126 Z2394 126),Z7296,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3776⟩,⟨⟨Z868,(R Z5155 u84 84),Z868,Z868⟩,⟨(R Z1788 u36 36),Z6771,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2764,Z7527,Z2764,Z2764⟩,Z4092⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4769 u12 12) u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1118,Z5462,Z1118,Z1118⟩,⟨(R u7 Z1996 7),Z6942,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3380⟩,⟨⟨(R u7 Z340 7),(R (R Z4866 u12 12) u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1337 u74 74) u94 94),Z5723,(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨(R u111 Z2226 111),(R Z7103 u74 74),(R u111 Z2226 111),(R u111 Z2226 111)⟩,Z3589⟩,⟨⟨Z654,Z5012,Z654,Z654⟩,⟨Z1606,Z6078,Z1606,Z1606⟩,⟨(R u111 Z2489 111),Z7327,(R u111 Z2489 111),(R u111 Z2489 111)⟩,Z3825⟩,⟨⟨(R Z911 u84 84),Z5193,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u116 (R u100 Z1852 100) 116),Z6807,(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨(R Z2849 u63 63),Z7589,(R Z2849 u63 63),(R Z2849 u63 63)⟩,(R Z4304 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4790 u12 12) u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u95 (R u71 Z1163 71) 95),(R Z5506 u120 120),(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨Z2058,Z6988,Z2058,Z2058⟩,Z3430⟩,⟨⟨Z387,(R (R Z4887 u12 12) u76 76),Z387,Z387⟩,⟨Z1369,Z5766,Z1369,Z1369⟩,⟨Z2271,(R Z7159 u74 74),Z2271,Z2271⟩,Z3649⟩,⟨⟨Z761,(R Z5063 u84 84),Z761,Z761⟩,⟨(R u65 Z1695 65),Z6719,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2550 121),Z7405,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3868⟩,⟨⟨(R Z966 u84 84),Z5238,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1893,Z6842,Z1893,Z1893⟩,⟨(R u121 Z2962 121),Z7646,(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4603⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4655,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z972,(R Z5274 u120 120),Z972,Z972⟩,⟨Z1900,Z6863,Z1900,Z1900⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7674,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4795 u12 12) u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1191,(R Z5539 u120 120),Z1191,Z1191⟩,⟨(R u100 Z2074 100),Z7010,(R u100 Z2074 100),(R u100 Z2074 100)⟩,Z3449⟩,⟨⟨(R u65 Z424 65),(R (R Z4894 u12 12) u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1381,Z5777,Z1381,Z1381⟩,⟨Z2280,Z7177,Z2280,Z2280⟩,Z3675⟩,⟨⟨(R Z783 u12 12),(R Z5081 u84 84),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u65 Z1704 65),Z6727,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7417,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,(R (R (R Z3980 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4737 u12 12) u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1047,(R Z5324 u120 120),Z1047,Z1047⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6894 u74 74),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7759,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨Z297,(R (R Z4817 u12 12) u76 76),Z297,Z297⟩,⟨(R (R Z1234 u84 84) u120 120),Z5570,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u121 Z2126 121),(R Z7062 u74 74),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3509⟩,⟨⟨(R Z517 u12 12),Z4927,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1427,Z5809,Z1427,Z1427⟩,⟨Z2339,Z7232,Z2339,Z2339⟩,Z3729⟩,⟨⟨(R u65 Z840 65),(R Z5118 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1753 100),Z6753,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R (R Z2665 u119 119) u123 123),Z7497,(R (R Z2665 u119 119) u123 123),(R (R Z2665 u119 119) u123 123)⟩,(R (R Z4026 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4757 u12 12) u76 76) u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1082,Z5420,Z1082,Z1082⟩,⟨Z1972,Z6926,Z1972,Z1972⟩,Z3351⟩,⟨⟨(R u71 Z326 71),(R (R Z4849 u12 12) u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1288,Z5630,Z1288,Z1288⟩,⟨(R Z2188 u74 74),(R Z7087 u74 74),(R Z2188 u74 74),(R Z2188 u74 74)⟩,Z3563⟩,⟨⟨Z624,(R Z4963 u120 120),Z624,Z624⟩,⟨(R (R Z1498 u94 94) u125 125),Z5848,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u127 (R u111 Z2439 111) 127),Z7302,(R u127 (R u111 Z2439 111) 127),(R u127 (R u111 Z2439 111) 127)⟩,Z3784⟩,⟨⟨Z880,(R Z5170 u84 84),Z880,Z880⟩,⟨(R u100 Z1794 100),Z6782,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R (R Z2771 u119 119) u125 125),Z7552,(R (R Z2771 u119 119) u125 125),(R (R Z2771 u119 119) u125 125)⟩,(R Z4130 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4776 u12 12) u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1127 u94 94),(R Z5478 u120 120),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u111 (R u71 Z2018 71) 111),Z6955,(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,Z3388⟩,⟨⟨(R u71 Z361 71),(R (R Z4872 u12 12) u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1349,(R Z5735 u120 120),Z1349,Z1349⟩,⟨Z2243,(R Z7122 u74 74),Z2243,Z2243⟩,Z3596⟩,⟨⟨Z687,Z5021,Z687,Z687⟩,⟨(R u95 Z1638 95),Z6370,(R u95 Z1638 95),(R u95 Z1638 95)⟩,⟨(R u57 Z2512 57),Z7348,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3839⟩,⟨⟨(R Z916 u84 84),Z5214,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R u100 Z1857 100),Z6813,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u64 Z2898 64),(R Z7596 u119 119),(R u64 Z2898 64),(R u64 Z2898 64)⟩,Z4403⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4680,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z978,(R Z5289 u120 120),Z978,Z978⟩,⟨Z1909,(R Z6873 u119 119),Z1909,Z1909⟩,⟨(R u57 Z3022 57),Z7693,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z269,(R (R Z4800 u12 12) u76 76),Z269,Z269⟩,⟨Z1197,Z5545,Z1197,Z1197⟩,⟨(R u57 Z2089 57),(R Z7026 u119 119),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3471⟩,⟨⟨(R u65 Z431 65),(R (R Z4899 u12 12) u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1395,Z5784,Z1395,Z1395⟩,⟨Z2295,Z7202,Z2295,Z2295⟩,Z3691⟩,⟨⟨Z800,(R Z5094 u84 84),Z800,Z800⟩,⟨Z1729,(R Z6734 u74 74),Z1729,Z1729⟩,⟨(R u116 Z2590 116),Z7447,(R u116 Z2590 116),(R u116 Z2590 116)⟩,(R (R Z3992 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4742 u12 12) u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1056,Z5368,Z1056,Z1056⟩,⟨Z1955,(R (R Z6900 u74 74) u119 119),Z1955,Z1955⟩,(R u64 (R u62 Z3279 62) 64)⟩,⟨⟨(R u7 Z305 7),(R (R (R Z4823 u12 12) u76 76) u120 120),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u57 Z1244 57),Z5575,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2140,(R Z7069 u74 74),Z2140,Z2140⟩,Z3519⟩,⟨⟨(R (R Z541 u76 76) u79 79),Z4937,(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨(R (R Z1444 u76 76) u84 84),Z5821,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u126 Z2382 126),Z7250,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3737⟩,⟨⟨(R u65 Z849 65),(R Z5125 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1758,Z6758,Z1758,Z1758⟩,⟨(R (R u116 (R Z2714 u84 84) 116) u120 120),Z7512,(R (R u116 (R Z2714 u84 84) 116) u120 120),(R (R u116 (R Z2714 u84 84) 116) u120 120)⟩,(R (R Z4036 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4761 u12 12) u76 76) u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5425,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1976,Z6933,Z1976,Z1976⟩,Z3357⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R (R Z4857 u12 12) u76 76),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5645,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2204,(R Z7091 u74 74),Z2204,Z2204⟩,Z3569⟩,⟨⟨Z635,Z4977,Z635,Z635⟩,⟨(R u127 (R u95 Z1586 95) 127),(R Z5860 u120 120),(R u127 (R u95 Z1586 95) 127),(R u127 (R u95 Z1586 95) 127)⟩,⟨Z2454,Z7312,Z2454,Z2454⟩,Z3803⟩,⟨⟨Z888,(R Z5176 u84 84),Z888,Z888⟩,⟨Z1817,Z6795,Z1817,Z1817⟩,⟨(R u126 Z2815 126),Z7573,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4166 u84 84)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R (R (R Z4781 u12 12) u76 76) u120 120),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R u7 Z1135 7),Z5486,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2033,Z6966,Z2033,Z2033⟩,Z3415⟩,⟨⟨(R u71 Z365 71),(R (R Z4877 u12 12) u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1362 u31 31),(R Z5744 u120 120),(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨(R Z2263 u36 36),(R Z7131 u74 74),(R Z2263 u36 36),(R Z2263 u36 36)⟩,Z3633⟩,⟨⟨(R Z702 u94 94),(R Z5039 u120 120),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1659,Z6470,Z1659,Z1659⟩,⟨(R u121 Z2535 121),Z7377,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3858⟩,⟨⟨Z935,(R Z5219 u120 120),Z935,Z935⟩,⟨(R u116 (R u100 Z1861 100) 116),Z6829,(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,⟨(R u57 Z2945 57),Z7618,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4451⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4700 u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z987,(R Z5295 u120 120),Z987,Z987⟩,⟨Z1922,(R Z6885 u74 74),Z1922,Z1922⟩,⟨Z3071,Z7719,Z3071,Z3071⟩⟩,⟨⟨Z288,(R (R Z4806 u12 12) u76 76),Z288,Z288⟩,⟨Z1205,Z5549,Z1205,Z1205⟩,⟨(R u57 Z2102 57),(R Z7040 u74 74),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3489⟩,⟨⟨(R Z462 u12 12),(R Z4908 u84 84),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1401,(R Z5793 u120 120),Z1401,Z1401⟩,⟨(R (R Z2320 u46 46) u61 61),Z7210,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3708⟩,⟨⟨(R (R Z807 u76 76) u79 79),(R Z5105 u84 84),(R (R Z807 u76 76) u79 79),(R (R Z807 u76 76) u79 79)⟩,⟨(R u100 Z1740 100),(R Z6738 u74 74),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2613,Z7474,Z2613,Z2613⟩,(R (R Z4008 u12 12) u76 76)⟩⟩,⟨⟨⟨Z35,(R (R Z4747 u12 12) u76 76),Z35,Z35⟩,⟨Z1070,(R Z5387 u120 120),Z1070,Z1070⟩,⟨Z1960,Z6911,Z1960,Z1960⟩,Z3319⟩,⟨⟨(R u7 Z315 7),(R (R Z4829 u12 12) u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 Z1270 121),(R Z5584 u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z7075 u74 74),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3527⟩,⟨⟨Z602,Z4947,Z602,Z602⟩,⟨Z1464,(R Z5832 u120 120),Z1464,Z1464⟩,⟨(R u126 Z2390 126),Z7278,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3756⟩,⟨⟨(R u65 Z856 65),(R Z5149 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1777,Z6765,Z1777,Z1777⟩,⟨(R (R Z2741 u54 54) u61 61),Z7517,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R (R Z4044 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R (R Z4765 u12 12) u76 76) u84 84) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1112,(R Z5440 u120 120),Z1112,Z1112⟩,⟨(R u7 Z1987 7),Z6939,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3375⟩,⟨⟨(R u7 Z337 7),(R (R Z4863 u12 12) u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5714 u120 120),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u111 Z2220 111),(R Z7100 u74 74),(R u111 Z2220 111),(R u111 Z2220 111)⟩,Z3575⟩,⟨⟨(R Z651 u79 79),Z5007,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u127 (R u95 Z1594 95) 127),(R Z5869 u120 120),(R u127 (R u95 Z1594 95) 127),(R u127 (R u95 Z1594 95) 127)⟩,⟨(R u111 Z2482 111),Z7322,(R u111 Z2482 111),(R u111 Z2482 111)⟩,Z3821⟩,⟨⟨Z907,(R (R Z5187 u84 84) u120 120),Z907,Z907⟩,⟨(R u100 Z1849 100),Z6800,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2826,Z7582,Z2826,Z2826⟩,(R Z4184 u84 84)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4786 u12 12) u76 76),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1148 7),(R Z5500 u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2053 u36 36),Z6982,(R Z2053 u36 36),(R Z2053 u36 36)⟩,Z3425⟩,⟨⟨(R u71 Z369 71),(R (R Z4884 u12 12) u76 76),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1366 u31 31),(R Z5758 u120 120),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R (R Z2268 u12 12) u36 36),(R Z7146 u74 74),(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,Z3644⟩,⟨⟨(R u7 Z710 7),Z5045,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1689 65),(R Z6713 u74 74),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2544 121),Z7388,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3862⟩,⟨⟨Z943,Z5229,Z943,Z943⟩,⟨(R u100 Z1866 100),Z6834,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u121 Z2951 121),(R Z7626 u119 119),(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4548⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4724 u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1023,(R Z5310 u120 120),Z1023,Z1023⟩,⟨Z1928,(R Z6889 u74 74),Z1928,Z1928⟩,⟨(R (R Z3120 u123 123) u128 128),Z7743,(R (R Z3120 u123 123) u128 128),(R (R Z3120 u123 123) u128 128)⟩⟩,⟨⟨Z293,(R (R (R Z4810 u12 12) u76 76) u120 120),Z293,Z293⟩,⟨(R Z1229 u84 84),(R Z5556 u120 120),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u121 Z2119 121),(R Z7057 u74 74),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3501⟩,⟨⟨Z506,(R (R Z4918 u84 84) u120 120),Z506,Z506⟩,⟨Z1409,Z5800,Z1409,Z1409⟩,⟨Z2330,Z7219,Z2330,Z2330⟩,Z3715⟩,⟨⟨(R u1 Z814 1),(R Z5110 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1749 100),Z6749,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u116 Z2642 116),Z7493,(R u116 Z2642 116),(R u116 Z2642 116)⟩,(R (R Z4016 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4752 u12 12) u76 76) u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1075,(R Z5400 u120 120),Z1075,Z1075⟩,⟨Z1966,Z6920,Z1966,Z1966⟩,Z3326⟩,⟨⟨(R u71 Z319 71),(R (R Z4833 u12 12) u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1277 121),Z5615,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2183,(R Z7082 u74 74),Z2183,Z2183⟩,Z3545⟩,⟨⟨Z615,Z4957,Z615,Z615⟩,⟨(R (R Z1473 u31 31) u61 61),Z5841,(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨Z2396,Z7297,Z2396,Z2396⟩,Z3778⟩,⟨⟨Z873,(R Z5157 u84 84),Z873,Z873⟩,⟨(R Z1789 u36 36),Z6773,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R Z2766 u119 119) u125 125),Z7539,(R (R Z2766 u119 119) u125 125),(R (R Z2766 u119 119) u125 125)⟩,Z4108⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4771 u12 12) u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1121,(R Z5470 u120 120),Z1121,Z1121⟩,⟨(R u71 Z2007 71),Z6946,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3382⟩,⟨⟨(R u7 Z341 7),(R (R Z4868 u12 12) u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1339 u74 74) u94 94),Z5727,(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,⟨(R u111 Z2228 111),(R Z7107 u74 74),(R u111 Z2228 111),(R u111 Z2228 111)⟩,Z3591⟩,⟨⟨Z657,Z5013,Z657,Z657⟩,⟨Z1623,(R Z6114 u74 74),Z1623,Z1623⟩,⟨Z2495,Z7332,Z2495,Z2495⟩,Z3830⟩,⟨⟨(R Z912 u84 84),Z5201,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R u100 Z1853 100),Z6808,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R Z2850 u63 63),Z7590,(R Z2850 u63 63),(R Z2850 u63 63)⟩,Z4308⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4791 u12 12) u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1167 71),Z5519,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u100 Z2061 100),Z6993,(R u100 Z2061 100),(R u100 Z2061 100)⟩,Z3441⟩,⟨⟨(R u1 Z389 1),(R (R Z4889 u12 12) u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u95 Z1372 95),Z5770,(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨(R u100 Z2273 100),(R (R Z7162 u74 74) u119 119),(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3651⟩,⟨⟨Z774,(R Z5064 u84 84),Z774,Z774⟩,⟨(R u65 Z1698 65),Z6720,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2551 121),Z7406,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3875⟩,⟨⟨(R Z967 u84 84),Z5245,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1894,Z6843,Z1894,Z1894⟩,⟨(R u121 Z2963 121),Z7648,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4612 u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28937 ok28937)
