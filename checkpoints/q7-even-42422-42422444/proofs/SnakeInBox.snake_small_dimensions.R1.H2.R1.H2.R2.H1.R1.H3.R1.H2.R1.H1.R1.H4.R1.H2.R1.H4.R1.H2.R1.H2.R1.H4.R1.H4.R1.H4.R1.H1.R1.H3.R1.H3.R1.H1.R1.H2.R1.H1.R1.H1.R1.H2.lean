import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s21077 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 6863008549512073887796) (lf 57349) (lf 57349)) (node (lf 26941055082509) (lf 720657310145576980) (lf 26941055082509) (lf 26941055082509)) (lf 14295802005) (lf 3522845)) (node (node (lf 42334217805837) (lf 1008918473160097856) (lf 42334217805837) (lf 42334217805837)) (node (lf 105015642841239) (lf 7231952429390097743908) (lf 105015642841239) (lf 105015642841239)) (lf 53332690018385) (lf 3539285)) (node (node (lf 12282224791) (lf 9150548947436481200212) (lf 12282224791) (lf 12282224791)) (node (lf 42336097181763) (lf 1071964470836396100) (lf 42336097181763) (lf 42336097181763)) (lf 1117024664621449416) (lf 9329164352)) (node (node (lf 15100813471) (lf 909801896888844296) (lf 15100813471) (lf 15100813471)) (lf 8634004080183119200394) (lf 16577650871) (lf 126456051843126))) (node (node (node (lf 1204363) (lf 7822257256844736544822) (lf 1204363) (lf 1204363)) (node (lf 167133284139057) (lf 1044916484390387732) (lf 167133284139057) (lf 167133284139057)) (lf 66526426882121) (lf 3326247)) (node (node (lf 1302667) (lf 1080987063388209216) (lf 1302667) (lf 1302667)) (node (lf 12416639157) (lf 7231979452087373643814) (lf 12416639157) (lf 12416639157)) (lf 15772442819) (lf 3514795)) (node (node (lf 12416458889) (lf 8634103170363527299168) (lf 12416458889) (lf 12416458889)) (lf 125907571875973) (lf 1957999) (lf 819740902544556060)) (node (node (lf 15235113123) (lf 6789068428839538032652) (lf 15235113123) (lf 15235113123)) (lf 6376005711) (lf 991345) (lf 15435874368))) (node (node (node (lf 4630814725) (lf 918834387998048310) (lf 4630814725) (lf 4630814725)) (node (lf 12282388627) (lf 882787995705966614) (lf 12282388627) (lf 12282388627)) (lf 14698504347) (lf 3522869)) (node (node (lf 10403094675) (lf 8265096218100487585864) (lf 10403094675) (lf 10403094675)) (node (lf 855786745484361882) (lf 1071953475720118320) (lf 855786745484361882) (lf 855786745484361882)) (lf 13208400242012188368994) (lf 3285391)) (node (node (lf 8043618172539877081226) (lf 5903588682303826657288) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 117661570236610) (lf 62129856913489) (lf 9150593952646429409308)) (node (node (lf 1026919682161262724) (lf 693631314334793740) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 62128917192781) (lf 3211529) (lf 117661971955796))) (node (node (node (lf 1188989884648439812) (lf 1035930175722225722) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 101167217803412) (lf 1044919782925271066) (lf 101167217803412) (lf 101167217803412)) (lf 1826911) (lf 3490121)) (node (node (lf 12147990677) (lf 9150620998433449492552) (lf 12147990677) (lf 12147990677)) (node (lf 35738356162593) (lf 882809985938522174) (lf 35738356162593) (lf 35738356162593)) (lf 66528037642343) (lf 12080734260)) (node (node (lf 10805829787) (lf 7231889363602151653384) (lf 10805829787) (lf 10805829787)) (lf 12101532535098123517960) (lf 2023635) (lf 116560312827956)) (node (node (lf 58827831877675) (lf 855760900383555596) (lf 58827831877675) (lf 58827831877675)) (lf 14295916691) (lf 3178773) (lf 15301853284)))) (node (node (node (node (lf 548869) (lf 1053941275965259828) (lf 548869) (lf 548869)) (node (lf 95119232770189) (lf 792714903646765076) (lf 95119232770189) (lf 95119232770189)) (lf 12618104422856315822162) (lf 3277089)) (node (node (lf 95118293082253) (lf 1008922871206674496) (lf 95118293082253) (lf 95118293082253)) (node (lf 7010591510958326464662) (lf 7453367401470543560740) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 15101321377) (lf 3227993)) (node (node (lf 118209782145171) (lf 9150611997831264501844) (lf 118209782145171) (lf 118209782145171)) (node (lf 55531042054213) (lf 1044946171204403274) (lf 55531042054213) (lf 55531042054213)) (lf 1630363545429098538) (lf 1117004867103031372)) (node (node (lf 1335331) (lf 999873890375827464) (lf 1335331) (lf 1335331)) (lf 44535388921925) (lf 136905775456441) (lf 12214845494))) (node (node (node (lf 1597587) (lf 9150422830154240180278) (lf 1597587) (lf 1597587)) (node (lf 131953275011216) (lf 6789149499130388987926) (lf 131953275011216) (lf 131953275011216)) (lf 66526963769417) (lf 3309867)) (node (node (lf 9731940489) (lf 1117019159478976576) (lf 9731940489) (lf 9731940489)) (node (lf 136351858475188) (lf 882796792335859750) (lf 136351858475188) (lf 136351858475188)) (lf 1603338648727339044) (lf 3506533)) (node (node (lf 101165808402568) (lf 1080987064327864416) (lf 101165808402568) (lf 101165808402568)) (lf 8412634141899923931268) (lf 69826572574799) (lf 1008892084880932892)) (node (node (lf 55528894275589) (lf 666609716033650700) (lf 55528894275589) (lf 55528894275589)) (lf 7449862223) (lf 925761) (lf 1032256))) (node (node (node (lf 13221568645) (lf 9150593966940080570422) (lf 13221568645) (lf 13221568645)) (node (lf 1482805) (lf 1071939182068957206) (lf 1482805) (lf 1482805)) (lf 999919527894007962) (lf 3277113)) (node (node (lf 12013723795) (lf 8043744296414825070664) (lf 12013723795) (lf 12013723795)) (node (lf 69823350956087) (lf 8191210153817619808312) (lf 69823350956087) (lf 69823350956087)) (lf 135805726957799) (lf 3359091)) (node (node (lf 15944730714125) (lf 8559919828922833928200) (lf 15944730714125) (lf 15944730714125)) (lf 126458200178882) (lf 62129454063665) (lf 1116978477951549468)) (node (node (lf 56628540137507) (lf 720652912099065868) (lf 56628540137507) (lf 56628540137507)) (lf 12396716473473078771788) (lf 3326217) (lf 136353669906516))) (node (node (node (lf 13490004101) (lf 918836587021303866) (lf 13490004101) (lf 13490004101)) (node (lf 31339772698647) (lf 7010591498306157215776) (lf 31339772698647) (lf 31339772698647)) (lf 69825364451415) (lf 3342667)) (node (node (lf 14295670933) (lf 1080973870188331080) (lf 14295670933) (lf 14295670933)) (node (lf 5033730115) (lf 104459510874174) (lf 5033730115) (lf 5033730115)) (lf 132506789404901) (lf 16107044871)) (node (node (lf 10671579287) (lf 7231952413996934955016) (lf 10671579287) (lf 10671579287)) (lf 128106595131529) (lf 1728691) (lf 126455917625396)) (node (node (lf 102815948431523) (lf 8560199054298754662412) (lf 102815948431523) (lf 102815948431523)) (lf 14698569923) (lf 3162391) (lf 131957099724906)))) (node (node (node (node (lf 286731) (lf 8412616116499787612212) (lf 286731) (lf 286731)) (node (lf 96768634470540) (lf 855765298430066708) (lf 96768634470540) (lf 96768634470540)) (lf 14967038103) (lf 3195173)) (node (node (lf 7527046280383705464964) (lf 1008923970718318656) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 9076653869361651826838) (lf 7010591501604692099110) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 7181492323) (lf 3440987)) (node (node (lf 10134659209) (lf 1080980467258097748) (lf 10134659209) (lf 10134659209)) (lf 97926681115943860034904068) (lf 131407411962027) (lf 100066027552796)) (node (node (lf 11208532131) (lf 1071931485487562760) (lf 11208532131) (lf 11208532131)) (lf 1495239061920104516) (lf 16712007864) (lf 12483280954))) (node (node (node (lf 872488965) (lf 963870381587300406) (lf 872488965) (lf 872488965)) (node (lf 3959857203) (lf 7010591492808599076886) (lf 3959857203) (lf 3959857203)) (lf 12691900407449987481672) (lf 3244337)) (node (node (lf 11879456905) (lf 1117024657037197376) (lf 11879456905) (lf 11879456905)) (node (lf 105015911276715) (lf 7010591503803715354666) (lf 105015911276715) (lf 105015911276715)) (lf 128108474179749) (lf 3539303)) (node (node (lf 10404368996933625331722) (lf 9150666050922397696102) (lf 10404368996933625331722) (lf 10404368996933625331722)) (lf 15503794371) (lf 13503584177088541540430) (lf 8633977032190565351452)) (node (node (lf 125905692565667) (lf 8781316788803793485836) (lf 125905692565667) (lf 125905692565667)) (lf 1827023) (lf 3219847) (lf 125357748158536))) (node (node (node (lf 11074183301) (lf 8855491097756464660534) (lf 11074183301) (lf 11074183301)) (node (lf 1387139475112755220) (lf 720660608680460314) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 1794205) (lf 3350935)) (node (node (lf 7748434236364146507923) (lf 8265123239698251857992) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015911309471) (lf 882806687403638840) (lf 105015911309471) (lf 105015911309471)) (lf 16040911075) (lf 3506547)) (node (node (lf 88521223397525) (lf 666607517010395144) (lf 88521223397525) (lf 88521223397525)) (lf 44535120437257) (lf 16175186096) (lf 116559775957036)) (node (node (lf 10847144912192639614982) (lf 7010555458514021908492) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 5839167571) (lf 3260685) (lf 14362329174))) (node (node (node (lf 221195) (lf 1008908579568877626) (lf 221195) (lf 221195)) (node (lf 93696104703966975552176150) (lf 855771896036704288) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 122610245099679) (lf 3244369)) (node (node (lf 1252030384766599174) (lf 9150593979034708475980) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 14161584323) (lf 1071961172301512766) (lf 14161584323) (lf 14161584323)) (lf 132506789404873) (lf 918828891312324652)) (node (node (lf 14966579351) (lf 855758701897170952) (lf 14966579351) (lf 14966579351)) (lf 58829979623499) (lf 7986798679) (lf 102266795671606)) (node (node (lf 1053936882281627786) (lf 1044912086343942156) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 46734814781461) (lf 3293463) (lf 16644030584)))) (node (node (node (node (lf 1138821) (lf 1080962875072053300) (lf 1138821) (lf 1138821)) (node (lf 62126769446957) (lf 882786896731209748) (lf 62126769446957) (lf 62126769446957)) (lf 48934106603593) (lf 3211559)) (node (node (lf 148439304323078) (lf 119855223881792) (lf 148439304323078) (lf 148439304323078)) (node (lf 66524279136309) (lf 828753596807315494) (lf 66524279136309) (lf 66524279136309)) (lf 15369789603) (lf 3277151)) (node (node (lf 12416376969) (lf 9150593986731289870426) (lf 12416376969) (lf 12416376969)) (lf 125907840344261) (lf 130857656139946) (lf 10470015004)) (node (node (lf 11476983971) (lf 6051198665889813790732) (lf 11476983971) (lf 11476983971)) (lf 13758931085) (lf 1040505) (lf 14362001472))) (node (node (node (lf 1409392645) (lf 1053942375476887606) (lf 1409392645) (lf 1409392645)) (node (lf 12148170915) (lf 855766397941694486) (lf 12148170915) (lf 12148170915)) (lf 1558295504352788506) (lf 3375413)) (node (node (lf 1543675923) (lf 8265060189303468556360) (lf 1543675923) (lf 1543675923)) (node (lf 104466155454634) (lf 828759093828583472) (lf 104466155454634) (lf 104466155454634)) (lf 125909249589412) (lf 3359083)) (node (node (lf 120409073868947) (lf 1117021358905032810) (lf 120409073868947) (lf 120409073868947)) (lf 14430101699) (lf 131957436268750) (lf 8265096193911231774748)) (node (node (lf 125906229436549) (lf 8559964867118130970636) (lf 125906229436549) (lf 125906229436549)) (lf 53331750412361) (lf 3318163) (lf 123158993305676))) (node (node (node (lf 188423) (lf 954865381221597242) (lf 188423) (lf 188423)) (node (lf 101167217918116) (lf 8560117997202043240474) (lf 101167217918116) (lf 101167217918116)) (lf 1745101) (lf 3195205)) (node (node (lf 10182981046450943836164) (lf 9150593976835685220424) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12819284126) (lf 8560199078488010473528) (lf 12819284126) (lf 12819284126)) (lf 16577781927) (lf 3219847)) (node (node (lf 88521223348365) (lf 5903651732698609958920) (lf 88521223348365) (lf 88521223348365)) (lf 57730333810761) (lf 811059) (lf 11543756844)) (node (node (lf 126456052375714) (lf 828739302619283468) (lf 126456052375714) (lf 126456052375714)) (lf 6107619411) (lf 3244303) (lf 125359358771296))) (node (node (node (lf 1269899) (lf 963880277192015936) (lf 1269899) (lf 1269899)) (node (lf 101717107859607) (lf 1071944679627096096) (lf 101717107859607) (lf 101717107859607)) (lf 1008928926708908190) (lf 3391829)) (node (node (lf 10256777044238822162438) (lf 9150639015030982262860) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1859779) (lf 999906875724660804) (lf 1859779) (lf 1859779)) (lf 136904835899593) (lf 109955995140103)) (node (node (lf 53330676293661) (lf 882780299661443080) (lf 53330676293661) (lf 53330676293661)) (lf 99740291233317385788735498) (lf 16712130775) (lf 116560447045686)) (node (node (lf 1417261) (lf 693635712381304852) (lf 1417261) (lf 1417261)) (lf 1531270608053633044) (lf 3277083) (lf 9150539918246993887276))))) (node (node (node (node (node (lf 90117) (lf 819754096684089396) (lf 90117) (lf 90117)) (node (lf 1351104630041640972) (lf 738671708118220820) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 117112082825364) (lf 3178785)) (node (node (lf 9887652997285959254020) (lf 1053954470104891456) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 100617327796375) (lf 828752496758816804) (lf 100617327796375) (lf 100617327796375)) (lf 53332690018337) (lf 3408215)) (node (node (lf 14429708439) (lf 9150566961834990714964) (lf 14429708439) (lf 14429708439)) (node (lf 55530236715075) (lf 999910174259544138) (lf 55530236715075) (lf 55530236715075)) (lf 1925227) (lf 918844280247222279)) (node (node (lf 15100813469) (lf 909801897425715208) (lf 15100813469) (lf 15100813469)) (lf 8634058123378647646346) (lf 1117028512710705334) (lf 128655075131446))) (node (node (node (lf 1335435) (lf 7896044233139708969014) (lf 1335435) (lf 1335435)) (node (lf 132503030833297) (lf 1071938082557263892) (lf 132503030833297) (lf 132503030833297)) (lf 53332287332425) (lf 3162411)) (node (node (lf 1695883) (lf 1117015860944044096) (lf 1695883) (lf 1695883)) (node (lf 136901614297269) (lf 855775194571587622) (lf 136901614297269) (lf 136901614297269)) (lf 1876069) (lf 3375461)) (node (node (lf 87970997764232) (lf 1026943868799320160) (lf 87970997764232) (lf 87970997764232)) (lf 125907840311429) (lf 62129856929895) (lf 837755296893321244)) (node (node (lf 8338730055520019054755) (lf 7010429357724455305228) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 7449747535) (lf 991329) (lf 15704342592))) (node (node (node (lf 9463472261) (lf 9150539923744552026166) (lf 9463472261) (lf 9463472261)) (node (lf 12550824099) (lf 882787996242837526) (lf 12550824099) (lf 12550824099)) (lf 122610245066955) (lf 3359031)) (node (node (lf 12013707411) (lf 8412670170690432434248) (lf 12013707411) (lf 12013707411)) (node (lf 1564735) (lf 7453340390867895566392) (lf 1564735) (lf 1564735)) (lf 13208400238713586335782) (lf 3309935)) (node (node (lf 1286173) (lf 7231754255613330292744) (lf 1286173) (lf 1286173)) (lf 126457663258818) (lf 62129856913457) (lf 1008892086894460956)) (node (node (lf 8412526040113556504708) (lf 6789122472035066576908) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 62128917192777) (lf 3227913) (lf 123159530176596))) (node (node (node (lf 1188989884648439812) (lf 1080966172667019322) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1499191) (lf 999883785980543002) (lf 1499191) (lf 1499191)) (lf 53332690034775) (lf 3162443)) (node (node (lf 14295474325) (lf 1035937873914544200) (lf 14295474325) (lf 14295474325)) (node (lf 35737953509409) (lf 882809986475393086) (lf 35737953509409) (lf 35737953509409)) (lf 108807751488355205487820872) (lf 12214255627)) (node (node (lf 10805829783) (lf 765686709349597192) (lf 10805829783) (lf 10805829783)) (lf 15638012101) (lf 2023603) (lf 117659824472116)) (node (node (lf 10994520700901422022666) (lf 855760900920426508) (lf 10994520700901422022666) (lf 10994520700901422022666)) (lf 14698602707) (lf 3195157) (lf 128658296356966)))) (node (node (node (node (lf 155655) (lf 1080962874132135988) (lf 155655) (lf 155655)) (node (lf 97318390243469) (lf 7010591491709087449108) (lf 97318390243469) (lf 97318390243469)) (lf 14967038163) (lf 3293473)) (node (node (lf 112710479126669) (lf 1080980466318344256) (lf 112710479126669) (lf 112710479126669)) (node (lf 9076653869361651925158) (lf 6789167522324991524902) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 15101313184) (lf 3277145)) (node (node (lf 118209782210711) (lf 9150621005030519259220) (lf 118209782210711) (lf 118209782210711)) (node (lf 55531042086981) (lf 8560289160376162697290) (lf 55531042086981) (lf 55531042086981)) (lf 1630363545428901930) (lf 1008922871206674443)) (node (node (lf 2617548835) (lf 1044909887320621064) (lf 2617548835) (lf 2617548835)) (lf 44535388921869) (lf 16712122600) (lf 12482773050))) (node (node (node (lf 1597603) (lf 900819985864589366) (lf 1597603) (lf 1597603)) (node (lf 16107577488) (lf 747680007421476886) (lf 16107577488) (lf 16107577488)) (lf 12691792317210438565960) (lf 3457325)) (node (node (lf 10805715085) (lf 1080992560946430016) (lf 10805715085) (lf 10805715085)) (node (lf 1531963) (lf 91265371340838) (lf 1531963) (lf 1531963)) (lf 13134550210374361710628) (lf 3539301)) (node (node (lf 101165808386184) (lf 1117015861346893920) (lf 101165808386184) (lf 101165808386184)) (lf 8412670170696942895236) (lf 69826438324327) (lf 1116978477548437532)) (node (node (lf 10773132750418740527108) (lf 666609716570521612) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 1695947) (lf 794689) (lf 112163608428616))) (node (node (node (lf 10000375941) (lf 1008906380545622070) (lf 10000375941) (lf 10000375941)) (node (lf 1387139475112869924) (lf 6789122479731647971354) (lf 1387139475112869924) (lf 1387139475112869924)) (lf 1843419) (lf 3440955)) (node (node (lf 14161207443) (lf 8265105225299742343240) (lf 14161207443) (lf 14161207443)) (node (lf 69823216705591) (lf 8560145035292481929272) (lf 69823216705591) (lf 69823216705591)) (lf 16040927463) (lf 3391859)) (node (node (lf 18143888187405) (lf 5682263782215928414216) (lf 18143888187405) (lf 18143888187405)) (lf 1646665) (lf 132507192074417) (lf 11543248940)) (node (node (lf 1324087979878400006) (lf 7010501415318493364236) (lf 1324087979878400006) (lf 1324087979878400006)) (lf 12396716473473078771784) (lf 3178765) (lf 14228111444))) (node (node (node (lf 13490069641) (lf 954865384040333370) (lf 13490069641) (lf 13490069641)) (node (lf 34638307581975) (lf 828750298272432160) (lf 34638307581975) (lf 34638307581975)) (lf 12913153249393756520526) (lf 3457357)) (node (node (lf 99516339626117) (lf 1117002667207360584) (lf 99516339626117) (lf 99516339626117)) (node (lf 11880144581317376901187) (lf 999903577189777470) (lf 11880144581317376901187) (lf 11880144581317376901187)) (lf 136904835916005) (lf 16107044875)) (node (node (lf 12819095707) (lf 828737103596027912) (lf 12819095707) (lf 12819095707)) (lf 127556839309448) (lf 135255098540210) (lf 131953475846196)) (node (node (lf 129205167038635) (lf 76971720179724) (lf 129205167038635) (lf 129205167038635)) (lf 14698569875) (lf 3211543) (lf 136355146301546)))) (node (node (node (node (lf 286739) (lf 1008905281033994292) (lf 286739) (lf 286739)) (node (lf 95119165653132) (lf 855765298966937620) (lf 95119165653132) (lf 95119165653132)) (lf 16577650839) (lf 3260709)) (node (node (lf 7527046286980976582794) (lf 117656200593472) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 9076653868811560468630) (lf 7231952430489609371686) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15504023779) (lf 3473755)) (node (node (lf 12416376981) (lf 1117009264277127252) (lf 12416376981) (lf 12416376981)) (lf 125907571876035) (lf 131407411765419) (lf 10469507100)) (node (node (lf 11476967587) (lf 5534689831825006821388) (lf 11476967587) (lf 11476967587)) (lf 13758980293) (lf 8523735135) (lf 13422362688))) (node (node (node (lf 1409359877) (lf 1008906378532094006) (lf 1409359877) (lf 1409359877)) (node (lf 3959873587) (lf 828744800177422358) (lf 3959873587) (lf 3959873587)) (lf 1794139) (lf 3260721)) (node (node (lf 11879587985) (lf 131949851967552) (lf 11879587985) (lf 11879587985)) (node (lf 105015911276699) (lf 828755795830571050) (lf 105015911276699) (lf 105015911276699)) (lf 127558718603460) (lf 3228009)) (node (node (lf 10404369013426299748362) (lf 1117019159881777254) (lf 10404369013426299748362) (lf 10404369013426299748362)) (lf 14430101705) (lf 13503584176538450182222) (lf 9150485866255372320796)) (node (node (lf 125906229436579) (lf 7231799293808627335180) (lf 125906229436579) (lf 125906229436579)) (lf 1958095) (lf 3227907) (lf 131954818023496))) (node (node (node (lf 13221666949) (lf 1116992771602710582) (lf 13221666949) (lf 13221666949)) (node (lf 101716973740181) (lf 6789149501329412243482) (lf 101716973740181) (lf 101716973740181)) (lf 1843413) (lf 3547567)) (node (node (lf 1220629) (lf 9150566955237920948296) (lf 1220629) (lf 1220629)) (node (lf 105015844192414) (lf 882806687940509752) (lf 105015844192414) (lf 105015844192414)) (lf 15504007335) (lf 3252619)) (node (node (lf 88521223397517) (lf 8191020976244990836744) (lf 88521223397517) (lf 88521223397517)) (lf 57730333745221) (lf 132507124957360) (lf 123156845821996)) (node (node (lf 127005875298467) (lf 7010591487311040937996) (lf 127005875298467) (lf 127005875298467)) (lf 6107603027) (lf 3326221) (lf 128657491050586))) (node (node (node (lf 352267) (lf 9150611983537613340730) (lf 352267) (lf 352267)) (node (lf 101717107957927) (lf 8191210140623480274976) (lf 101717107957927) (lf 101717107957927)) (lf 1008928926708973774) (lf 3260753)) (node (node (lf 1252047976952643590) (lf 1008918475173527628) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 15235326147) (lf 909834882237677636) (lf 15235326147) (lf 15235326147)) (lf 136904835915977) (lf 1116987274916986924)) (node (node (lf 14966841503) (lf 8781505937789120135176) (lf 14966841503) (lf 14966841503)) (lf 99739700883462732043010058) (lf 7986798647) (lf 12214337590)) (node (node (lf 1053944578930204810) (lf 6789095454835348815892) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 48933972254741) (lf 3326231) (lf 918828887084367916)))) (node (node (node (node (lf 1204357) (lf 1116991672091082804) (lf 1204357) (lf 1204357)) (node (lf 167130062790700) (lf 909808493958610964) (lf 167130062790700) (lf 167130062790700)) (lf 66526426882133) (lf 3227943)) (node (node (lf 1187979) (lf 1026943867054456896) (lf 1187979) (lf 1187979)) (node (lf 66524816023607) (lf 8191183122324250886182) (lf 66524816023607) (lf 66524816023607)) (lf 15772475619) (lf 3293535)) (node (node (lf 10805747849) (lf 1008926171754922074) (lf 10805747849) (lf 10805747849)) (lf 112713432342661) (lf 130857655943338) (lf 6863008536317934354460)) (node (node (lf 12013854883) (lf 6124985642184786214924) (lf 12013854883) (lf 12013854883)) (lf 112713499443340) (lf 1040497) (lf 14630469696))) (node (node (node (lf 2483134469) (lf 1080963973643763766) (lf 2483134469) (lf 2483134469)) (node (lf 12148170899) (lf 855766398478565398) (lf 12148170899) (lf 12148170899)) (lf 14967070923) (lf 3391797)) (node (node (lf 1812111379) (lf 8412634141893413404744) (lf 1812111379) (lf 1812111379)) (node (lf 104466155454618) (lf 828759094365454384) (lf 104466155454618) (lf 104466155454618)) (lf 127558718357668) (lf 3457387)) (node (node (lf 6862900449933387776138) (lf 1117024657439916144) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 15503843523) (lf 131957436235982) (lf 9150539909450900865052)) (node (node (lf 810742502000967812) (lf 6789095450437302304780) (lf 810742502000967812) (lf 810742502000967812)) (lf 62128917192783) (lf 3350935) (lf 125358016593996))) (node (node (node (lf 319495) (lf 963872580610555962) (lf 319495) (lf 319495)) (node (lf 101167217918100) (lf 855768597501820954) (lf 101167217918100) (lf 101167217918100)) (lf 1745053) (lf 3227973)) (node (node (lf 12147925139) (lf 1008916276150272072) (lf 12147925139) (lf 12147925139)) (node (lf 105015844192414) (lf 101160975990840) (lf 105015844192414) (lf 105015844192414)) (lf 9076870068535266394278) (lf 3416479)) (node (node (lf 10805813389) (lf 7231817306008113594376) (lf 10805813389) (lf 10805813389)) (lf 48933703852041) (lf 679987) (lf 100067638165556)) (node (node (lf 15436529831) (lf 828739303156154380) (lf 15436529831) (lf 15436529831)) (lf 14430150867) (lf 3260687) (lf 126458870415456))) (node (node (node (lf 1400971) (lf 1080973869248479296) (lf 1400971) (lf 1400971)) (node (lf 135802102669479) (lf 6789149506826970382372) (lf 135802102669479) (lf 135802102669479)) (lf 1008928926440472734) (lf 3424597)) (node (node (lf 10671546515) (lf 9150666036628746534988) (lf 10671546515) (lf 10671546515)) (node (lf 14161633475) (lf 1044942872669454404) (lf 14161633475) (lf 14161633475)) (lf 136905372803273) (lf 123151745286151)) (node (node (lf 158333969637404) (lf 8191237149027105013768) (lf 158333969637404) (lf 158333969637404)) (lf 129206375243971) (lf 16712130743) (lf 117659958689846)) (node (node (lf 26941055131685) (lf 6789122476433113088020) (lf 26941055131685) (lf 26941055131685)) (lf 1531272257522401300) (lf 3326235) (lf 1008900882987483180))))) (node (node (node (node (node (lf 155653) (lf 837768495193604148) (lf 155653) (lf 155653)) (node (lf 97318390292645) (lf 6789149498030877360148) (lf 97318390292645) (lf 97318390292645)) (lf 1761367) (lf 3211553)) (node (node (lf 9887797112474035109892) (lf 1117004865827602496) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 105015642742935) (lf 828752497295687716) (lf 105015642742935) (lf 105015642742935)) (lf 53332689952801) (lf 3178841)) (node (node (lf 14429905047) (lf 9150593983432754987092) (lf 14429905047) (lf 14429905047)) (node (lf 46734412161093) (lf 1044946171204337738) (lf 46734412161093) (lf 46734412161093)) (lf 61030076604459) (lf 1008916274136809479)) (node (node (lf 15100813457) (lf 8560199052099731406856) (lf 15100813457) (lf 15100813457)) (lf 8634058124478159274122) (lf 2039929) (lf 131953610063926))) (node (node (node (lf 1597579) (lf 8264979114614571089974) (lf 1597579) (lf 1597579)) (node (lf 11879678096) (lf 8559982887014198624278) (lf 11879678096) (lf 11879678096)) (lf 66526963769429) (lf 3195179)) (node (node (lf 1695903) (lf 123153758814272) (lf 1695903) (lf 1695903)) (node (lf 16711622839) (lf 8560145025396877279270) (lf 16711622839) (lf 16711622839)) (lf 57731139018789) (lf 3391845)) (node (node (lf 101165808402580) (lf 9150639026026098540640) (lf 101165808402580) (lf 101165808402580)) (lf 8412670172896167502018) (lf 69826572574827) (lf 837755301054070812)) (node (node (lf 1351717) (lf 7231790286609372577804) (lf 1351717) (lf 1351717)) (lf 6375989323) (lf 991297) (lf 16107044928))) (node (node (node (lf 10000343173) (lf 954863185017077814) (lf 10000343173) (lf 10000343173)) (node (lf 12550824083) (lf 909809593470238742) (lf 12550824083) (lf 12550824083)) (lf 122610245066907) (lf 3408183)) (node (node (lf 14161191059) (lf 8634031099575349706824) (lf 14161191059) (lf 14161191059)) (node (lf 35738356244535) (lf 855785089639366712) (lf 35738356244535) (lf 35738356244535)) (lf 131407277777123) (lf 3342703)) (node (node (lf 18143888236565) (lf 7453115184498247565320) (lf 18143888236565) (lf 18143888236565)) (lf 126458200129730) (lf 62129856716849) (lf 9150611967044938924060)) (node (node (lf 1026919682631049348) (lf 7231844329804901122060) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 12396644407632502292552) (lf 3260681) (lf 125358553464916))) (node (node (node (lf 145140366778374) (lf 1116994970222854202) (lf 145140366778374) (lf 145140366778374)) (node (lf 34638441930791) (lf 6789149504627947126816) (lf 34638441930791) (lf 34638441930791)) (lf 69825498701915) (lf 3195211)) (node (node (lf 12147925125) (lf 9150639012831959007304) (lf 12147925125) (lf 12147925125)) (node (lf 4362543153) (lf 8781532989073698357310) (lf 4362543153) (lf 4362543153)) (lf 13282196226605860044872) (lf 524299)) (node (node (lf 12819112095) (lf 792708307113869320) (lf 12819112095) (lf 12819112095)) (lf 13490495625) (lf 1859795) (lf 123157382692916)) (node (node (lf 10994736873683535806474) (lf 882782498147827724) (lf 10994736873683535806474) (lf 10994736873683535806474)) (lf 14430134467) (lf 3227925) (lf 131956831289446)))) (node (node (node (node (lf 548871) (lf 1116991671687970868) (lf 548871) (lf 548871)) (node (lf 96768634470564) (lf 8560117993903508357140) (lf 96768634470564) (lf 96768634470564)) (lf 14430134423) (lf 3326241)) (node (node (lf 6346382602072256233604) (lf 1117009263874179136) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 9076653869361651925142) (lf 6789194543922755797030) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 6913040483) (lf 3342681)) (node (node (lf 963870386419851410) (lf 9150639019429028773972) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 97926090784102505085681668) (lf 127550328864848) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 1630361895557480490) (lf 1117021359777448042)) (node (node (lf 2885984291) (lf 999873890375893000) (lf 2885984291) (lf 2885984291)) (lf 42336231399437) (lf 16712122552) (lf 123157785346106))) (node (node (node (lf 873787397950750852) (lf 918834384642506806) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 1466419) (lf 8560036930209727168534) (lf 1466419) (lf 1466419)) (lf 12691900403601495457864) (lf 3178801)) (node (node (lf 11879456909) (lf 1117021358502264896) (lf 11879456909) (lf 11879456909)) (node (lf 34638576050203) (lf 1071947978161979430) (lf 34638576050203) (lf 34638576050203)) (lf 1603336999258325028) (lf 3359079)) (node (node (lf 1269787) (lf 9150639028225121796196) (lf 1269787) (lf 1269787)) (lf 8412670172895966150788) (lf 13503521126143666995278) (lf 85770363207708)) (node (node (lf 10773348923200854310916) (lf 8191020978444014092300) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 14966972619) (lf 3162371) (lf 116561655005256))) (node (node (node (lf 11074117765) (lf 9150611981338590085174) (lf 11074117765) (lf 11074117765)) (node (lf 1387139475112869908) (lf 7231844337501482516506) (lf 1387139475112869908) (lf 1387139475112869908)) (lf 1794261) (lf 3244351)) (node (node (lf 12013756563) (lf 9150548940839411433544) (lf 12013756563) (lf 12013756563)) (node (lf 1432179870104240182) (lf 8781505964177399201848) (lf 1432179870104240182) (lf 1432179870104240182)) (lf 16577798375) (lf 3424627)) (node (node (lf 1279039888305635348) (lf 5903624711100845686792) (lf 1279039888305635348) (lf 1279039888305635348)) (lf 48933703852101) (lf 16175186152) (lf 109962706092076)) (node (node (lf 1324114368157466630) (lf 6789149493632830849036) (lf 1324114368157466630) (lf 1324114368157466630)) (lf 12396716473473078755400) (lf 3195149) (lf 123159664394326))) (node (node (node (lf 109960827576452) (lf 963872583295090746) (lf 109960827576452) (lf 109960827576452)) (node (lf 93696104730989123407855654) (lf 7231979448788838760480) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 12913288357932668993614) (lf 3178833)) (node (node (lf 7822230220957683957892) (lf 9150539935839179931724) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1614019) (lf 999903577189843006) (lf 1614019) (lf 1614019)) (lf 128108608659657) (lf 16644137080)) (node (node (lf 14966579355) (lf 828737104132898824) (lf 14966579355) (lf 14966579355)) (lf 1663051) (lf 8523800679) (lf 136351522422836)) (node (node (lf 129205167022243) (lf 1044912086343876620) (lf 129205167022243) (lf 129205167022243)) (lf 1744981) (lf 3227927) (lf 15704506474)))) (node (node (node (node (lf 548883) (lf 9150611980239078457396) (lf 548883) (lf 548883)) (node (lf 96768634421388) (lf 7453367392674450538516) (lf 96768634421388) (lf 96768634421388)) (lf 1108007568553951382) (lf 3309861)) (node (node (lf 7527046286980775231620) (lf 1008926169741606976) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1515577) (lf 7453313359374526644262) (lf 1515577) (lf 1515577)) (lf 15772459235) (lf 3162463)) (node (node (lf 10805764233) (lf 9150593984532266614870) (lf 10805764233) (lf 10805764233)) (lf 125907840311491) (lf 129207851638955) (lf 116558702215196)) (node (node (lf 12013838499) (lf 5682263784414951669772) (lf 12013838499) (lf 12013838499)) (lf 112713566560397) (lf 8523735103) (lf 13690830912))) (node (node (node (lf 2483101701) (lf 1026920777310011446) (lf 2483101701) (lf 2483101701)) (node (lf 12282405043) (lf 828744800714293270) (lf 12282405043) (lf 12282405043)) (lf 52232909840411) (lf 3309873)) (node (node (lf 792721505079361672) (lf 136347898544192) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 105015911211163) (lf 855777393594843178) (lf 105015911211163) (lf 105015911211163)) (lf 127558718603428) (lf 3309929)) (node (node (lf 102814874558611) (lf 9150666053121420951658) (lf 102814874558611) (lf 102814874558611)) (lf 15503843529) (lf 132507192090855) (lf 9150503880653881835548)) (node (node (lf 125906229502117) (lf 7453160222693544607756) (lf 125906229502117) (lf 125906229502117)) (lf 16040845519) (lf 3252619) (lf 13422805064))) (node (node (node (lf 13221798021) (lf 900822184887844922) (lf 13221798021) (lf 13221798021)) (node (lf 99517816152213) (lf 7010591495007622332442) (lf 99517816152213) (lf 99517816152213)) (lf 1843405) (lf 3457347)) (node (node (lf 46732801187861) (lf 981894678385999944) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819316918) (lf 8560172056890246201400) (lf 12819316918) (lf 12819316918)) (lf 16577847527) (lf 3449251)) (node (node (lf 86322065875085) (lf 8559955857719852957704) (lf 86322065875085) (lf 86322065875085)) (lf 48933166948361) (lf 16175136944) (lf 125355869110316)) (node (node (lf 12215181474) (lf 7231952416195958210572) (lf 12215181474) (lf 12215181474)) (lf 5704933443) (lf 3162383) (lf 136354072559706))) (node (node (node (lf 614411) (lf 1026922978078392378) (lf 614411) (lf 614411)) (node (lf 101717107957911) (lf 882793493264105504) (lf 101717107957911) (lf 101717107957911)) (lf 8265145767599913156766) (lf 3293521)) (node (node (lf 10256777044238822162438) (lf 9150611993433217990732) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1663171) (lf 909834882774548548) (lf 1663171) (lf 1663171)) (lf 136905372803301) (lf 1116992772475125814)) (node (node (lf 8191210140627843104918) (lf 7453367386077380771848) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 99740291179273090748661770) (lf 7986667575) (lf 109963377180726)) (node (node (lf 8633913990596238000266) (lf 7231817312605183361044) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 1531272257522516036) (lf 3162395) (lf 1080958476085624876)))) (node (node (node (node (lf 1335429) (lf 7379535399074901999670) (lf 1335429) (lf 1335429)) (node (lf 1369155863667154988) (lf 81369766690836) (lf 1369155863667154988) (lf 1369155863667154988)) (lf 53332287348809) (lf 3260711)) (node (node (lf 1302673) (lf 1035951066443415616) (lf 1302673) (lf 1302673)) (node (lf 66524816023605) (lf 8560118003799113007142) (lf 66524816023605) (lf 66524816023605)) (lf 15504007363) (lf 3318163)) (node (node (lf 12416458901) (lf 9150612001129799385178) (lf 12416458901) (lf 12416458901)) (lf 125908377215173) (lf 129207784521898) (lf 819740898383806492)) (node (node (lf 15235080355) (lf 6272559594774731063308) (lf 15235080355) (lf 15235080355)) (lf 1695823) (lf 1040481) (lf 15033172032))) (node (node (node (lf 4630618117) (lf 1116992771199598646) (lf 4630618117) (lf 4630618117)) (node (lf 12550856883) (lf 8560145016600784257046) (lf 12550856883) (lf 12550856883)) (lf 14967070875) (lf 3473717)) (node (node (lf 1812127763) (lf 9150503904843137646664) (lf 1812127763) (lf 1812127763)) (node (lf 104466155389082) (lf 855780692129726512) (lf 104466155389082) (lf 104466155389082)) (lf 1892455) (lf 3539307)) (node (node (lf 8043492070650799079562) (lf 5460866824533992112136) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 15503909059) (lf 131407344877774) (lf 8265105201110486532124)) (node (node (lf 1026919682631049378) (lf 7231817308207136849932) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 53331750395977) (lf 3547567) (lf 136353133035596))) (node (node (node (lf 1122313) (lf 1008908577555349562) (lf 1122313) (lf 1122313)) (node (lf 828761849185206420) (lf 882790194729222170) (lf 828761849185206420) (lf 828761849185206420)) (lf 1679517) (lf 3260741)) (node (node (lf 14295408787) (lf 9150611991234194735176) (lf 14295408787) (lf 14295408787)) (node (lf 35738356228145) (lf 1044936275599687736) (lf 35738356228145) (lf 35738356228145)) (lf 1908841) (lf 3383707)) (node (node (lf 10537312397) (lf 693629114774667272) (lf 10537312397) (lf 10537312397)) (lf 57729796874249) (lf 1666396739890462770) (lf 12080119860)) (node (node (lf 126456052375714) (lf 8560117989505461846028) (lf 126456052375714) (lf 126456052375714)) (lf 14698586323) (lf 3293455) (lf 136354475212896))) (node (node (node (lf 1663115) (lf 1117002666804314176) (lf 1663115) (lf 1663115)) (node (lf 135802102669463) (lf 7010528450110397169700) (lf 135802102669463) (lf 135802102669463)) (lf 1004422578034032798) (lf 3473749)) (node (node (lf 12282159251) (lf 1117004866230616140) (lf 12282159251) (lf 12282159251)) (node (lf 15235375299) (lf 999906875724726340) (lf 15235375299) (lf 15235375299)) (lf 1080992019110461640) (lf 123151745286155)) (node (node (lf 158336117121052) (lf 8560172030501967134728) (lf 158336117121052) (lf 158336117121052)) (lf 129207314768067) (lf 16577781975) (lf 123157516910646)) (node (node (lf 26941055131661) (lf 7231844334202947633172) (lf 26941055131661) (lf 26941055131661)) (lf 14295916741) (lf 3440925) (lf 9150611975841031946284))))) (node (node (node (node (node (lf 286725) (lf 1008905279020466228) (lf 286725) (lf 286725)) (node (lf 97318390292621) (lf 747678907372978196) (lf 97318390292621) (lf 97318390292621)) (lf 52232775720983) (lf 3244321)) (node (node (lf 9887797121270128132100) (lf 112158642372672) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 135802505322647) (lf 855774095059959844) (lf 135802505322647) (lf 135802505322647)) (lf 53332287299617) (lf 3211609)) (node (node (lf 100615985488019) (lf 1008922873220038740) (lf 100615985488019) (lf 100615985488019)) (node (lf 55530505183301) (lf 999910174259609674) (lf 55530505183301) (lf 55530505183301)) (lf 1630363545429098570) (lf 1117002668079775816)) (node (node (lf 1008894837821505680) (lf 74772696924168) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 1679437) (lf 66527500640313) (lf 136351656640566))) (node (node (node (lf 1335443) (lf 8412553067204515938358) (lf 1335443) (lf 1335443)) (node (lf 16107577516) (lf 8560009908611962896406) (lf 16107577516) (lf 16107577516)) (lf 66526426865737) (lf 3244331)) (node (node (lf 113260302041226) (lf 125352782102592) (lf 113260302041226) (lf 113260302041226)) (node (lf 16711622837) (lf 882796791798988838) (lf 16711622837) (lf 16711622837)) (lf 1603338648727339076) (lf 3457381)) (node (node (lf 101165137297544) (lf 1053965466563592288) (lf 101165137297544) (lf 101165137297544)) (lf 7822338331541218279556) (lf 69826572574823) (lf 900805692213428252)) (node (node (lf 55528894341157) (lf 7453151215494289850380) (lf 55528894341157) (lf 55528894341157)) (lf 7449731147) (lf 925793) (lf 16643981376))) (node (node (node (lf 11074084997) (lf 963870384271835190) (lf 11074084997) (lf 11074084997)) (node (lf 6863008549520194945170) (lf 82469278318614) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 122610245001371) (lf 3522871)) (node (node (lf 10403111059) (lf 9150539933640156676168) (lf 10403111059) (lf 10403111059)) (node (lf 69823350956091) (lf 855785090176237624) (lf 69823350956091) (lf 69823350956091)) (lf 15638257891) (lf 3482023)) (node (node (lf 18143888236557) (lf 630578719991365640) (lf 18143888236557) (lf 18143888236557)) (lf 126458200178888) (lf 7584161873) (lf 1080949680932519964)) (node (node (lf 1368103) (lf 720652911562194956) (lf 1368103) (lf 1368103)) (lf 12396716465226540220488) (lf 3293449) (lf 126458065109076))) (node (node (node (lf 9731907717) (lf 900822188511789114) (lf 9731907717) (lf 9731907717)) (node (lf 34638441930775) (lf 792721501253402656) (lf 34638441930775) (lf 34638441930775)) (lf 69825498701911) (lf 3244363)) (node (node (lf 14295408773) (lf 1053952272424058952) (lf 14295408773) (lf 14295408773)) (node (lf 1597507) (lf 909831584239665214) (lf 1597507) (lf 1597507)) (lf 13282196226605860028488) (lf 1138752)) (node (node (lf 14966595743) (lf 7010591485112017682440) (lf 14966595743) (lf 14966595743)) (lf 15638012041) (lf 1859763) (lf 125356405981236)) (node (node (lf 10994736881380117200906) (lf 882782498684698636) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 14430134419) (lf 3277077) (lf 15436071014)))) (node (node (node (node (lf 155659) (lf 98964502741044) (lf 155659) (lf 155659)) (node (lf 792728653582860428) (lf 7231979442191768993812) (lf 792728653582860428) (lf 792728653582860428)) (lf 16577716439) (lf 3178789)) (node (node (lf 7526974222789667537028) (lf 116556688949312) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 9076626847213796245654) (lf 792724799788285990) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 7181475939) (lf 3359067)) (node (node (lf 10805764245) (lf 9150666041026793046100) (lf 10805764245) (lf 10805764245)) (lf 97926681079912863791333380) (lf 131407411962059) (lf 136348771008632)) (node (node (lf 2886000675) (lf 1044909887320686600) (lf 2886000675) (lf 2886000675)) (lf 44535388872717) (lf 136905708339384) (lf 136351925076026))) (node (node (node (lf 1089541) (lf 954863182198341686) (lf 1089541) (lf 1089541)) (node (lf 3691421747) (lf 792716003695263766) (lf 3691421747) (lf 3691421747)) (lf 12691900407449987498056) (lf 3211569)) (node (node (lf 10805715081) (lf 128651317035072) (lf 10805715081) (lf 10805715081)) (node (lf 1414164371814629418) (lf 7010555475006696325162) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 128108474425509) (lf 3408231)) (node (node (lf 50031738724379) (lf 9150639029324633423974) (lf 50031738724379) (lf 50031738724379)) (lf 8412670172896167501956) (lf 13503584177088541573198) (lf 8412616103305648078876)) (node (node (lf 99517413499043) (lf 8559955859918876213260) (lf 99517413499043) (lf 99517413499043)) (lf 16040714443) (lf 3187075) (lf 123158724870216))) (node (node (node (lf 13221601413) (lf 1026920779055136822) (lf 13221601413) (lf 13221601413)) (node (lf 1387137825643986964) (lf 720660608143589402) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 1794253) (lf 3309887)) (node (node (lf 14161240211) (lf 963880279876485192) (lf 14161240211) (lf 14161240211)) (node (lf 1432213955031851062) (lf 7453367412465659838520) (lf 1432213955031851062) (lf 1432213955031851062)) (lf 15638257831) (lf 3473779)) (node (node (lf 1279039888305586188) (lf 7010429355525432049672) (lf 1279039888305586188) (lf 1279039888305586188)) (lf 57729796874309) (lf 132507124957360) (lf 112161729380396)) (node (node (lf 1324114369164140550) (lf 7010528436916257636364) (lf 1324114369164140550) (lf 1324114369164140550)) (lf 1728595) (lf 3244301) (lf 136353804124246))) (node (node (node (lf 106507) (lf 8412724206189379584058) (lf 106507) (lf 106507)) (node (lf 93696104730989123407855638) (lf 855771895499833376) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 123710025162911) (lf 3211601)) (node (node (lf 1237015) (lf 9150566957436944203852) (lf 1237015) (lf 1237015)) (node (lf 13624713411) (lf 1044939574134636606) (lf 13624713411) (lf 13624713411)) (lf 136905372803303) (lf 1032203)) (node (node (lf 12819095703) (lf 7231979435594699227144) (lf 12819095703) (lf 12819095703)) (lf 50033081294923) (lf 8523800631) (lf 12080627764)) (node (node (lf 837764100167843978) (lf 999876089399148556) (lf 837764100167843978) (lf 837764100167843978)) (lf 48933972369429) (lf 3277079) (lf 16107159664)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1053941277307781172) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1450033) (lf 882786896194338836) (lf 1450033) (lf 1450033)) (lf 53332287348821) (lf 3162407)) (node (node (lf 647179) (lf 1117012562409111616) (lf 647179) (lf 647179)) (node (lf 35737953558581) (lf 828753596270444582) (lf 35737953558581) (lf 35737953558581)) (lf 15369789635) (lf 3244383)) (node (node (lf 12416458903) (lf 1008923972731666518) (lf 12416458903) (lf 12416458903)) (lf 125908377182403) (lf 130857656139978) (lf 136349911810076)) (node (node (lf 15235063971) (lf 5903624713299868942348) (lf 15235063971) (lf 15235063971)) (lf 13758980237) (lf 69826438225983) (lf 14227767360))) (node (node (node (lf 4630585349) (lf 1035927976698970166) (lf 4630585349) (lf 4630585349)) (node (lf 12550840499) (lf 8560117995003019984918) (lf 12550840499) (lf 12550840499)) (lf 1558297154224275530) (lf 3326257)) (node (node (lf 1204243) (lf 8043699260418551283784) (lf 1204243) (lf 1204243)) (node (lf 102816351084699) (lf 7231952435987167510576) (lf 102816351084699) (lf 102816351084699)) (lf 1044961022799544484) (lf 3342697)) (node (node (lf 120409073885339) (lf 1080992561886003306) (lf 120409073885339) (lf 120409073885339)) (lf 15503909065) (lf 132507192090831) (lf 7896161312436369653788)) (node (node (lf 125905692565637) (lf 675616915288408076) (lf 125905692565637) (lf 125905692565637)) (lf 53331750412365) (lf 3260675) (lf 116561923440716))) (node (node (node (lf 73735) (lf 918836583665762362) (lf 73735) (lf 73735)) (node (lf 101716973625493) (lf 828746999737548826) (lf 101716973625493) (lf 101716973625493)) (lf 1843357) (lf 3178821)) (node (node (lf 10182836931262867980292) (lf 8855446071655795523656) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12819316894) (lf 909828285167910968) (lf 12819316894) (lf 12819316894)) (lf 16040911015) (lf 3187075)) (node (node (lf 10537361557) (lf 8781316786604770230280) (lf 10537361557) (lf 10537361557)) (lf 57729259970569) (lf 811091) (lf 136350985551916)) (node (node (lf 15436406946) (lf 7453313345080875483148) (lf 15436406946) (lf 15436406946)) (lf 5704933395) (lf 3211535) (lf 14630764634))) (node (node (node (lf 1155211) (lf 1116994970625966138) (lf 1155211) (lf 1155211)) (node (lf 105015777091751) (lf 999887084515426336) (lf 105015777091751) (lf 105015777091751)) (lf 1008928926708973726) (lf 3342673)) (node (node (lf 1252047979033059334) (lf 9150621000632472748108) (lf 1252047979033059334) (lf 1252047979033059334)) (node (lf 1728707) (lf 107758045757508) (lf 1728707) (lf 1728707)) (lf 132506789388489) (lf 1116994971498381370)) (node (node (lf 1318945) (lf 882780299124572168) (lf 1318945) (lf 1318945)) (lf 99740291233317385855918090) (lf 16712130791) (lf 112162400469046)) (node (node (lf 1053944578863022218) (lf 693635711844433940) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 1531272257522515988) (lf 3195163) (lf 94566456229932)))) (node (node (node (node (lf 1597573) (lf 7527109351664846848054) (lf 1597573) (lf 1597573)) (node (lf 167133284016172) (lf 999880487445594132) (lf 167133284016172) (lf 167133284016172)) (lf 66526963769431) (lf 3309863)) (node (node (lf 1695889) (lf 1053965465221333056) (lf 1695889) (lf 1695889)) (node (lf 1405189058262908980) (lf 8781478932684030279718) (lf 1405189058262908980) (lf 1405189058262908980)) (lf 15504007331) (lf 3342687)) (node (node (lf 12416360585) (lf 1117012562812010586) (lf 12416360585) (lf 12416360585)) (lf 117111478853765) (lf 1071985919098699946) (lf 8264961085922410414108)) (node (node (lf 12013887651) (lf 6493920523659648335884) (lf 12013887651) (lf 12013887651)) (lf 5436465227) (lf 1040449) (lf 15301640256))) (node (node (node (lf 4630683653) (lf 900819989488533558) (lf 4630683653) (lf 4630683653)) (node (lf 12282388643) (lf 7453367393773962166294) (lf 12282388643) (lf 12282388643)) (lf 14698569931) (lf 3506485)) (node (node (lf 10134659219) (lf 7896161336625625464904) (lf 10134659219) (lf 10134659219)) (node (lf 102816283967642) (lf 882802289893998640) (lf 102816283967642) (lf 102816283967642)) (lf 61029942616103) (lf 3260783)) (node (node (lf 8043618171440365453450) (lf 5682227753418909384712) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 15503909071) (lf 1974385) (lf 9150548916650155622428)) (node (node (lf 1026915284114751620) (lf 693631313797922828) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 62127843418185) (lf 3178761) (lf 13691240524))) (node (node (node (lf 145136138895364) (lf 1026922976333267002) (lf 145136138895364) (lf 145136138895364)) (node (lf 99517749035156) (lf 882790195266093082) (lf 99517749035156) (lf 99517749035156)) (lf 1008926177527169180) (lf 3342661)) (node (node (lf 99516339626131) (lf 8634112164368642523208) (lf 99516339626131) (lf 99516339626131)) (node (lf 35738356228129) (lf 8560289150480558047288) (lf 35738356228129) (lf 35738356228129)) (lf 57731273498697) (lf 918820095219302428)) (node (node (lf 720662262378037388) (lf 6789149491433807593480) (lf 720662262378037388) (lf 720662262378037388)) (lf 57730333745161) (lf 2023651) (lf 112162266251316)) (node (node (lf 1400875) (lf 7231979437793722482700) (lf 1400875) (lf 1400875)) (lf 14295916739) (lf 3326223) (lf 15033417824))) (node (node (node (lf 1155085) (lf 109959619084352) (lf 1155085) (lf 1155085)) (node (lf 105015642841255) (lf 7010555471708161441828) (lf 105015642841255) (lf 105015642841255)) (lf 1843297) (lf 3490133)) (node (node (lf 14429642899) (lf 8265105231896812109908) (lf 14429642899) (lf 14429642899)) (node (lf 1613893) (lf 1044942872669519940) (lf 1613893) (lf 1613893)) (lf 1117020816129425608) (lf 136348770959424)) (node (node (lf 158336117375009) (lf 8781532959386884407304) (lf 158336117375009) (lf 158336117375009)) (lf 8043708269824413548682) (lf 16577781943) (lf 125356540198966)) (node (node (lf 24741897609229) (lf 720657309608706068) (lf 24741897609229) (lf 24741897609229)) (lf 117112149942421) (lf 3490077) (lf 1080958477025542188))))))
set_option maxRecDepth 524288 in
private def p21077 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16ca350c6d30d651a2636986888bcb1b4c2f246638dae2eba2d6c6d70b59194e36b86628c83194c32046018ca6180233fc6a10cfd198635086608bff1a842ff42eb8d8e0baa35dc6c70d7519ae363866a8d4f1b1c35345b78dba16da35cc6dd0d711ab636e86ac8ca3194436246b78ca21ada34fc6510d3d1a36328868c8cef194433b465f8ca2197a34ec69d0d851ad634e86b48c2b1a7430a46998d821a62345c6c10d15192636086488c131b0430446598db21962308c6d90c211576368855c8cab1b3c2ae45b78d921572175c65505d5005e2db80168b6716cc00b45ad8b5a005a0a6c577029930562bc858c968701ec5a1437f80fa0dfa04ac0770129024603b8090870301f41c0438380fa0e0a0fbc07b03ed07be03d81ee83e301ec0f841f580f607d2047c077011d023603b808c812701dc04943e180f20f8209ec079027904ee03c813a827f01e409f4b498aee2d22593c2f5164d304e0238b1898230ec41a04065890e0d6c032462b8c7a1b1c3154c0f8af2162a5b1c2e1043517b60fc8b6281e3189c36985ed00b609ac0784c0d974a193e34e864e981709a430f46698ca219a2604c5cb0beb1b5c2fa4c07804e07525d4c2690ee52e061ce80a68bab01d45d4848717021752602c5a902fd300e02c80f09803058c05348959236167c44a4bff816208aa2d8c5b103cd2ff6023806c813302642a285d50dae18b41104bfb8762029a5fcc59d0e592fde278806c97530e7c04c4b759752021a391c71b05921c8a2f3c6c10bcd176602b809900ae176436985ed16e92fd6170817a97d701d41cf8bea97e70ecc053405f80ae017a5f8cbbb02fd2fbe267854c973b2e7404c46658db219925f6c07b014d2fae1ae806380ae02642ea86d70b7e018c00381c48447088c0534b9f81322e7c079438580fa0e123f4c7e50fd214ac3f74be986a20f12032c0650c5e05fa5f3c09f04491c9e170872697cb027c1154be38062021a5b2cb6501312f8633683c697bf16ac44c45df8bbe02625eec05701e52f6e2428bc497b3170c3384bd7899e075a0e2c1c503991b6e135861e8d971b6c365855c8ee30b1c3b84bcf80ae2f3a5eac5c30c612f4e176834097a3015c0324bcf806a017a2edc5db01312f361708220979712141e54b79813a165c298853f0455187e02b8ba50d3a187c0e58013000e2de25d2c0570b8e17c45d24b9d973a073a5bec09916fa05fa314c69d0c51196e369865a9793152c1154ba9975202625e3c19303752c4e04c8b1307892f1604c83cb16272c4c2ea4bc386262c425c7c191171d2f0602b808300c22efe2e185ce81e302f407841e3855a078a5dec5a311b5205e03981e29013205c2cf880897772e843034bb98cee19442e94bb78b3622ba5d6c077015a082c5d645bb8b7619da5b2cb6500c1249e2d58926976b2e8431345dd8bba026233cc6db0cf108c6118824c926f16a449b4bb38462092a5d8c16b05b52d8e0558b628bc7178c36c85c0974f02a45d346238dae188a30dc6d30c3518be30385c38da6170a07cc05901322e7c07c46258c4a18bc10f45cd8db217325b3cb67043d2ebe2ea809896df15745b786a2975b01340464bab8db218925cecb9d0c352e6e02d8b9a9753175436b85ca974f01dc021808c8b7702642dd85de9737063c0e645b580b22e6a2d7c059013217542ec85af0b6a16fc2f68ba580be0014078462f8db218ba5d1c05901e12e8636985ec973f17b45cec6d30bb12e6e0788b998bda16d431ac5d9013116e62dc863496c701dc0ac8b628bd31b5c2f44b97866200b25cac059006a2e4e02f8b9181322d965b285be971f09dc0ea45f98d8217e25c6c1e50b6318942d885d78bae02625c5c16b05ad2e261b3806c96eb075413180f08c2f2dd430b4b878dae185a2fbc6d90bed2e1604c85f70db2175a5c1c26305b52e062d78b7f8c0605f25becb650c052dee04e82248c3b02f40c7805b01e2072c2f7c5ef0d8218725bcc0f100be2dde2f48b758dae16fa5b9c60516e31b642f14b6f8dba1b220f9c07b03e52db62dc861e96d71d645b4c59f0e95071630f80990b7217720dec1bd003a07120a0c079018e05025b3c0990c5a2d9636b85d496c7012c0464b61813a0b6a5afc19103a92d760c881d696b701240364b59803e00ac0dd464780f205022dec5bd0c8d2d5e0cd819d0ad50536279858a825f04bc0a6463b8db618ea5aac23504b52d4e0cb802c96a301340df4b4f81c22d3a321c6dd0c852d3e11b8b4d854e096a366c4fb0a990fde1e983f68cf71b342ae45fd8bfa1b5433d4b4b819a15aa347c6dd0d1d2d26277858a968f02cc1124b4589f6162a5a1c1a103e12d061e883f4967f006c0148326967b06540c982be96770afc59cc07b032607c259bc4110816034223bc2f508ed2cd603e83ab05ea0e12599c21f0c2e1b5c3164b31876205c42088474965f1b042f74b2d8686131e26384cd0ad52cae11b82589653028c0164197832a065c2b54b2787560d02592c58b0aee15e41a44b238a9a2c861da80a6963f157c2b28414963b059c23a4b1b873e0f2234ac6d70d292c66058806c962f0da40364b15816608aa589c6d70cd906be06d81af005911de03e83ab06fd11ce23b80a508e52c460dc81b30059142e1b8850a8d4b1b6c352443986e210e21f0c0cf02790f7e1ef83e100592c3e23183d9086d) (ReplayFast.packedGroup 6 0x1904128494793020e344a346d9828e1b624a6c49309691b6601886d90109252e0a58c38928309ac5cc493f927e253449e8147129524fe49f89410292256249fc14b028a24fa61cc085187203626a8c03700c20c3c32c85c09a9f12342534d4d8af60a942c64bd597aa087a6a5c659061935262bd858c9a7708141124cb5836a32d412c4c09829210d46178c091a75351e0c581cc9a8b0f1460ccc190ce10f7e00f802500560f7c2014d43873e0e241b9830d0ccf196c3334d4196520d0a69fc3b3068534f6177837e9a7702ec0a48130888b11143234d3996ae075269bc435026534d605e80f49a67111c23b4d31819610340864d2f815201b2696c18f038934ae2b58d29875e143c17e83809a4f075c01180a69a4b02042fe4d238b0215aa690c4fd0b15347e24784a69a3b0a845aa4d1b82ca2fb265cc4b50966015465c4d1986260c8401645fd829e17f41fc4d17809e0252520ca8b152a141454f44f38aee13cc2c749b780ee01ec0da82128d231a4403049b3948226dc1c489b294830e2c1c68a408abb15744fdc67f07e9153e29a854e93e727ec4f98147134129fe353863c93a308bc12641ff83fe07ec4e849cb939607f453f44a9891e12a268ac6410d011c3e27a858a898b13142b546ff8dfe167c3874d138d4e129a534ca6914a93446509814913c5343e52d8a71028e278a686c03100c22efe5df86b28e0316942cc8700937f052c0a289be939305244e44a6993a6051c53447c58332075a3dbcb7717451eb63e287b7060e1eb2685c19f034215aa684c0730bb90bc617883db065a13b419345ad80b6062c2d64c6785da319a683c0bd173d34161c0844f0709340e03a83a50cc506ae0c581aa9a0312042364cff815a081c0484cfd82d60ad409d4cfb816605940534cf9816633de0b380a699eb0ecc1a34cf3840a33c60c981ee916333c4679859b0b3e22c2679c93b0b5222d2678c5a10b3216944594cef87ca103c17c856a99db123c2564ceb87160e244d24ce9815626a263ac50518e9339e21a837299cb135c0ee4ce3874e14141c580850b96194c1ba800d192533865ec83c6983b00fc60e4cdf8a0a14ba66ec5191669178e1aa83f30bc6018266dc0b9017a26522f1c5e301b13366066864699af059416c4b9f80b22e7a66ac0550059334e2bf856a99a306340fd81e4999f027c666c1d7003a01b2665c545044133260b480c70219331e1d883468ab30eac2ac4b99973203da662c2b503dd0a8e2bd82a30b19330e056809094572a641338a2a998312342544cbf81c2096a65ec57b09ea163a65dc0c10275156617a8342865f093c2ac84ac864b0c9400f832e99730bbc1934cb789ea325a65ac567097132ce153858c996313d42598caf8abe162a656c237057d19e633c86a5094e155c1fa4cab89ee12ca654c5810519329e1ed8402994b159425a84b300aa0bc41934ca383d60afa650c4950a2d327e18e84b2993b126424b802c9937157c25c4c9983d6146264bc495096932560f582b88a1b123c2864bb1856a2ec2649c075074e198a648c0770156029a647c01b03753236027808e84af095c02881c0991717a42e54c898936145a643c38d007a1b1a642c44b08aa04f400d808e9907010c0474c8182d2031c09d4c3f888a0f82041c083187e05f263fc0cd046e04ea63ec0b1162f012458b4c7b84d62e8a608c2ed0822304263cc03d071e021a63bc3590b0e139263ac1fb031a1892639c40701e931c601480c3018a0d24268c4d109aa15aa637c2f905ee15aa2d8c073055a16c2348c617039910de348843698db05946274c6b83162f3c30b81ca98d30ec41a44c6786c60d0a632c3a10cc5318e0b780a698c300c41a8838f18bf01845df808498bb172433b83ca98b7104423d4b7f8bd22dfa62cc4950965315e16b8c4d05b12dd60c7807300b618d42ee861b0c522dd262ac4330265314e1d1866298a316fc02f4c4f84c60b62626c23d057d312e0b98b20989314dc0534c47817e0432622c48302f9310e243838f007a31060be8085187f17343024c3d876a14ea61dc4950a3930e62f285ce8bdf17bc0e74c3797a22f641e24c3586b6121c5e88c338c5e05f2618c53f09f930be1c78084985b00c402f4c2b890e05f2614c0f30bde074200bc0f3165e005a613c09d05b13096176832698470d6c5e84c21832e06fa5ddc483080e05f45dd80f2966712fc2a18b330399307e3318b7e97c3198c5f04c1d87e6036259ecb3d0375306e176834896eb072c5ba81e69833170c0304c1787662f8e176834297970d6c3674bc1897a0d225d7c5b70c71189631281e4973b0bb41b1832a96f319b41e2461d84d218725bac26305560b4a36ec03101061b6614885ce8daf170c5e846d585da0caa369c21f0b52086a179c2f305e215aa368c05f16ee300a367c54507460f1a148c5c300bd0a26144856305211b261d48b7880cb015c03246c780de2dd20e2c05b03891b1602d8b9c835f03940d741e380e6078a361c3a117951b060378bc08d6701bc5f1406180ae01820e5c05b0395021e037808683cb01cc0f2413180e204c2099c0710265020e037808286eb01d41ba41d180b607420e6c05b0399073e02d81ce81e7016407940f580b203d207bc05901ed0dce03a837286ef01d41bb408580de02120f3c07303cd0de603a83788cf71b5433d45b38da6)) (q (ReplayFast.packedGroup 6 0x2264443880f103222843fb839106160dc424781a710fe12b4349868f0d451fee2ed869908d510de44084368aeb246c3fd848f1096245c40981a7045e0f642ba8baf1b59220611785750cf51a4e2bc8b448c57175c3328d6c8a13123c2844203834e080c31582508cd7069c125443998de0d2209bc8ad026e117422d881911422224228889507a6169c1b88439169e228427a88d9167910e609684390d261aec5a4889d0fbd169e440859f11e5168e1828af715ea0e2c4f341b9852e1e7209bc45b111204dc22e8451115a16ac2ce881911422f7c4438dbf06e20e4443f8915115e11cc20b8463160d04de22d8137169e249209bc1370b4e168c2ce845d169e369c49d8919037219aa09bc237026e2cec070825e9787027c23d4a7387ca2c4248ac4f9181d06e627b8237122a06e45398d53195612d409a8bc29bd70f942b541b981d606e412f4de99a3212ca6d9c2d905752cf66d98b3d0969141e1b885069bcb0eb41c04d5389ee37946d98243048a34623a4c493096d19ae1e9859d0b461d244758423060a354c33583f4967b015459e439187a60dc42118305077a0fd41c8866b8cd619f26abc1051aad379e00e802b064d379646c8b3b0969334e2498cd294e7126424b8a72920b0c5425c48ff8eb60a6c3ae48d98ace126458747878f0e0a5c3d34299853a0a643b948cd853a1e5a214c0791bc5108621088cd08523792460cde1057110862108de711b1108647f8905084223026f3c41b084e232a48ac07900462c3a46cc8d9083224526f2c901083a231a6f1c2bb057a01ec6f04aeb80f201ec15e4a739bc200b409a8b0e88eb027c23a448389062bac2438a728907120c2408a6e95db29c4574848515d9378612182450059377e15c8b430ad5354e47e88eb06e2354a6d9c4b31b6612ea6eec4db1bb70ecc1a04dd9832e06ea6ebc04b011922762cf8507113937560d38752923324642ce891e9ba715fc24f856a9ba3012c056808c961f07c415f468f8d1e2c3a6e7c5670571373614e87a89b97124c27484b29b93221c04087f693f7347c4fd86a89b8f069c3a54dc58b46169420d889097bf2f7c48d4dc391d6167446c4dc180aa0caa6dfc2fd1abe0e126dac5790ad52cd66da8b349b7b0ebc2a64dbb89f616426dcc0d5103633b26dbc5a5110d16de11785730b6d092e117824a9b6b113c6a14db38ace2cea5fcc2250aa91d0e1528cbc8e1f15e438747298e862fe439447438b3e16ac3a14db189de163a6d7c2a50b1d36b61178297049536ae02680949b5313d42a642fd8056007c17e4d5f813e357a283c4910a56141a6d3c8f10b3a23f2490c4851241357e112891085fb0bf41778d5e9b4b12e425a84f7064d368e026808e9b430354491c72b0b4a248a6cfc9591b2f1fc46c7c59f0f4d25662d285990f51206e35486ab0c8219fc127855b8ab60fe23a4c81b0b462562395c7490b3e1caa442c8850b3e23f26c0c49309d212d26a9c3bd07212d061858b409a870bd46c04b0f91322c3c449473d88361cf2495c09f1aa5244e05282d8911b244c2cf888c9227223c2d28912924b365c6c748ad9146168c2d285991149228e451859f0b5624aa451c8b50b3a228a40dc8ad0b562492406c80d0b4a350a406c81b0b3e2032286c6bb0a19367600f81c09b370bf417784b29b2b06840c984b49aa707dc0158384976f05a4063813c94a313ac6a947858f4a0a5c3c24937852e1e22214c41f085222fa494c02d048a249e1f3856a924716643964911875e1542483ca510251226e44d859f0b56248a44dc8a70b3a226a445c907111e166c44549078b3e16a448848899112167c2d58906911322242ce888e914322842d485ab12512286493859d0b362282493c8b30b4e2292457c8930b3a2242403cd951026167c403489f913e167c49b489f976e22aa40cc8190b3e249a40cc89f0b3a22ba191c323036e12e2405c80b0b3616a4407480b9032167c4054d9982c2029a4acc5a5113d24a6494859f11410fee4ac83fa9b2f16ac447888d8b3222326cac5ab0b3a203a6c9c09d03ee009c09d4d91818203b2466c423084a105c4664d8f920a16644834d8d82c2061a6a1c599101d272e1748d4283ff07fc4e54d8b80b618d2680c3a11a0131c61d98c709af301dc6bc4d55807635520d5c0350355321622b8c848d8300c43604d11833634426bac0551ae935b61cf8d6c9b1305b46b04d59807235626c3c17305b12e260588b889b0b08dc15c444582da11126c1c0e11a3934be0218d2e987f05b461f4b438a222d0a6c0c3ab070135fe2b0858a9afb009c00d81c09a2309cc0ec4b63846e0aea528cc47025527260fd8b6293830ed40b9847891cf014407648e39a22296a46fc9c113922942461c0b30915204640888e30a46239a408c5270a4a237a397c81111860354397428f8b0210441474d7b86160c243d54445819e11126bcc0a9164135de1ad84870795320e0548c829aeb08142588d73832606fa6b8c16d197535be24f802c9adb0ba41c483729ad7132c69f437b89420dec28b4d6982de0b626b3c1eb041935962a48bc49ac7054c09e4d61888e04f26afc1bb0971205e40b86291a1135761318bb09383052c0a289c09ab711341934d59829602126abc5810525302601f8c08929700e44a54d558402021a6a9c493096530e62dd83c89733062c0e549598d02) (q (ReplayFast.packedGroup 6 0x306470d4e8d876637f426b802b06913a2e20b87c89d130e8c7394e87970e16fc5e746178c2e351a742c05506593a0e2408e729d030e845c84e7f809603b273ec3891c361414337c66f0cca0dd273dc6d70ce139e602980ec9c370e2470d4e7780ee2c941094e7580ba04a25f7cdfd17dd39ce1ad8c19079539c65dc83c69cdf0ea45ca4e6d857e05ac15c4e6b8302122a412c2c705922092449c5ab0b3a1ea2436c0cd027521ae247879c903b0b2440e4845908a21ac162888e908f21b442382c51125371e3ae8dc70f3d39a62cf879e9c6f153429a8cc7081e162a4fac0b116b51c061c9843b1c6d1bfe38086fe91bf237c4fa4b258032008c0e046ff8146009426e8b250dfd399e03b807b0421313603d80791899399605082d89cc701dc03d899d133207ec4cf4e61933212944d24e5f889611ea72ec07d00f6147272dc14702f939662bb858a995b01ec03c8cac8a73028c29c8b490a79395e0158029048d394e7298e5583d22302729c02d0272378a728c495005207ac1228c9918760afc1d7813906fd393e03d807d1875359e0f58d671c9b084c725c0ad011d39265958d5300a236ba5d3c207174d391e06a87109c8b06446fe4b6f96de129a721c5cd1ab116de24685b69c83045c20a4e3f876615326efcb3b0a990a4e2bf82929b5f07ac0f681be946f2a7451b826b159530fe15b8c3f1bbd0bee17d8443070932260258094929b06d44a64a6b94d600b259dc3b519f129361da83ad1911292e0b68dae93fb0f8c59d466780ae176a187c44b08ae04f2157c2e906ea199c187409180860242119c2cb04660aba4ddc9fd1376052452546d38402186c31886d2940314d464449fd829626ea4e2c307094d26f64de8149028a27124dec9bd029629324fcc01f00d927d64d589f9028e28024e1c9f5028e27f24ddc9c3028a26ea6ecc0471bb138f605e80f284af065c12b4e3b9a1607ba71cc3ad088e34f271bc3ad1a7938d623580b71c6710cc09e4e318c1205fa631cc63025138be01880609c57006c7154e2d8b722f32715c02906512fc65f88ba29c53197c2e94aed808e12cc0e0448389062bb2713c49309d612d2712c19903a9388e1d582f5069138861d485329c3f016402d82709c3b03544e84bd597aa018270dc39f078d163e2bc858e9c33246c01680db04b5385e1d6837e9c2b15a42b184149223244429b85169c27015468a4e11886a294a707c05716c938362678c669bd700cc05d8145026237ac0304e0b880e2eba0d0c1f303de068428b4e09818e36222f1c0330bc5381e1f9830c9c0b125428c4e0384d62b1a700c513070105ee0bd862f8c5e018218ec31d195537fe0ef85089b9f32640f58dce9bfb135c0eb4d7982e635e2121c2430571250602d89409bf70d446fcc03700c137de0388d069beb011c5a94df388ae04da6f8c053064d37be29e854c9bdb21dc20a4a6b90ca29aa62bc5610ac60342214c07900f6028462b8428812302a40484317892e0c5c25942df85be2af41718a709bd717dc2e04dd587a60fe26e6c499036212d26cacd9503ed36fe42988b49b6300b409a8de295fb16046f54aaf83ee084a53ecb6302ca36ca493c57d124d273e57e8ae283ff07fc55789cf040229f268ac07d1a2936be0b982ba9b5b21946914afd95fa165c5804803858a200a691c3e31a45226644c8340957712546c0853519e614624edca8513b6080455d4925892a12d44928da780aa12ca2a7c4e90a9d30be01e8c2e9adf064c0fa4d53846e096a647c027191d3456177802c97bf03cc0078662975f02e40794b518a0a079259dc2fb06fd1e1e24a878694e72cec5358a7290270274409487787620d0a429c877058a214a59ec4950a3a064c49b4b3b846a348a583c37d19412bd614d8788907b115c45648398afe21942b54829905220e240ec2c710391e463c48791058a1ea23b8c83d0ee21dca544c93703e923364668760851721941454a6b8b02249a533c4b50ace096249bc1ef0a39037e06f802c924b125428e8bc70969246e11c823b0059219611f8864923305c409447878f0e1462432c241005920f616482cb0f1520e643282cb107920de41c852b106d245e3b78dcd0fe123fe2ce879c91e703841304823858e0b2441148e9884a208242ccac715760b8453542df85ba0b7c533482f90b20b2c417482985920b1c41440c5818603142b548d982ce11ea457c57b1b5d22763b789370f511e1e24a851d075e1e1c25982ef08ba11441bf4787913a08342a58786913b115c258889d14a222b244ec457092a14741d7853b0fff13d445645b1831e16c23c3c213041a0224115429985321e1c3b64299853223fa3fbc7f70b3e166c3fa47f78ffe16a43fb48998afa136a44ac2010db9224617683448eb30c2c3ac487b91d2167c43d487d91d6167c43e48818cca19ba409c09f08f91d6618488bc8a1b064c5a8437186e2143233dc57d0ad6127624e8d6e8adf08bc2b7867a826f04dc456468f97720f122bac5771b6110de68a83f88723069c3ac4137826e226c09b839108ba2d3c21b84511142225440386931baa116c2d3881911120c9459a830b06e206f4544443788b610da247c59f0fbd10de5a7845d0722114440c88890b4e22541e983711a9a123c40388950aea167c448883308d210da2bac57511490e4622d85ab0b3a11744448451169e) (ReplayFast.packedGroup 6 0x26540b689ad0752184c1318b5f13322e54310ce2500e62672309c9a3135a165c1d48ba50d3a1b2425e8b5d0dde2e544cc42cf85c2303416742fb840a08a20bac17701de04b40ba8071014a148449e8613005606740c8819911d226641a484d9172a2d5c1d382fb134d184e49e8b330bb302f403885d8838b0714331800718a118461ae89a88be30eac4d48beb134d14c60b98e6f135914660cc8191093e007403684cf06ca26bc25b8e610c261d5217dc51905f5139e26b840500560b761d98348843b05bc08641fb8162075c5f7822a839f02cc60041c7873e0ba41ba41ad822a071c4d683b1015e059c0d689af0dfe029a0e3c99305ba087425e81c709ce268c4d8859708c226ac20381cf0a621a6c0fd4531838e1f144ce82dd13620ea427389a30b2e06b44d7869d0a620eac4d489a70a82337a298c1ad135e1bfc05780a685bb071c1d9860f1bf908764d883a9038e139c4d18597132606b44d789ab080e26a42a0853083f734044d441cf838e139c052860f03aa1f4470a81211951071e4cd81c7136206b44d784bf022a04844d58993134209a40e786210d6e0b744d441c79336071c4cf83b3043a26740d689af0dfe02bc09089a103f6029a0e3c99b135606b44d786ff167626b408a8993080e2d1c0fc83b3043a33ec635899d134605840c7826b176a26520d6c0af06ce06b44cd89f91d4906b60d689a3038e0d9c0578b171356269408a812113260a241358775069a26a2273c0af0be201b42738367135d17c600e81d709ce161e26789ae89cf04844d080af02ca1bfc05389a9076626c42a083b1135a0e7426e85f10aa626ac2c3835909020f2c33886a109ce31dc25184bd16ba3984176836500920cac22988d68be302bc0b286ff014e0ecc26e854d17fd17be2f780f6835b0d9c72f81ac85bb150463b42cd86960d5c1a182ed134907ee0b3816502c2058c4d689a3132a264c16e82ad04ce336c166864d174207ea10ec3b3015e01ec68d89a3014e30040b38161132626b41358cdb03f617c432785b916da2e644cc812103262684308899f05ba073c16684bd055614ec0f7853f03f20872308c205168d07ee63989aa835b02bc68d899d17fa26640c58b1700da045409089a50032007c0178993134233ec134899f041e072c0fd86190e9a18441a081ad194e0c243a84e5f86ce397c4cd84cf199d397e1d589a713520e74057836702ca397c4d88ea9133e31f47534ea99d563aa44d24eab815e2c5a754c9a91356016c4d380751d1e0d345f04e5f9ad60ecc01280a69b2701641358c290c6a03e430d801303a130a6007801118512f862a28be0831b06340e64cfd84c6309a5edc39f0742269c4d688e91c452ec610b817700d602d25a5c411135924ae1d08bda9073397c23e4445856a11141d8817317da20e44d38b27088e24ac20786470a2a2d2a41ccea9056a11141d8817317da26ac02c82b500f617540a18cfd1b262ec400d8029093620e2754c0590ab221dc4d38029135633f40a185d49d4f26941cd8ceb13561eae1a687aa97bf19c43368ba117bd3a961b384cf199e0d0a635c0b1014d0a2e031826300ae01744d5812b04f2266c3318c6b00e6000c4cc899d1ce6081429f822680d301cc31a4063820a01a475389a9073e0e841d189a7135a26c40318e2280d326a408c8105073e0e8c4d389b100fa0bd47118b271d4a15fc26b806905153a9e0958279133624f40828263073a26ac095827d04ea26a41ad8bd1087216fc25e8b87039d3a961ce807d07420e8c4d689b105ea0d040358c4a99ab0bcc66a4285850a266a751c09f0a75209e171817e8fb30e8c4d8461383320644109460f804606444cc8ea1033200740368367135e06741b284b71cc2029c4d28041133a062475181f9035a183c30986230c121f640b281611346078c4ca47d9935226ac0cd81990056265c24387d902fe122c237816d02e60d243f082bf1346074c4134ea38322066400e89991d4201b41b389af033a0d9425b8e610eab08944ce8999133e083c0fd87549d4306740cc899d034a027c05780b1133e083c0fd8ea106ce0d944d784b71cc21d52750c199133a07ec4d589a9132e121c015834111d2122c3a94e9f8a920f2a74ec34b164d3a6e1b28b5a9a5b01cc6964c6d933a2ec44ca4b33874626a2328c543097e2d9c0398071002226744ca8b33039a0ad40fc862103e61944281852c96cf016c0e285dd16ce06240c7869d03f226742968cc503de140c1588b0e8d23000c008869080c712f40b383b109ae132c4cd89af0dfe029c4d480af127a0d7403189a71d3631b2031c075073e018a74dc33702ce0ec40c2847a98db0ec40b384cb135e1bfc05380af127a135c4cd8b270822264c6df861f18da268a74ccbd1127936fe36d899298bb0f2c24089aa93e70b844d146bf82322682298c5311a021a6435f49bb8a8226a2264c3a30a8a31745e844c589921312453c3631ad521d624588ac90bf26ec4f9484f909e229c1628874906b209c41a82cb10bd209e16482c7104d23a6205840f16ad20a64148dbe90bb20a442e82c7104a0b24474485d905e1094419c8330596217245ac88f114a109445a4d3596f615525dac1e3176a34d274bc4130ad53a5608181268217042c749c5810829216616f88589d2333ac50b4e8f9d1e286c1c689a89d1f0e3c1c489a69833)))) (q (q (ReplayFast.packedGroup 6 0x15c27344b78746269c74785bb0a0a0ba4337449f93622674039809f07560ccc28f83fd00da24f21fec4810746015c1ad88111789041e01583491c460b741a2839d0762269c4d889ad00ea0ff44cd8199033a267428f8505020e0d9c1b189ab127a2694675848105d219bc5f44107832226640ce89ad135e127c49e8035020d127e4d789ad035a0d944cb848b096e398449043fd80ea0ec44d6834b073a016c1fe89af0a82127c49e81ad1256265a24fc4bf0be10ff61a5836706c626ac49e89a519d6120401b8d4483a314840c4802b003a12f424f85d904c608fc6e9857f03a6136c4cd8b8903a224f45c385bf135237ec5e789a5133212c41b183fd065517664d4818d893e12f4290802b004e007408085d913260434698833f0afa0cdc685819716ae22644ce899913362e2449e8e87031917661d1849f097a148401580590bb2266c0cc84cf09b234e44ce89af00e615042ee86630d3a19b429685030a0a269c1d58cdd07020f8c1c38e9d078d17660c48023020217640398075133a269c0c983ab133231ac49e8e870399176602c83a30312040431a861b03a209ac16c89a2850b016402d8285132505be02c85ef02de16fc2e185e901ee2e8c202800f0bb23a344d8416f82de01822f7c0590006001401a8ba313322e845ae84d7136217661d186348bab308c4d5458780b626740398b9088871a7c22144d585c22df2221c34b090e070c4d683a10d863a7c1e28545135e0e1c4d88477099610cc711840508d5070e4d2848703860d9c2ea893d136200dc2a28e8883870bd41a58487135e0dac2a48e9f079a0e8c1c389b11a8634a423b85870a06144c62c84431332267402381c305ba1354268819712362bb20e1c0470a92103c6d68df5032e15ac672823b0386266c0fc818f0c4917561a5848702ee0ecc10b83670996319c49e80b5134a37ec2e285c90c1219dc2dd807d189627cc0bf45bb934e3a3c1cf83c48b0f0ecc10b81a50b760d9c2658c67134a161c03d807d1cc6083c1cd8e8f0de116ee4d786ff0b76268c5d88c4a8b77152424382e1179a168671886328b0f05dc10b893d016a312c4f980648a630ecc28cc10118d6006437f8b89135d11c6203805b00ea0e8424381010baa177c6838b9f02861a7c71a8994888b101413dc43308d5019e033819b835a265c17a89a700ea0bb44d289a907363a3c1cf89ab090e0d341e287030b75019e1d881ad132e21dc1a08405082226ac4c980671336135c26789b1135e26a41d18059090e15041ac8bdf0795019e03389a9035a265c43b84bd07620d0420284111326066c4d18d2d1bee2674222899480cf26a41d883410822264c205840510ee12f408083a3073e26c44d384d100fa066c4d18c4b0bde098c16d80671bc1066e13585ee8203066c49e8101069626a404e89ab16b60d344d2419b820226a40b7c35b135504064d58101133626a40b783a1135a05cc4d18171132609ac0b3899702da336c1cf89a705ea0e8c4d8848718f62fc42f985870cee14fc1e683871a8611dc29a847105b905be4d4827b132e066c4d1816f02d605cc4c98cdb135a12144d5840701e617cc33b868d0d861684217419b9352066c28c827b132e04044cd805b0bb61824298899302e226b4242892b0a7e05fc2c3c09d05c208ac4cf45318202266c02d85190c6a186c13581d1002616d228cc101133601c44ca816902d605b44c989a3135a184c6c944e78c6a0b3e2e18dfa84f704044cd816302c205941678992833712f44d48101133602940cd893d035a265c13d836706ca26bc4d289ab097e121c4d884e7135204044cd805b0a32388c20285db0cc61a6433683c5070e11dc219847108d626b228cc9a90202266c02d8e8f162509ee4d48101133602941a183470ab20bb417b8405134e0e6c03a8ceb0206264c4a089a302d605cc4ca8449135a10d445b419b897a02944d58519134a319c4d7827b0006066a28cc0370335139e0398075133a269c289853c859f268c4ca8cdb04d60b3a160c53b13610a0e5bb8bd084f704044cd835f17a2170c6c5419b8202266c02d8b9300e226540b4816b1b7e268a0bac1f7070a0aac62a410786ba09ea080c175020e24f40808586820f041c0ba805702e226b402f85c3033638944ce806903f70e844d4419b820205d2083c175014200d401b8999134a06440eb81d50afe0a0c0838cd482eb07ec4c9893d033605d44c9427b8742383a0cdc99702ce26b40b08995033637f44d883a90bb1066e4cb8165134605844ca819b0332267416082ad03021e342d5878a82eb24f413d89b11bfa06440cc8999133a00d402f85bf0b8e17a42dc84e7134605d44e4853089cf05ac2738cdb01e509ee49e8b330a3209ec00180050b6909ee28c827300be003c3db427380ae2e4a0fdc587035a265c052812504ee09cc13d89a30c1e31bc6fe8ea5136226bc0fd899f0a860b842a987a48b0f029430781d48a6326bc326899e8a33098c04e81d51c4a076c0c8899d133201cc2c385310a3224f22c3c26303aa076c052860f02ea161a326c09d17910b3e03885b482eb05d44d882cf04c6135c0ed42cf927a0b3c4cc80350da2017c4ca85bf02da17a44d680f70c27101c4d542cf82ea39144d84175927a268c0ba899502da26b42cb8613133e150c1678bcd04c618c45af85c3179e2662309c93d02ea) (ReplayFast.packedGroup 6 0x268c5998650812f016c08389af0dfe031c318862d0c36324c0e68d47134e06244cc82f5008e00b2033c1ad132e088417186be802300440d6899700b6041c4d785490dfe0d6449589ad00ce01ac1b2809707460e7c4d889a71896070c4d18e2d0ce9025e02d8d648023016c08389af00ea025c00889a705ea0eac4d583591d3e19c45ef861b080a2f040e64107820e26c41b3819b1ad5041e4d483a30a4211844c983670a1e041c4cd81d900e601d4038899d134e26545938559080a12f46148d931aba268a0ecc36709b226a41d1846113260164273899f035a265c2ef869f0a42143c083899b06ce15142428c39070e07644d38b27088a11da0ecc9a908c2264c0d6899708e226aa083c3671352133c7528ccf1a22041c17c834715fa0762287c3671352139c4cf81ad132e26841718067135a1214413860b0b72332a273cc7d134a06b44cb89a906ce26ac243834d00ce122c3d744d980ce26b2230c9a90a1e2d2c23084e7133e31f44d281ad09b20d9c4d5848b069a1eba28ac3af18d5143e4d58367164e26a44d3836709ce267c63e89a5073633ac3d544e789b206b41b38067135a122c1d081ad132e04644d082e302fe180c37e86fb0cc513660d68997090e26aa266c99f0a920ecc1d589b1134e075c0c88199133231d44ce449f86ba150403085c90cee3172221c10717ad03de4d5835b07620e141a48405082223a44c98bd10b7e17a40ec826301ed0e1601581d684f32d744cc80351352015c02f85c303ae1f145ed8069133905be131827902de264a1bcc2ed1d3e0f2c4d78545114e26c213dc5c90b7e17a408085591c46101413d89ad0822264c6df89a3189e03da156c495097103d617688a6818f031c4c980f5055a266c13589a304c6040416c42ad81ea098c603428393520e844d641759b0e268a07cc28301e503d607a80c713260e7405b83ab134e01d42da40f5935205d407c89ad00ce24f40148175068226ac07a8b2f06b617145e840f9805205d41a184bd06820f9c20280c7132602dc1d080f900e230a44ca899b019a13620bac34b055a2cbc2e28e99055a17cc33b834b004206b41b28997135226944d584870b76110c4cf81750a621f6207ac0c7132602dc20280f4855b031c4c980b717450a1e34886c482eb031c4c980b7005200840808c6b135224f45d185b5165e01c400185c5132a018406680cf06960d7459689ae81fb0ec41d589ad086a269a063c02102020de40538175132e33a414389b1039e267c2a283a3055a268c07e899b018e265403884cd16cd05d614389b11666031c4ca84cd093e269c14389b106f203f44cd805b00e202dc01480270bb617742fc869d070a34b4299899d0a0605d2266c49f134e0a1c4d8837901fa266c063899500e2032401484bd097e388c1a189af166e319c1b389ad134a26a40cec19d12790e16063899500e20de407e899b00b6177c33b849f134e0a1c4d880c900520e1425e85271c460d0c59b834b135a1b0c4d4438581fa266c02d80c7132a01c408083790bba1a742ed85f9093e269c14389b1055a268c06580c9016e00a43628d2d04c6267416d82ab026610cc1c285030a2a14b42b589bb082626bc2668348893f0a1c4d883a702020ab44d180fd1336016c063899500e2032405b849f02122cdc16d89ad05562e1469b449f850e26c41d3810106f20ab44d180fd1336031c4ca80b700520d2425e84e7107226b2143c101055a268c06580c90052143c143856b05b2042424f428782020ab414389a28a1f0de406580c909a214f2273c05b00e21b142ed82630bf20b6c1558d36893f126c16e4287850e0b621bcc0fd1336127c4ce80c7132a032c1d883ab076626b422489a7136210d428283790fa5127e1d580c7132a01c41ce80fd1336016c2ed85f9076602dc01389a706f207dc1558d37093d0de64d3839d00e2016c2ef86690c6a170c2818ca106f210d424fc3b113590de61ce802900360de41bb82e9070e2694194834b06ca3a62156c4e70766139c06580c909a200a4273851f09ce031c4ca80fd133600a406480cb093e143c2fc82c3016e009c4d685b1134e34dc156899d09b614442b5841305b916c64ca8d0500b6140c28985b11339127e28f89ad074a269c16e849f1d2d147e20882dc8a1f139c063899501fa266c02d8071019603242ed81fb135a26a41cf89a70822134471144e79362143c07f80c7132a01c407e899b00b6147c2ef86690bba1a7401485d9135a139c25f89af1c460d144d38363135210d46b689a489cf165c710850309cd17660148c688a3f032406383a9074e26b44d38b371c45143e4d880fd1336016c06384bd0a1e15f42738b330a0612f44d8899500e217742ed869d0bf218242998597135a293405b80210202029c23e847b086611fc0c28133132e0b1c0bf44e7818e0b0c07e899b0192009c273450f897a26c406382c301fa266c06580c9004e15ac24d84e789b626745998d2c89b70aec0fb40fd81fa301a26cc4d309b215aa24fc3af0a1e341213dc34b09020e8433b869f078a0e1c13d84768583156449e835b09020e8416089af06c626946fd85bf0b921a5433b846b17d210cc1c3847685832f441d583a10b9219dc1e5853f0a820b020cec0570742139a083c10711d226b40ce89ab136206644ce8073074600ac00e849f068638341b389a5127a)) (q (ReplayFast.packedGroup 6 0x264c008893d00ae2e4c00280350b6a26641318b5e8203018c4c98011127a040403980710006003c4ce899500be0ad42df85e917062e8a04bc0c700c6264c008893d0c3e098c04b807300e231b204bc9a9002224f402b8663012d031e008893d00c6264c4d180c70db6266a063c0c7002224f4082803516be2662082c011127a015c5c980c700c6264c4d18105133609ac37141058c42031e082899b02de066c4d280c700e626740cc8075134e384c4cc800f04c6018c4c98011127a2e8c5bb8bce833705bc007800304c6018c4c98011127a26a41a887b700c105be0318993002224f413185ae820b018c4c989a300221b6c49e4099890a11b2031c067013202cc4cb8063082226a44d58487002224f41ad88c3020a1f6c19b87ae820b26a403189ab082226b40d68405002224f402b84bd0582340c4d340fd89622e7204cc9ab002224f404c835b135102660318411135a26ac008893d133e02644cd86d70ce226a41d08481078a0f2c1bc8e9f19d615144d289af134e26c46fd84cb04f502660318105081a104c69c4063935226ac0638101021a018c1318067013e004449e835b0132267c059812b02de09f413a899b087212f4143409981fa26c4008893d13560d6c0638101021a018c033809f042e02d40c28bd10b9219dc04c8e9f06f226bc4d284cb1c4616ea07ec9ab033603f44cf419b802224f44d5835b018e04040868067013e026c05989970256121c13e8275051610e463785bf03a200b4017806081fb004449e835b0202019c04f8217016a06142648099890211ec4d640978b7e1752033c9a90386004449e810100ce267403d8097134a00dc1a880991c1d025e033899d00f6070c008893d00ae040417680970c6a026603a819b134d025e033899d00f6040405381d90c360eac4d38075012e0d1425e81c4812f004449e80570386025c4cd83ab134e01d42eb85f700ce267408084050132268c16c82d704c60aac15a81cb132a004c07e81328133004449e805703860eac4d380750bbe1a7c1d889ad13520ecc4d885971a0226aa033c9a90386019c04b899b002224f402b810100e6063c6968d090c6a12f4314869d0b8637ec4d282ed03b2156469f89a7136214142a2809903ce14bc1638b7513450766008893d03a70d2c36b41c58386025c4cd8011127a015c0e241c3935207ec4d680971336004449e81c31b7e268c1d1839f1362269c03e8c4a8387031c0808063021a1044141419d887a04f204bc9a900ce085c0808097135e1bfc05384cd002224f44d7835d00ce152410b84d7066a06362a987b2812f133c22184cf02020ecc6934067802224f44cf8067135e025c4cd84cf04f1025e0c68999033a26744cf809717362e1c0d6c5bf135200442ea893c833b26a44cf8067135e004449e810117da0bec6ba83ab0a7e26944d3803706a230620c6c99f012e185c0088bcf1279025e4d48067135e2f244d884bd012e15644d383a7002224f4080818d17da089411583b1040a14fc4d68999006a3a0c4d5418d80ce26bc5e489b1097a025c2ac89a700ea004449e899d031a26941768877135a146c1fe89aa831b14141d3803706a23a3c17482af1cfa128c61840978696019c4d78bc913620d8c4d489a5031a04045f68011127a00dc4d4809713360e8c2c38060831b0ec41d589ad134e01d41b189a500220672083c6150b8d025e25e810680cf004449e8067097a025c0d64107802209e449e409780ce1bfc08084bf17e626c2033c011127a0404033899b012e2fb44ce8b9b170e16fc5e880110c2224f2033c10700ce26c437f8101014e0e7406383b1067626a44d681c3005e2ca40e9818c8387004449e849f1351041e008893d020e06b613c899a820f040404b8bed133a2e6c5c385bf002224f416680111d31025e00885f11279019e37f810117e500460e1801100ce266404b81d91335025e08389af012e26c4298899f038626a42a48067133206b44cb82210cea16e45e689a30ce2186c0c58cfd0395019e0088107135e025c4d88531133e070c4d4854907662d744cd805b044219d42dc8067132601ac2ac8347134e10141cf8bde8443004408389af012e26c4298899f038626a42a483b3044201ac1a14011820e26bc04b89b10a62267c4d485490dfe031c25e84d71336004431886370c3619dc0e6818903162664023802d04430bb417a89a5134e0d3c70d4011812e26c4298899f020e26bc26b899b135215240d6899700ce264c4d584870021070e04b89b10766041c4d786ff0202029a04bc107135e025c25e84bf1336070c5ae89988387041c4d78097097e266c25e81c303b33a840eb41c3820e26bc04b84bd135212fc4cd87c5133a1bfc0d68997020233341a58365134a26ac24384b703370eac05340978a42025c08389af135215040cd899f020e070c2a687e483870eac4d389a9013e041c4d7833518262d6c730839b19d61d243dd419b812e0eac4d38075035a265c1d889ad1352121408389af0a820e7404f8521042e154c3f286e9066a30e45ad8cea812f041c4d786ff0202066c04b899b0c1e06b44cb81c313460b844d483a3020e26bc2a182170a4226a42a986eb0dd202620e1c107135e150c10b8521035a265c0ea89a90aa609dc14283a313421bac1718098833731ac4cf4097820e26bc0d689970a32267c2a18097179a) (q (ReplayFast.packedGroup 6 0xe8404c473988de39aa269c4f909a51bc624b86f08a2b0a0428a42b5856a30fa39bc05917bd019e03d80668e5b13dc11f472595d6394a371caeb1181107e3718425083e1cda1ffcaf7157e151458042f38ad60bcc1ff8df08417082c66147238252087409580bf025100265628ac31592295400489d28e4316ec0da823b01b6097a11dc567047208ec38ecd1919551c6e44382c510d11c0e57a87a88dbf1b7c10642118156084237ec59f119d1bc618a84b28da3124c1768ddc89c3138436887da8d73371435c46eb93de298c0a38a768dd314dc69e46e38e7a1ce236fcda30421143e04f850e87d30fa422445d58dfe13742ea46d1884a1f1a0dfc02b003e06fa0d0c1a10a351b2604e8bc28d8b14d42a646bf9cf2048a35cc7c1083e1f0a168c2d1014d0a4e74682928d6f230c2aa413f818204fa150c11f06d506be11a8d1d054206bc12c467b87ca19ea356c3d3086e08c22f1c5e310f911a62cc8bbc88cb119c23284691195178e2cc85a510fd0a1e2f1882b0bc60a1c42a45e38bc60b1440e883e8a131a8c35c85088d3b052436045718ae21a741c5838913a91a76567838f13ad0cd619a869b928e0e241c789448ae3276456b838d15a1083e115820e8abb04f413b81c3012d0ab61e88571091a157204ac0951a2e01341564699918e1d6446e40eb830e241a06fc0eb01bd0cd619a89428d2302f421981308ab7156c126467581c2354a280c50109fa19be2bb858c84cf099c1328a2c8c17182c55246698ad60adc71d466789f2162a269c55f193d0ea6022806c85af0b5c0a4814713fd0b5e0088145138d09fe03c8d9883230e8c1d483a7160503de023819101ee01b40ea809b013e2d741c284d304fe0bb4432862d068109fe2bf809b038208d4637846081ef0e140c881d704fe0d940c880470382036c07b80a1172d03de023827f03220d940e080db172e09fc08f819106ca070412a8cad16be0b5c07b46518d5a130a13fc19104fe075a291c4f909ee22c2146c52511f909fe0c881d50a4606441b2838503822e3c13f80ef0519021e1cf838b078a2ee4043464f8596218a316cafd14d5148e023852300d613cc5fb88b08a470d940c8852284ff0d940c8838504fe044408c8b5d0a47070412d823503a909fe0c8827f03ad0cc629187ec84ff0e141b28191038209fc14681d484ff06441b283850382011c5c78b5f04fe096c6c1811b0662386403c807700fa1bfc1cd82fb1372289c3168a24851b15fc146464d81ba100a146c23505420a3231bc0291b1118ce0a18d8887d715ac1f4c3eb07d200b214dc7110e2e0a6c38941c1808e07042498aec85f726cc17d89b5071e2912318c3b508f918be1d18545079518b60a386de81ef2d7408880f68c53239c73c84b88c4b0e646464621806a0ebc64c461b830a02d210dc2e10435185e1d78e00870b3a9426783848c2b01c43314613880e38f22d0c16b056621b2298c5a10a621c92308c46508c6233a307c877163d0b8e1718ba88c1709a451e439187221dba238c3a317c105060af8451028111b6238846c8b7713dc2dd8dcd1a3117ee1d78d3c8bf3137c24689c48be32d2445045ef85da21da2f1c81d10cd17760578bfc8bb7176409145bb8b7612ca2ecc029003e03b22eac2230aa916ee64e81b7097516d66e68de88b0f161c30345b190021c6c06a882081fb015407e45a18a621c8a10dc5a10435161e5d08e3c8a6314c42c3872c8b5f2cfc73c458785961c72299c803100914c616382c50e4114be14a8c148a5b20d442745158192087206ec0dd01ce00b2142c037050914360398666838f0e240e3420984121432214c07d0a2907ee012842882b305640fd422182a208820a0c169028110a600c842888cf232446a846711a1147e5f985168a3306f40e081930421143e052818689cf02ac64644d980a22d4a0cec3a5071212146b6888117d1055e0b680c102ae067226bc513167113362af856703b1132660d836a89570c2c2558b40896f13dc2aa44ab9a2619f224fce371bdd11c623889310a5624d2238c5250a4e24ba236c9331276148c49c4461854238640728b54888b03241234319863232aa221cddf0aa910f60398b8c8873395c637441384b20ff62b1858c82df12340b743fb846a29ca1bcc03d061a38a4042433b981e0aa2120c45108ae270211fc567048208fc6f4433592ee0e2c4ba42fb936628fa17cc2f90f761eb417c83050f610be66bd87ac859b02ac04942c181aa0fea157c4f7192d0a2e27b84b4850f0b14165887e850b0d54141c62f188909ee6158b73183909e605d85e283c70e9467340f1831e03c40f14277818204f2110c0c102c204f20fdc0ab03cf012c04741d998de0d120e8c91b0ad5071641188308387009c00d81be835b07ac109419b89ea32dc02a8c58833311dc50041759236097a0b7c30b094d041653f84aa820301f41d68cf681ef15fc14640c7931a26442cb89708167179406c406783da346462c406382e611ea01ac1eb0a3900261d0838b086a04c42fd85f90cd217441b98009010900460318067002224f401a80f7016633a41d080c7135a266c6df81748167004405980b500cd02ce0318067002202cc09140f7806a018c4c98011127a098c07b861f133503de4d480c7802224f41d083a3135a26c426b80f6812f08dc12f4035818e025c4cd810100c6) (ReplayFast.packedGroup 6 0x21c5848b0b130a10ec7394441806200e44aa429d887e230c22b8bad0a96112c22a848b06d60ecc23b8121023609fc7358591168e029c2ea829d141a2b7c52c8add15b227746048ad4887f122c25b8555164a13c41d987f90a7910ee1d083a5160910960198e72883f111c70b40d18aca159c0684267946e099c30543838a820f1a1c0c6050bee181c5d080bd1c7a04c42028321886611ca13ec6fd10f108ee0db872483630bf46af837e832f152c1028e04831f039427b84e90ab1039603e8d9b01ca0e0c1bf809f014a209a072c55508820392085c1b7036200b2078c50500c1039607884b501e2039207dc41f0de503c66cd8565092a37943d940e58a9a366c1d783810d8a2d742268cb90a0610fc18d843b096601546f18cf300fa03940fc85b5036a088c07d80f11836042c349833b053228c45648ab115222b1402c83a1031d03c660d810b0d260cec3e187b7053203c442e842510a622d2078ca5715322acc0788a3481cb15346cd83af07021b142268cb9087e114418d84b300aa01f41128b4716f602c40cb8027191e074411d827d01ca315a13ec0bf04b609f41538582832f015403e8b11005a39e40cb86bf0dda043419d812a8637153469483af0966112c69e41f5832a11120f8c533101d072e27a849e8317062c36981ca839b062c36981cc838715dc275858a837f01540278aae833704dc0f9404d83ea13dc27880df033606fc0268dab00f6070c30d855118921ce416e41c3838606fc0c9807b03e233ca0faccf10aaa15345a1823703ea34ec35b840b081e15aa0fac6e11a75066e0c9855d1add01360c9819b1ae60c6c02684550736135c36688ac83e308dc2308b7b0f5d037e22e80de83370c6424a81f081bf066c06f845709f622b206fc0df1ae6011c02a836b0335037e22b819b09ee216c62c819300f6037c1908cf303ea154a06fc85b033613dc03d819318b20c4c02a8cc50a9a14dc2aa820b19f6057c06f81ba90d32f9c488419b833620f2433c40b1659218e69f854c90b704dc6b7419b90b613d4678845d1be6116c62c819b064e2d3c5ac485b837a2d3c6784855899633d2427c39f07122fa2418c45b08b232323f7c2b319b11f6604e822a8f231dc43c847b98b561ea23dac5a90fdd1e4e22587d90916088453e47598f26167c3da475390621e7a386cd7f080502063a980810f711bb62bd88ac83c30784386429d853a1bb221ec34719ea1d620c7c18f0879212e65e88ac908f23343e442d785ae293c16b89bf13ed211624c81b10971084610886de8487065c121451196f62f9c23e41f583e614440fa8a88907f133444884b28a3f0eac28f462d896612d402a862c907325646a68d96906b25646c78916906720cc3d2c7ef0b3e1e92419c59b0b521ea2418c79706121e4a307c4a10c1d090e68586f683d307a4121482f9afa239a416c0a50a7920ae024832a904f31242a6482589b2208e0158d9c903f207c6d8482183d60ae240fc1ed0dc520763298b78902308dc0f58ca3100a39b4014813c82d7112c0b58d670ace007c40247cf8f9e2aba333c30b07f105ae6b38ca3192a006c0b5830e89a7134c3334805806a18841bf46e7949611ea30dc06b0c351b8640988c2853b1b9c14e86e08f9f012c3e7464d87b61932374c4950a3a1ba470247d1855e1f42401c0c50c510c8619083131b6110de06a84371c3920065df8c2c8afb15f449447f983020614624458381fe160a3f6c12b024e058c08647e5899611dc65047cf83ee1bda3accbe70aa11d5e47680810ff11d064f18af1156a2b9c4718ce315d1083e03d80770136083a23ac09d08e9142638b87bd01021d5a072c0db01ca00b2254c5090951157611b8b0f0fca1572105c04d041513b627687588e3b06cc38e473f8d721f7474587ce8e3b327438e46f38e821cec20b873e8d331bcc34c42f3937a270c008425384a60bca3e1c7c3104a20ca3f2c1f11cd91f6e2288cd88fb3292c0ab8db28fa72ce415cc2b91cda0b623e8c559182e145a146c28d11f11f0667a854c834315640d0802b0f810b2648c8906858f0b1c16582c910ad0b1e40f82c7105900265188a55017a00223e3c3e51b691f0e43888a5058a212a3e0c4a1126d07160e2884683eb144c0fa41c5838a0b2c411885a8f7722a42cf893281d7027c05280ea8e47059439146f79c9a0832379c6f30dee24223dbc845105e0b1c16488208def0c1418488f48de70c1c18488ec83c31bcc0f086f68f6711246de8d048f630d1443b8e14834334fc2ac81a08f5f04f46d947ad9cba18b2135ca33158a09ac54b47ab891611bc1874357984a0d3e1ab834f06be0d4c1ac89768cf7249c33d802c8f1b156469f8ca08eab3a3c7488a1486af0d3c1ab8355069a262a1abc97d06b62bea1a7c75506ae0d3c1a8898e86af261c1ab8b0c8eeb2c9c67a8ca08357007c1a24107820e06aa3accb27099632823aacaff15ee0d744bc446988d2370a3a8c351152d09a63a882691c0628d2134c26904ca28ea3a8ca2b1545119e1028b3888cb1194233861111b51416019803100210c8e4b189910a0a260a18ac96112fe14144ba417582ea26dc0da8cb504b2039418a425f80f601dc1094175836a097c0ba8567120905d60da89b704be05d42b383228e9b01ec73b47499a5e31f410a4721936e1c8218ac31512351cf648d82588133))))) (q (q (q (ReplayFast.packedGroup 6 0xe1c1c5827e84bf088c54b809d1ab202141e28a05073e097a130c18d12be2a64018822300c2172433b85c10b9a2a5c2438003013a0e3c617884f1ab20982109c2131409063654c800304462a5c04e80a9015e27345328487031a2a4c1c782cd0286052c0a38a0514a6084c13b82db952a10cc1cf881d1ad90b3605489cd152e06345498a99015e310c532418d81622a340018223152e027c176836510ee0d04433840b153a13442a4818c853b09dc529427f9c722a52133c3a30705000e54b8a9b0006096e2408a98849f088c54b8a9d1c5e152467041cf821e28a2001ca9715360e8400689cd015202b454681cf12be2a5c11180570ce219b42e18c65000601820e7c223152e0f2c3178e9f0a7e2a7c54e84cb1d45003654b8a9b0742088c037800d1452016433185df0cda1a7c1e2838707162a5423b843308d6101c54c400d952e2a6c1d08223013e026c0068a65015e073c4af8a8d006201846a285c9071e19dc549862f1d3e2a7c07a8a9c801b01bc54b8a9b0742088c127840504b6194c6328057000200344af80b1151a099c54a838b010e0dd40fc820103fa140c53d8b391515099e02b895f00d62c9a12dc223152e16fc33683c5071e0e2c5498a95164e0d94717895e849f2a6c0378a970742088c12d86630ff619b421983c5070e0e2c127425b82ee088c02b895f00d6122c3824223952e027c1a58a9906b60d341ac895f15262a7405880a9015e0bb407a8a8d139a29941a08a9f0a8a121c20282671536088c596825b081a01645144267952e2a641ad895f01622a341ac8a9d069a2a4c07a8a9f07460d2c04f82ed068210140578a65090e02a44e6806f0a8a02746088a2900b230e41128c1f07160986502825f84262a52111ca9715320d34549835b12be0124176809b10ca37840578a65090e122c11187c31521096e54b83a100de30e43fd8387071610cc127c477152908960a58b7f175d088e04e809b1bc2219416d42138286051c52980c11ac108466868d5503f207f453d84d7151508265fa8a90837b0a5c3b041ad908a373427c8de6801329a4004414f9b5220f2097c48b053a162c607857719e9035606a8759025e01fc245814f0a962d1c1b583b305da122c22b845509ce230c2298e6b0e422fb47428212829f25642aa84fb1b2d04be4ac807f08ae115424580af023605ac0a780f7008e048408a8b5504b6354c73585690ac608e416a8b45025e155411283b3014e175413386f4825f152c27b8c211cce04bc108414f891606b403f40d580fe114c22a848b0696053c06a816b8bba06b206ac34b064a05ac06a41ad82360484130414f8696053c6c0822301ea0d2c13f414f8696256424585dd0412365a06ac34b01aa0c941a7412f8ff207da078c237057103561a5842480ff2564078845708a611542458521025e069403f85dd041206b426e84f50a962c940de821103be053c39784a9087603543fc88c481ab03543fc873084132d2460b816a829f122c078812f00fe115c2298455029e06b427a854b064a35f441181bd0422239c10486170ea906b65a483e4829f122c078812f0bba01fc5a48455029e305c0b58cb1117505ae14e834e829f128c5a488231a7d01fe09781a501e2115c2298455091601fc2518699101a053c384873511da36e43fc88f8829f2034229845501e201fc2518699025e069422b82cd029e05ac3338557103612b20b5c8c702d61aac320824f107208bc421416b99da17e448685351215053e33e86810d4e1904197407f901a114c09781a501e2112c22b845502d6097c03f888d01aa1cd4182873280ff097c17f812f034a03c4225845708a611542458177035a1cec46388ed108e094431f85ff029e01fc3ab81b70bba0d5c6b584770bb21d520d6c45508a6112c078825f07f20bfc6e5812f07ee23840d686bd08aa22f4383848b0ff2239428388ea87ef1154229844b01e2097c1fc82ff1b9604bc2458521060a1c2447b81ad0d021ac41fb83530ff223e447e84910ada13021fcc90311de0c14469425f8896097c44b859f123d097e229812f08ae097c166cda11119097e0d686811baa1f220d6c1a50c8220d4128416b8d321d1448e890907a603541fc86810c82093c41c822f109904be078844b08ae114c22a848b02ee148412f82cd0d3206b43a288f5102a247448483d301aa17f41fc8d2500fe19f434087fd04261aec30081df025e142c439816b125906b616681ad0ed910ee3fc8808835b122c22a845308ae03c412f82cd0d32112c0bb8521106a06b2212c4cb09fd06b63de87c90e2e1f5406a86ad07a617f4333878f00fe142433e81ad04261aec6ff87ea859b03c45a482cd07cb303c3e042cd81e2122c14ec8551ad630542bc83e51c81097e6c080f1182e03c412f827f8972125c6b5425f9b02088e60b84ba81e303c424581850446089407a85548447122c22b845501e2139c735827f04be08541d9822281e3122c735845708aa09fc225818512b20ecc078825f014d03c623b818506960b34112855509f60d9c41a88850ae204743aa8835066a15c408b82a901e20bec13185bf017217a45d1427f8896115414e85fb1cd6122c14e843f1186115c229847f175a152c5a381f9069614fc1d9836504fe029c2ea802111ce10ec00889e913da27c44a4839f084910ee220843b1442298434e898a8877) (ReplayFast.packedGroup 6 0xadc5458073001a257c057803114c9003654b800115360e840c64007952e000454d825b000e2734000800c80770e3c3478c2e8063000454d8a97090a0032003ca9700022a6c0558a65090a02a40be86070b860a02000c00304462a5c018820114ca0004549800712be37e401b85bf0b8217142fa85cd0c12020c529803b185e05ec0be89cd08fe02b423a8a8d08660b840988a91017a08d201dc031102601944e6820114ca020c5298145140a012c00180c300022a4c003822312be37e42df865300762a5c04d84331ada2a5417a891b089a39fa041c0011526088c003895f1bf216fc329803b00062a5c04e80cd027a362407c406580022a4c1118201000e257c6fc85bf0ca600ec5328003152e02740a3821314a62a54066813d086635b2003c03b04022994001809d0152273400381470296294c50280cd18fe04f4022844d01d9001e0008a93152e02a44e6803b000600c461785cb0bea001c28a85a1102628a43488a52800f02c401d8201044601ac003403b80022a4c1008a6504462a5c0a1803b00ca294c0a180011526000c018820114ca088c54b895f1bf200dc63085bf0b8a05ec4e685f50c1202b40be8a8d08fe0b8423a8a910866145409880bd145101960a180011526000c2b385630ad2088c54b806512be015c6fc8c610b862734044808b0cd234cc5458a95073e01a2032c14300022a4c1008a6504462a5c01dc0b101522a344e6838f185e17442e986090cee1b3c54f8241041100060008a98800f2a34532872715210006095895f015227340588a8d000608045328223152e0274243803b0286051c1098a53152a0194436839f010e0aac15b8001000e205c545403b8256257c04182ed0075020e54b820114ca30ac30285cd090e04ac4af80a9139a02c45468083010a06541c582ef152908d628a8a28807702a44e680030ac615a404d803b007229ec50280c31be904ae100805d025604a2109c14b042508966f58a5282570174100812b000600c404e80c9021a08d41008a65153208940a18e79089a204a112cc35152d08061128a930136027c67c8a8d013a32444e680af12be000c2b1856904462a5c71785bf0c46093c1c3838b152a0bbc20f8de514a6140c0ca86c1029228140618053005a13640cf8a7b19a22a2a0cac003013607e410081fd14f62a2c0ca80551bc207ba112c09b013e33e4546809d19222734057895f0006158c2b48223152e0e3c1128a5318c234340a481f90402281453d80c300a2136461082e709463542112c09d013e32444e68a97071e026c67c8a8d015e257c11180651a1903e6219822480cb000c2b385630ad207e40fe82b28063000c54b840500622a4c032895f1bf616fc2e285c90bd2194c304867708222a645148e3d14a62ebc0668a0501f2299412fc2210866111c112cd6d152903e6243817d109e050c6c48a9480cb00c454984050006088c54b809d016202a40578a8d139a2994037838f08222a64514848700b208942388a05153e011403285cf0ba22e8434486091c7a10ac0be8a5307da050c63f8d9080cb000c2b18a97185e31e40a1814703f207f45298a8b056a35c2018c405152e01941d1839f153e2a5407a8411153228a412f828900622a4417680030446026c02483651bc20a1a018ca9d0006159c2b1856904462a5c04f809d0136257c1478a65192233e44e68a8d0062152407c8bd5017a07e40fe8a53056719a4545428f92be2a5c24382810b7e17142f4860917ba38f40be80b70c66294a140c95f04462f4212fca97082228a454c840504460a3c4af825f050229942f984870d1a071e4ac842e80cb2a6403281c7051f000c04d804905da37844328b60838f0194001895f051e071c514428f952e097c5328487050217cc5d086770c0e30146bb4281880a0a04001425f880a000c111809f013a32444e68e2f0b7e17a412f8a29050338f452982b31715097e00181c78502309a032ca9100ca273412f8a65015e071c4af425f95222a6412f895f01622a341708065139a088c54b848700de2df437d861b0df1097e03289cd038f01bc0c6c22300ae00c45b24065952e02a405680ab12be2a3453282e100ca2a62001ca970006071c4e6825f15260a3c166818c85e30b8471842cd87460e7c54f8a950816103c1ca8d2a831b0a3c0e389cd04be2a4c0278a99031a257c0558a65152e121c0568a8d0006088c16680611ce6172429f85450a9219dc54f8a9d078a30f41c382f109890b36002828f080a06344af80030446104407c8a28851f097c549818d12be071c4e68a97015a2a340018223013e0bb46348341097a0d8c54e854917a2171c35a895909c9097e54c818d12be071c4e680ab14ca2a5c24380ad151a000c11182ff1bf217142e486090cee18bc4278a9f152a0bd40bf82e11522309c1478b2718d2132c1b541c7859a2a4c130809b013e000c12f8a6519f22a340c6895f1532088c54b8e2f1a1a16fc2e481f9040207f4329867714f62a2c5e58b39153e140c28981c715290b36130809b013e000c12f8a6519f22a340c6895f049f2a641118a971c5e34342e481f9040207f433b8a7b15162f2c02a8d7316722a7c2588513049e09fe1cf8a9484c3000c54b838b152a0e3c3808a9284bf06344af80311532000c1118a97090e01842e085c50b92173430486771cb6294c1308a9304be)) (q (ReplayFast.packedGroup 6 0x257c54b8e2f0b7e17a471e840518e2314c54f40e3817e28a40608a53016e2a64002847f010603cc5d08b2f0c0e171472d8a650236257c717835b152d0336055800508fe02646fd8bd917d102b61c3839504fe0f12055c4570009022654b895f00f30d6c54c403b82ca04a2002ca97153202ac2438a65021e00ec5498079000a1bfc05e4005945201e454b803b152602ac54c848714ca02b40028a9b0762022420288d8815b0d2c1d1839f076e0eec0038a9f152a2a341b2895f17a217042e385cd0b72084410f85ed139902ae01d8a9300f20d8c2c889590fb902260008df70112294a04dc387072a2a541cf8c36800b2a6454b809b02860014514811112be02ac61a8a648157073c002c09b02862a5c1d08a99090201e41a58407019a257c05585e9015a03cc53280050505033601d8a9306ca01e204dca9707422a642408079013629940878a29015a0194055c34b015502f61b18a9c815b101c2f486950c2611ac5298433044102ae2df8bd0813700ec5498079013605dc1b2812881372a5c1d08a99090200ec549807906960004088895f00ae39ec1e28387191a27340378e811c5d018e1158a8c80772a6454b80790696018c54d84810742026c532803b145204444af8dfb050a17240a1867701322fa201dc3a10902101c01d8a53017a184c5dd85f3028619dc04c83c4807700ec04c8737078900ee0a181550076273204dca9700c62a6c1d08a990902043c51484070136294c110843308d6046c34b82cf12bd026e0318a9b15322a5c0878a290c262cbc2e28dfb00cb046c4af406380c6299408d806314ca043c5148a9712be37ec2df85e90ca6097c5298e3d080a02aa031c063145205c41d88c5a80c72a5c54c848700f20d2c056809900c6294c060816d1b120b6c09e4063952e02b404c80790136257c54c84870696019403184051c7a17cc33b868d06ce0cdc1e6842f09c22a72031c0cd152e2a642438e5b139a04b40bf80ad013201e404d895f01de0d2c03280630ce20f141d1839f06ce2a7c54a8d791c461ae414480e309e62122031c0ad019a2a5c54c84871cb62734096817f0136257c03c8ba118060ec41b3806301c72a7417f8a91058a0b845468bad174e29ec25d82bd094a21ba066ca97015a026403c809b12be2a64243834b0c1a19dc1e283cd07460e7c29f8367153e2a5454e8549151a1f6421440ad952e2a640a18c2b0c0a173461789cd02aa0e04529409b81de05dc73a409980020e1c1c781e7139901e603c8a931532026c4af835508d201e454980010132305454b83a9015711cc219895f1bf616fc3298d6d152a0eb446c891908f5026654d8c15153201e454980ab01322992055c11b021e257c5148355080e09f204cc07915262c9c54a809912be0d542328433033a2a5a04cc079152604445148a97080e0d3413e408b98562a5a03cc05300ca1b541768327070e01e452980990116009c05b80c3017e28a40558493124e03142bb8421153102ae1768559068a0d0c43b8c170f1a2a54202839d153638f421a85eb0bee19940998377055607dc520408b8116014c36a82ed1cf2246c58882588117014c17683270daa008c03d80210dfe393c6a08a8b1cf22a742758175195a25640f040798002019402986d505da01e40608c9d0112022c04c862919022c44595409980ca014c176845d064d022e5ad8128811305446c64083880a101c1a083b11535019620080ab12be2a5c54c8065011628a404c83ed152611346fd85bf0bd2020c243808714ca101404440839bf6172433b85c50d1610ac4278405010502ae032809b80020ea204cc001069a0d6c549895f00a601b2045ca99152e022c1ad811112bd022e54c8a9700ca026c54d848101c6044404c895f01162c9a04dc44d1661026654a8a9b089a23445db8e1081172a6454b835b07da10142088a9b090210ac08786850d12299434a86070132167c0bf40899c7a08845294087890e12045328a9b07622c72032c08708b20d2c54b83ed00020d9c1b1895f1526113422d80371bf611dc0f385c1152a15c432c8064810f16440718a99152e10041b5844d023629942438459190611dc2b8895911e1020e5938a9480e737ec1c482e91a961702032c2e9061900c65928824801b39c4042400787460e8454f8b3b1535000e1c78378800300c44e680a912be015c0568a8d00022a6c0068a65152e121400383a10006088c04e8073151601940fc8bd1043616fc54887ef0c2a294a039c05707421b5c034406580622734054895f00ae02b45468001153600345328a97090a0e8400185670ac615a40cf81ef0cd20ac45298a9100e21352018c001153600345328a97090a0e841118261078a19cc304817d006228140068a65000e02740a18147053900c654b80011536003453284850742088c01c814b00762a4c018868f010900c60038a97013e0e1c1c58d3d1529003604e809f1922273403780af001a257a003c003000e00c45298065139a0524502814714ca0004225844d0ac6043c54c8e150b1a1cfa032c001000615a4018844f089a112452980070286026c0558a65028a2814061804b191239fc12a8237123608e41be87ce8063001c0a18a9700022a6c1d08003013a03342d0813b15220adc5458031139a02a405680ab12be2a34532850d090a0bc2018c003000e050c066809d0276) (q (ReplayFast.packedGroup 6 0xd3424083f300c610ac2188405080e16140038a2901f604540a28a6480c7001450280bb0d0e1a145b885e9183a382c0a28062801b014c54d836d0019018e0428a2880a7014c00183971399014e0028a050e022a4c1d6800f14a6000c4e68a990002014c00f804306fe257c21983551bd6040453240538e022a4c00189cd0002023c0a1805302b62992029c005140a2a640078a53017609ec54b400f80fa00040078a9b075a00e60b680a6801f2a5c00189cd15320db40028a050902014c031815314ca05f4303860d174219dc7058a2902d2003c54980990d8600e403e8001014d003e240817d0c0e17943018005140a3074005800f18c9018e00189cd06da00341cb8c8280a7000c4e6836d152e003454c848107420014502814319060e1c1ca8a9307e60d341e286710d1225642184003800a2814001806314c9000e1b6806f001a2a6c4af8a99000a014c529800302863824093405385ea0014502814904f2014c04c8a9280df0eac54c8005140a2a5c001814914a6058408a8a2900de2a6c699844708aa11e2037c3a1080e01ba034c005140a018e0a58002801b2a6454a8005140a257c0198057152e0d6c24083a100c239cc2df85c50b921a2c33b83c5070e00e40068a9307e610ac2028477089a001c385866280732a541d78062801b2a6454b848112be0d6c1d08005140a00cc03085c90cee0f141c385c50d1639cc29f8d3d086602fc4af8a99152e0d6c0028a05006601842df85e91c1628a400685c90cee12041d08065017900360028a0502c605a41128a64800702cc04480b312be000c0068055000a281406680bb14a6002c05b8a970072317c71783870716170c54a82ef1a2a107c0c98a9b15160e84034400d8006005400680ab12be022436040cd800a281401c8003013202cc4af8e2f0b822dc406b82490d8207e400680ab00aa033454681fd178e2a2a066c001045102ae0fc8001045202aa05fc87b164e0f0420281c68167005400140ad85de356c23b4085822a299200ac0011d35000e54b8a9300060d3454c4003952e2a4c0028a05153230bc2e785e507e6307400a8002801b2a5c0028a0500722a640068a93069a0fcc61780030b9e0054059400d953214fc54b8005140a00e400082ed015a2a541c5839f010a00342e9834b06b60d6433b895f153a0f240248bf7090221dc54d40ad85da2a6429f8a97000a281401c8099015a2a6c24083a1001a39cc1c3895f08ee01241b28d5a815b0264176800100a63a6c4af4053800a281401c8e2f18be0e1c23b841f0866014c52940ab92be29ec44a8a8c81330d2c0008b5b011101be0378005140a02e45cf4053800a28140a480bb0b7e17d409840078002001c74d8a97000e0bb40298b27152a020c4af8005140a00cc23f809916360a443384099800e2a5c17680531bb6018e54f80010a7e15140314083870e0e2c193804f139901c6176805306820ec41ce8b27152a2a5c4af8005140a00cc23f80011532122c1ad80610b9219dc1e283870716060c64689cc80a72a5c4af8005140a00cc23f800106960d8c0308a9d0b7e17142e486ff0bd2182433b80531702019637f8001079615045f98a9e80a72a6423f8005140a014c54d848b1c16058c5144053800a28140b3816d14ca294c0a2817c808337ec5ec884e800f00145028a93152e000454c8007145202e40208a65091609ec0a58145139a294c0b68c84808306040028007024e01040038a2915262a5c54c834d000a28141f988bf080e03e2020c183000e28a45498a971532001450283f306ce2a742c889591202101c54d83b10082151c48740418e7611542ea8c830eae2732003c007022a2a4c54b847f0002257c6fd85c90cee213c54a807d07563002003c457091629945498a99000a28141f9871502e200145028001029605144e68c8514a5001600080050156014c5498041145202fc54b809908a604444af8007019a27341d0839f00ee375c73f8a9b152a043c20882f5035e0b22020ca970082257c03280c114a6014c54980cd1bf60e8c2df8a9f0bd231c42028e3c8083019404180c114a600140298029004e2a4c54c80ab0236036c54b848b013202b41b38a9d00e231c46348a9f097a07042a0826714f619c402084a51742196c35083111c7a106c271407180ca000400280ab023629940608a5308fe101403880f2815b000400280ab0052038c079408380a62a4c54c834d152d01960298a9315320004032834b06aa0ea44af40658106294c0328a6500a62a4c055800508fe000454b8099015a273401e814718810196002806501f3122454d40658106294c54c8613165e171403280ab000a000471780f3939a02b622a81e68107014c5498083153602b408d895f152e0e8406640ad8106122c002408380b2014c54980ab02da362413b8a95086601d454b839f0c5501c62c38e5a80a7001422a840100a602ac1768071065a37c473c836314ce2a7437f8b1101d9001e54c835b1c5e172433b85c50c1217042e680ab000a11fc1e283a107460e7c54d8a9f152a362403e821114a62a3472d800714c901c61768a990156001423f8001016e02fc5148071139a079c54b809b010603cc2f98677015a2d6c4af40ad81562a5c00081e71532001423f835b0159026e1a583650136257a038c0bf14520304529807100b20bb4071834b06ca) (ReplayFast.packedGroup 6 0x4fa021ca5b1a1e18745d38ab4806f004c00a80390f222a8c021806105be29c43d480e9006e17143048052806f017c5e88bcf006e2a1c5718ae906ba03f45774043852a004c00a8043021e09a43b9859f0f11010e02e8013002a0a5401c87911546092403180430b0a0a6c0948c811a1d010e14a80390f22004c12480151546018c4f18c2d0b8a19240218269053d010e14a87910026278c6408d0f00861b7460a81f916f6311a031cbad1ba22a1c0fc8107179d01860878c0b1475015e0098015052a046c08882df04d21dca029c59d02fd010e009829b1052343a01cc013052a36145958d5316c632b40c98051018200b401c8d3b08ce081404e80b11b5e089c06f813d089e2c1c38e844d0a9616441ab85e280730a546a98013002a00e455e8a8f04ca1dcc42c811b021e259430f8a2e80730b9414a8d5300262d8c00a87a90ee609a40b48c470b3230543d3401380720a5416a8b2b00861ea43da82950e061fc46138c150b2213ec5fe801305b1010e6b4803905aa08dc15c8295184e244c5f68d1b02e604a4029804310e9014e613891317da05cc02989591cd6228a029c295184e0b5401c8b2b1226346c0948bfd1aa6036c01d84f30a76014c0028e4909f2019a029c015155a29e452482e31581001600287e8807734ec0784039852a309c41a803919ae00ec021c591182a13ec036801b008a087409240418ed21e8414b87808077227401d859b0ed500ee2cd878480730a5416c8d690075005614a801516be0a5414c81d5003a008c015873c802b19bc0ed401390720a54391400f94a2389c02a8c24801b0d8c448400b81460cdc29e4007800e325c6c083331bdd001e60788b0800b149c29287e2800702840b680d1005900060008a65000a0e1c0068a93152e000c54a838b139a056c27340058026257c005834b000a2814019800d15262a5c03085c90cee000c54a839f06c62a7454c800114ca0f141e384811536059c003400d9532002c1a58005140a004c4af803300062a541f98073152d002e009895f00162a4c3a8800b1526000c54a8089001a00140058a0515262a641f98013024e03fc74a8003152a003c54d83a505d2257c019800114ca0c3432b865f0ca617241b981e31c5e10cc5298d631399003e006801300a5003654b8003152a002c549801312be0d446fd80410b7e170423f8653001a35b43088a9a80170014502801312be00cc0008a6505da002c20283411bb62a5c1ce83b1153e2a6c54c84811ce614fc2a28b151519002e02b8039152e000c54a801501ea2a7c1d382ed0026257c54c835b00862a6c24088b9001e002a021c0130086014e002805280af010c009895f152e000c54a801501ea2a7c1d38005140a00cc1c38a9906b601842e48677078a120454d80538822049a021ca970026257c03c827c8073115423f801312be2a5c0018a95002a03d454f83a7000a281401980390a7e39cc54c40398072005407a8a9f00860bb42298c15067e0c943c6895908d9010e009807080732a5c00a80f5153e0bb40018a950682319c2258453182a020c07e832512b21f946c0828d11f5005654b8a9d000a2814009895f006600045328003152a0e7c1ae80610b9219dc00a8a2902c63044032825b15350056009800501de049a009c01515322a5c0018a95000a2814549803f05d20d341c483f3061a272c32e84330d162564218842d08fe1014043400b800229940018a95000a2814019804100c22a4c2e48677078a0e1c1c584e71399000654b8069139a00e4549800100160e1c646801300062a54176800f88b6020a005c069139a004c0058057001d002e0058a97090a000c54a83a500ea319461c8603180900e60098069139a002c54b848500062a54020800e8027002c54b848500062a541d28005140a0d2c0098a93007e0ba41c483c50ce2196c7038a9880270d2c03489cd00162a5c2428005140a00041b2895f0026026c0a18c8c802700cc61980608017000c54a800b073e2a5a005ca9b02ee018c0018a9500ea0014502805300262a6454d817700062a540028a0500b2002c5148a9700862a4c1f983890109004e54d8013153e0ed454c8005140a000403489cd00ee01bc0a2803914a501be0018a9500ea198c301808a80272a6c0bb801300c7018c54b401380062a5403a8005140a004c029c95f00ae00cc5b2401380262a4c54d8177000a010e1b2805280272a640018a9500ea001450283f300fa257c0098059001628a403789cd00860214044c389152d02160018a9505d20014502803f061a195c32e86530bce0dcc06c8433028605145db8a5280df0e344a5401380062a5403a8a9900fa257c0028a050026010c4e6838d1c86175a021c34b1a5d004e54c806f1522000c54a807500fa257c1748005140a0fcc01f86350bae324c2f2865b1756180c1868387071a27340218c830122050c0fc8bf5183a2a340098cff16a22a2a03ec05706aa2e446fc406f80d2273454d800100ee05cc5fd4063953200141a5834d1526014e6088124801f34bc4af400d8cca0c846b640078dfe00042a08b21153d000e00189cd001a010c0038a93072a0d940564007800e050c006800f14a6014c54d8005140a02ec54c8c1d0bc217a47058a29152e09ec042400780062734006804300a62a6c0078a53153200145028001011e0e5422c8a971526)))) (q (q (ReplayFast.packedGroup 6 0x117c37881010b1615dc431402181fa12cc269870f08022d24044400781fa00840038459089a026a012c02508b60082012c0fd0966303c5a4802506260b746d4402581fa2d2425a80250f0e33cc2aa402581fa3654078402180421254003402181fa12cc0038e4f01f20e4c01a4019801621aa00ac00b11260182001c00701fa373400c8021014205cc0018c0f106a00944ac8829055207540008acb009a124c00a867a809b20b43dd84bf1599009631680651aad000e00380fd1b9a008405280a10032002c23980bb000606dc6f784930aee0faa010c0fd0016013423d83b50a99000e0b8809d1b9a12d425d8aaf092e06fc312815d0005006607e80071b9a00640108839048d006602680d100161b2407e8567096a12cc0038019004a2d6c094884b03e900962dd80c30192049200cc56300322d1439682a8803303f42b384b30ac62d6c2c580fd0ace005441e82a904ea219418b85da800f001c0318019004a159c062402580160ec43734019801603f46e680190049019624981d6804b373403281d6803301ec00c8025189a032c06740d182ce002c36480d1029e061a067c0a1014611ea031c007009a03f400583b108f61b9c05085630ace09142dd84b30da220fa003c0fd1b9a018c0678c4d047a18b42b28497000e042c0848e92800f03f46e680cf047a018c626862d0926125c0038862819f018c07e80cf1b02001c25a849710c5033e03180cf01fa1552067c1b701fa373410282b90ace12cc17680cb8572159c2b189291cca1b8a031c0fd01fe12d42598063018a032c36885630afe0bb46ed8553040a0ae2065c06301fa20fa062c0fd1b9a075c07e8dcd03aa03f425a80f709663734626823d0afe334c66a80c5019e032c15d8b8f024d018e03181c30175018e07e80ff09660c4c00a84b501d207ec2dd8de1026a018c15f40e981fa03fc2598313020e03a4489834881d303fc18e831901fa005459a8dcd189a16ec074813907d1041e07e84b306260c7418c84b5047603a2080c00b09a6014c22f40ff81fe03f471f40ff892637bc07ec00b0ffd03ee4ab894f0b2e254a07cc4951ca207ac61d85b5197103ce2cf8068806f13d401b81ca81e313d43e0855910c60ce461d8dee81d3002c22f4099874603a200bc099002d03a604c8c1e81c7026431a40df813209ca06cc0991281035e04c85ac81ab02642d940d1876a2362066c09d197e19d43ed40c18c9e22ca05fc3fd04b900ee16a8c27007502f65fe809f068d02ee00588ac816f36ec450407d965601f46c240b5996603a42b18b4c816720bc10a40839a5e020a056c559194102ae1538590814f01ec68d8c6281370c5c40240998dca167c37740979062329a04ac1e9026d02462a187a4811f0f8c1f0408d87b6329c2f78414811708340464089868a22441ef408791220d3a042c5730ca1020e10a80470a3101fe1a2802b03b901f66798e4908cd01e63a782190f2901de0118019037501d624a87750f8e1e32039c5a90f4901c62cd87a480df126c307406990722272033c3690e9101962498dcd002a0cf42be4063840a1552030c8390efa06e43b2405f8fd200141984057854e23ca029c3190abe2d12024c3dd1949002e225800a803716c412840159b4e12d2005c00b0092122a005c04d001613a400d400b809a002c02b805f00a601340058455002a012404e80a502da05cc0b884570aaa15346f78d811b9625341058205057a018c2298061047e0a4a031c83512b20aa44148a690e5501865fe85af0245017e27a804d0016005402b8b49105a36a2029c015009a144402f84e900a5017e02685110aa9015e4098b2280a715444168630809b1c3c6cf400b88aa008c00c8021004a01340058453064e372c6a0400b802a13dc005854c809b028c050847c8093367c27a80151b5214e422180d4808713d4657401b89ee331a00ac455003612dc2a78015092a24441a3401b8036005402184f7164d010e18d801b892a00545008ca10a6e152c60d84b2802b125400a80430036012465080350a962492024c44b0036010c00a8495009218840d84049892a0dfc69e82fd1b36065c25c401b8036153c25b855880373284727801b0e72312200dc09d0086115c24a8035012a328402480150e1e114c02688350552006c314830f10be248a00dc01b0052323c6d240498086115c00a84951c9e08f42c0856b15fa348c4028199012a21a44fe851d194224940f687c50a961eb46ab82d1009a02d402480470971010e41c8042809b122403f4043809a005416a818f1942010c3c68e5719de01fa026c495055e12dc655844b19e61ba200ac495002a01340da8b3d00a613dc2a68cab089617ea029c015009a06d402181a0809b125400a80430fa212e200ac495046e0054595809709720a2c12985810f25005602684f7002a112c23b80d519410136727849507f6115c225881109661ba4026805716c6309c5fc40159c9e08dc24a83fb08ae112c408809508a611bc6d9830f002a2cfc02f80530b32169443f888f084e168a02fc70f1b2d014e2cc805280af112c22b84951022114c2598b3f1a6a04f2029c70f1b6e23f2021cabb0a9d00e66e3859f07221f8201bc0a5013e028c591822a802b18dc20f401381c2004c00a829500721e44551803712e2046c088805714e209a451d87730e2205e43be80430896) (q (ReplayFast.packedGroup 6 0x367c56d807312d6046c5688c15112101ce03f8001016e2a0c039826300260d1c1a280a5122600a4086826a816f367c60a80bc80ff367c1c2858f115e01fa039cd2f13b202dc0588072816f367c036801f182a0d1205ac3b30a7501ce0c58ab880cb39646cf400f801e01cc3f084550f7e025c3b7845700c901ce6cf80730f5101966cf824908a61f2c1858d4d00c902ae0de8778814300643e540979b3e0a9c0024073800601ca046c52f1b3d01f609b895c80af2bcc21a8a5c800b224c002879d000a123a009cc151b3d00166cf807d0b1a158c00287931aa5001603e87911b3e01f402b8c150b1a16442b1857700be00ec00482d5011a000c25888550eea2d34002801312e6046c572408d9b3e017c004807d00760b5405a8455064a0be4571896f020e2b8202fc06b1b3d0016002805f0fcd01f61518d9e80d736ec41940578826367a009c013158d01162c68d9e801300241538d9e8013367c697800900ae03840b58bfd019a057a004cd9f00122ff40368045017d00266cf8c15013e027400486c901f2018a004cd9f015e027405a8d2f107200ec16a848b00d6044465d807d11121f0c5938009002601ec3e6407d907200ec16a8791090501ae057809f013a20e4092810d00520d02033c5911b3d01460558d9e8077367c01d80aa809b023c6d9404b9b3e13bc60a83468077367c11b8cad10720a9c5a680db04b200ec0da8b11095e1f1c02687d28077367c153858d1b3e0a9c01d804b0a0100ee11b8259107200ec03e404b8aa2367c2bc8854806b367c018804b0b1615dc2b0806700a200d404640678272012c033808d00d62fe2046cd9f00ce012c2c58577027200c42a683b30991019e6cf804b0b1604e42bb80310f81012e6cf804b09f604e2025cd9f08b200c46a680b5011a04e400180970b1a1584025805106521004715882300ce1fb204bcd9f006204e45a4808d0b12025c0068050812f367c5a480310ad20762046c4531142367c0188b49087901466cf845308b6014404680b71b3e16342bd8577006202f404b408d9b3e014420184530062047c046808b0b12095c04dc007114102366cf840309a60dac2c4825680a3367c201803100a216442c585770542047c04340519b3e02d46cf805108b6114c0258031011a157c2bb857b0b1212e404b8b190105025e0758346811b0144018808d098e0762046cd9f00a200c4201858d10aa2c9c025845b052a116412186f7006e034c229822d0ace12e428b811d0f9e0adc45085511c961ca440384dd049a18f4353808d0b4e226c40c80d11a3d0236190808d019e03fc375405188a6367c27d88a08097367c018801f012e053418f8403008a014402580a1042a13ec5f28348812f367c00f8031012e100c028804b042a0d041a2809f169208aa04bcd9f08a617c40188890811b118c067408b9b3e162c2bb80868103254450e8101144100c66cf8031181e329c1b18031194e02045f1813b006230540408579011a040c01b845b08b2329c7158e3302320314229809f012e04f4394408188a617c2018c453010207e407383db08b6050c06980b5027615e441c840501162d2422c8c150e9a076c01b840104860a54089811d023e00c432684150dee31bc19c82f50872055c0ef82b103d608b407b809d03ce026c0618807049a226c40c85a706e218f2061c89b0186032c09481070256290c57180d91551032e065811b100227aa065ca5d13ca1b6453a40c381860bec0688ae115e62a9c1b780d881370cd43ca859f0f7d022e1ed8579027e105409d80b50102032c04d833d01ba0cfc073845b0062342c0a2809d0fb2022c10a414581ee00da09bc981086a2622065c143027615e469040818af2162c22983db08b602d40a180d3027615e441c803708b2305414a8113082a055c1d880f702e604dc06582bd03be226c40387290102080c5b54081810216742d58dc882871a4c09c413f8226305209ec8df127e041c16b413b800604e622988a0826f13bc45040a3814a027c051851e826b01ec02182ac8267167c3cc413186c21d62096c3010eb104ae1dc875882530d443ac411b86aa1d6208ac3030eb1043e1e1875882130d4c3ac410786b61d62080c35f0eb103fe20e875881fb108c3ac40f9886611f207bc43308f103c62198646806f113401b405987c600da00bc059002d00c66be803080bf12f402f40658f961e24032876e81d31dec14b876281cb21840b7885681a30c1c3ac4087810e1d62067c5ab0f31032e21c8342818b047408b808c81430dac05040c3877a1d6205dc4df0eb1006e1258bb3003502861a7875881372c94107408984c60b1c38d407b88321d62032c24900d21c6421b83d300c7112c01b405392b610d44ba404d89da1dd2024c3bf0eb1010e1848758806f1f5c2cf879a806b0d944484025975e322c6ac4021869a1d6200cc59f0f2d005605881ab00d9002e25e84fc800f002c456800389ea22bc27a8c0f16921f0427a8b49000e000c5bd82d917ce014c6dd80e5054e24946f7400f8f721f7a003c4f50aa9000e0218743006a113c0058021004a001c07e84b5036a005425982ff034a006400789150b160b542bb80e50aaa33cc61d80031bde143c2418531038a1edc20b859d058207c2007c4b5009232e459f800f1b52155401b8cf3089230ec416813a806b008401280fd0016) (ReplayFast.packedGroup 6 0x2ff403b8b59191e011c001802c802b004c542802111222a02000c07f000220cc065804b00cd00064198015122600140098001011a00a400380cb00ce011401284dd006a158c01382bb192a01ec02183d1199227ec1348782802b244c00280130002023400f8791002a2f9400380cb004a00d4448802700f6010c57140158766154441940118f2a1d7c14b87768003004c0118015199200bc00080a5073a311c08680c905761e444b38a0b0066037a000c02b005e008c00880cb003e00a429d800100b6032c00787a50f22259c566852903a6038a015c02f00260054664802b057500be00980151992008c4898c270a2a0b5405382be802b008c00f8013005e00d41a48015000a049c22b85d8805f008c00880150762032c5f2800500ce115424584530a46115c0938159016500ae2b180448047019c1b38010802b008c008c01f002600ac6978015005e007403384fd006a018c10a8bfd013a027c07c8010805f304c4fa804500ce157c25c84fc802b004c00a8005000e020a015c01f00d2006e009801a8053007c03f81da804f01cc3cb40258f3e1d9c14b877e8047032c450401b8036021a00ec01d003f013c022401d9142032c033801510aa007200ac067019601a400a801a803b1544450401b801a006c010810712d1006e569812912d9005e06880608023122c0088121015e019c0228eab17fa326a008c457018a0044009807f000a0d1401485d90fd9004600e80cd01220044031845508ae122c06280bf002e001c2ac81d918de01d41a1809f014a2f9441c81db022e047420a83e7011e008c6a084db005e1b7c049801f00aa00c4029874100360224094869a803f1e44070401d819a024400880c518de0d0c41c89128023115c2b185670ad2122c0228117082a025c40180c51a22018c22a80bf000e15641a28891068e00a425c809f014a2f9400f80110242368c16c803100a6006c094869b018e1efa00dc3ff1432273c4f38a5f02921d1a00bc02b018a21dc1a280170f62026c24581170025005e41c802b018a0d0c05282d9068a0204001801d00da1264013856b1a62006c01d8023002e03b40c381228047029422b804c803700ac0628345093220e42ac80810ad601641a180a51a620f3c43b8d3f05b2076c0038be50f1a000c00e806d004e03c40128045052a008c0f981a3034a12c40d980311142115c445880b113e006c31f867f007e0fd40948322807f008408383148063015c03e811b00d5008e01580270046211408580c307320852012c83900060074036805100cd007e052830e800720e404e8003004e00ac00e80231bc2007c032809f06860d042638059184e395406d401f861e36ca00bc02b0046007404a4003813a0b4c0328035006202a4067809f031200ac01380e7023e046406e801f10560e141a08d6b080a022c04c80d9000629bc51c89e1007e02e4012812d002d03660108a3b1426278c538838f004902665708ae3141e2a844ef8a6d15ca016c0a584870131022e20287b7011603a43e180fd15ee290c554812b01b103a622b87ab05e614c2073c09f0056004c1a0406580ca0376015809f068500c604f802b00620d0a06dc02b003a008c6f0809d004e36cc15c8e3303da066a044c089058e2102018c097019e0374015809f068210340188027003a02ac09180db01d9037604f802b068200c4015801d0046009c24e804f03a202ac06780dd01da048c208848b114103860ff87f681bb02ac06dc4571141033e0c280ce80a70084083805312f5033e04f802b019e0d0a046c08d0f31034608787a4819f02ac450408b8f6e010c29640518116014419d40cd817a022a02bc05715f1032e6dd8d9e818b070c6cf407580ea367a061c1ad1b3d02fe0978d9e816b1c346cf40b18d26367a055cb491b3d02462c48d9e810315e46cf404f8aee367a01ec4fb1b3d007e2758d9e80230a946cf40098b3e003a001cd9f00060bb40088877143e01a40408a210012254405580f51446003c2cb8a11054a244a008c0351b3e020451084cf140e13ac27784bd000600244a882ed06563704192804f14060e1c00881cd1a8e282430c82270b9a07e435940099b3e0bb458b809f18ce2f4c27580311055000e6cf8a1d142e046c4a88d2f0012000c5a48559006a0e6c17c40099b3e01a40408a21143a285c08d8951070a281c01e8a091a5e004402d80090b12007c04882f705ea286c3aa80b11446132c05a40b199260e9c2e58c871aaa07e46ec8a028123367c0408a21143a285c08d895100da027c1c28a07007a2824697801100120d0c25e84eb039a1464501401f807a28240408a21143a285c08d89511a5e00441c28a07003e011c6b58a03144607343d28527001d00f66cf8a170102288450e811b12a234bc008803d070a281c02d80b117122f2400f8a23012213bc1154091802215641a188770eaa06445f381f90d8d020606184dd012228244fa80808123024405f8a1709ba0ecc05e8bd28187285c05fc1091439024610b84dd0aa6024451140bd981e367a055ca1d0236319c50b4095903e0252035cae91556261c36d8a4680d301a4035800501e5023641c80e880e720e4055406980e601ac002807100d101ce6cf806b000636ec2ba808d0f3201cc03d80b7806a1e5a039c891006a1d4c57b406b9b3e01ac039407f9a92367a039cd9f0cde))) (q (ReplayFast.packedGroup 5 0xc2c2cf879508aa23fa000c00d001e000405e8132800302ec021800f00021a940124001800215cc24686af09810036005822f0269002e004875c800700d40504001897a004401085210a4e14ac00688390046000402e800309fa156400e85170a3615442b384a100de00546b48821040e21dc00d801709160504640813d0f22120c38f4001907200440068527003e148425e85270a5600340088839004600d400580190002000e2cf88368003025c2ac801d0a2e146c2a88567094201bc00a88770036005c0008d691042081c07d81410005008e0038523015a2142010c839001a149c008801f807a167c41d4015802a31bc2a88be7068500761a384cd014500462cf8010802720e43b940119072003429385210a9a20ea006c0970b3e1d742cf822f0ada00ac246800d0d9619140108527005200c42b7864b0b6e18e432a802304c614ac29087a30e9600b43b8878b00260044119801d003e072405c81df03ca06a428d862706da035408a82ea801b02dc0148023005614ac29385210019009626e8d4e801b0f443cc83cf002a1374246822f0ada12f4012808509861a8c35885bd0026003416182cb005e03bc01b803d1bda0dec3d14025891a00c402183d507ae137401381a901ae16fc25386a90d56198433f8641004a0fbc01c4031807a1e92014c59f017a1e64019859f005600c425f803b0ada08bc05e87990d0612342db86390052034c5b782ff0b2610241f980b50f2d009e08280268077167c01884bf005600ec3cb845311fd00ee31d822f0ada1234365802907e20fbc33c4039979e04c2018c59f006100de25e816f01ca220c6e787f280670f641e880370f2d00c6015848d045e15b401880130c8a1b2c01a879707a202f43cc4031804614ac29385210a9a00be16188ab0fea373c0604023805608bc2b68023034e18f431c86a70c86330425f8595002500b66e78c9903d60b642b38e6c8057149c2cf879f000e1e92002c005086d00a600289d0804f00141254025800a156a011c0050cd500860028e1e803f0014118401d800a2eca000c1190001006e08b8000802f044c000401581220002009c00504d90046002826e801b09c4002c2950001000e723875a8003007c03480010026001402f8003001a10f400b400d80be00140098003011a01fc0078067001a01ec00a400d89ba01040068025091a115400884ab002b00d4013400d800e01c2001c001000a017c034800f003634bc0018015000e089c00689db16d10036034805f002a001c3d28049003a019c0098021001a001c3d28001044e115403c8ab6802b01a402f801b000a0004001803900290076009801c8007) (q (ReplayFast.packedGroup 1 0x2441980ab0f420004419800f000e39a2000c003001e00042cf80128003003c000800b106602c4006800507a204ca002c0050b3e1c4c22b88fe801b) (ReplayFast.packedGroup 0 0x12e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21077 : (runProg 6 (evenMask 217) (s21077,get4 s21077 0) p21077).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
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
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h8 h15 h20 h23 h64 h76 h84 h87 h96 h99 h104 h108 h110 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u35 := (R u99 Z1765 99)
  have u46 := (R u110 Z2348 110)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u94 := (R u126 (R u110 Z3209 110) 126)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s21077 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5313,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1088,(R Z7078 u108 108),Z1088,Z1088⟩,(R u110 Z2180 110),Z3458⟩,⟨⟨Z267,(R Z5601 u96 96),Z267,Z267⟩,⟨Z1379,Z7523,Z1379,Z1379⟩,Z2459,Z3715⟩,⟨⟨(R u76 Z525 76),Z5759,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1713,(R Z7814 u108 108),Z1713,Z1713⟩,(R Z2718 u84 84),(R (R Z4468 u96 96) u127 127)⟩,⟨⟨(R u76 Z791 76),(R Z6869 u104 104),(R u76 Z791 76),(R u76 Z791 76)⟩,Z1920,(R u121 Z3060 121),(R (R Z5097 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z5421,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R Z1207 u8 8) u20 20) u23 23),(R Z7165 u104 104),(R (R (R Z1207 u8 8) u20 20) u23 23),(R (R (R Z1207 u8 8) u20 20) u23 23)⟩,Z2250,Z3506⟩,⟨⟨(R u71 Z324 71),(R Z5635 u96 96),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u76 Z1423 76),Z7597,(R u76 Z1423 76),(R u76 Z1423 76)⟩,(R u121 Z2550 121),Z3763⟩,⟨⟨(R u76 Z589 76),Z5839,(R u76 Z589 76),(R u76 Z589 76)⟩,Z1754,Z2825,(R Z4965 u127 127)⟩,⟨⟨(R u65 Z856 65),Z6891,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u7 Z1986 7),(R u64 (R u62 Z3275 62) 64),(R (R (R Z5122 u20 20) u84 84) u96 96)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5463 u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u121 Z1277 121),(R Z7267 u104 104),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u110 Z2330 110),Z3570⟩,⟨⟨(R u65 Z418 65),Z5665,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1499 u125 125),(R Z7729 u108 108),(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R Z2634 u35 35),Z3823⟩,⟨⟨Z651,Z6716,Z651,Z651⟩,(R u99 (R Z1813 u67 67) 99),Z2884,Z5040⟩,⟨⟨(R Z914 u84 84),(R Z6928 u108 108),(R Z914 u84 84),(R Z914 u84 84)⟩,Z2044,Z3352,(R (R Z5148 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),(R Z5516 u96 96),(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨(R (R Z1340 u94 94) u122 122),(R Z7390 u104 104),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,Z2401,Z3658⟩,⟨⟨(R u76 Z478 76),Z5700,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1614,(R Z7771 u104 104),Z1614,Z1614⟩,Z2671,(R (R Z4128 u20 20) u84 84)⟩,⟨⟨(R u71 Z733 71),Z6821,(R u71 Z733 71),(R u71 Z733 71)⟩,(R Z1842 u35 35),(R u121 Z2956 121),(R (R Z5078 u20 20) u84 84)⟩,⟨⟨Z1032,(R Z7004 u104 104),Z1032,Z1032⟩,(R u121 Z2119 121),Z3412,(R (R (R Z5182 u20 20) u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z5348 u96 96),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1108,(R Z7123 u104 104),Z1108,Z1108⟩,(R Z2210 u35 35),Z3472⟩,⟨⟨Z287,(R Z5610 u96 96),Z287,Z287⟩,⟨Z1388,Z7540,Z1388,Z1388⟩,(R u110 Z2484 110),Z3727⟩,⟨⟨Z535,Z5777,Z535,Z535⟩,⟨Z1726,(R Z7838 u108 108),Z1726,Z1726⟩,(R (R Z2741 u54 54) u61 61),Z4548⟩,⟨⟨Z811,(R Z6875 u104 104),Z811,Z811⟩,Z1925,Z3106,(R (R (R Z5101 u20 20) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5429,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1231 u84 84) u87 87),Z7217,(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,Z2259,Z3524⟩,⟨⟨(R u71 Z361 71),(R Z5645 u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1442 u84 84) u96 96),(R Z7608 u108 108),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,(R (R Z2582 u54 54) u58 58),Z3782⟩,⟨⟨(R (R u76 Z597 76) u108 108),(R Z5851 u127 127),(R (R u76 Z597 76) u108 108),(R (R u76 Z597 76) u108 108)⟩,Z1761,Z2833,(R Z4984 u96 96)⟩,⟨⟨Z884,(R Z6896 u104 104),Z884,Z884⟩,(R u7 Z1997 7),(R u64 (R u62 Z3279 62) 64),(R (R (R (R Z5126 u20 20) u84 84) u96 96) u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5492,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1288,(R Z7289 u108 108),Z1288,Z1288⟩,(R Z2347 u125 125),Z3585⟩,⟨⟨(R u65 Z427 65),Z5672,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1560,Z7738,Z1560,Z1560⟩,Z2644,Z3833⟩,⟨⟨Z657,Z6729,Z657,Z657⟩,(R u99 (R Z1817 u67 67) 99),Z2897,(R Z5056 u127 127)⟩,⟨⟨Z932,(R Z6942 u108 108),Z932,Z932⟩,(R Z2054 u8 8),Z3359,(R (R Z5155 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z5541 u127 127),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1349,Z7444,Z1349,Z1349⟩,Z2413,Z3670⟩,⟨⟨(R u76 Z482 76),(R Z5706 u127 127),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u1 Z1666 1),(R (R Z7787 u104 104) u108 108),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2693,(R (R Z4177 u20 20) u84 84)⟩,⟨⟨(R u71 Z742 71),Z6840,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1860,(R u121 Z2963 121),(R (R Z5083 u20 20) u84 84)⟩,⟨⟨Z1054,Z7025,Z1054,Z1054⟩,(R u121 Z2126 121),Z3422,(R (R Z5187 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z5357,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z7140 u104 104),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,(R u99 Z2233 99),Z3489⟩,⟨⟨Z296,(R Z5618 u96 96),Z296,Z296⟩,⟨Z1392,Z7588,Z1392,Z1392⟩,(R u57 Z2518 57),Z3737⟩,⟨⟨(R u76 Z574 76),(R Z5787 u127 127),(R u76 Z574 76),(R u76 Z574 76)⟩,Z1738,Z2758,(R (R Z4906 u20 20) u84 84)⟩,⟨⟨(R u65 Z840 65),(R Z6880 u108 108),(R u65 Z840 65),(R u65 Z840 65)⟩,(R (R Z1945 u46 46) u54 54),(R (R (R Z3123 u108 108) u122 122) u128 128),(R (R (R Z5114 u20 20) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5434 u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u57 Z1242 57),Z7248,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R Z2268 u12 12),Z3547⟩,⟨⟨(R u71 Z366 71),(R Z5650 u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1484,Z7643,Z1484,Z1484⟩,Z2602,Z3792⟩,⟨⟨(R Z621 u15 15),Z5866,(R Z621 u15 15),(R Z621 u15 15)⟩,(R u99 Z1794 99),(R Z2850 u23 23),Z4998⟩,⟨⟨Z897,Z6900,Z897,Z897⟩,(R u99 (R u71 Z2021 71) 99),Z3320,(R (R Z5132 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5503,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z7303 u108 108),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,(R u126 (R u110 Z2384 110) 126),Z3613⟩,⟨⟨Z436,Z5680,Z436,Z436⟩,⟨Z1591,(R Z7743 u104 104),Z1591,Z1591⟩,(R u99 Z2651 99),Z3840⟩,⟨⟨Z679,(R Z6743 u104 104),Z679,Z679⟩,Z1831,(R (R (R Z2928 u104 104) u118 118) u128 128),(R (R Z5063 u20 20) u84 84)⟩,⟨⟨(R Z943 u23 23),Z6983,(R Z943 u23 23),(R Z943 u23 23)⟩,(R u57 Z2086 57),Z3376,(R (R (R Z5164 u20 20) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5571 u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1365,(R Z7457 u108 108),Z1365,Z1365⟩,Z2440,Z3691⟩,⟨⟨(R (R Z514 u12 12) u15 15),Z5736,(R (R Z514 u12 12) u15 15),(R (R Z514 u12 12) u15 15)⟩,⟨(R u65 Z1694 65),(R Z7793 u108 108),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2698,Z4212⟩,⟨⟨(R u71 Z749 71),(R Z6852 u108 108),(R u71 Z749 71),(R u71 Z749 71)⟩,Z1879,(R u57 Z3032 57),(R (R Z5088 u20 20) u84 84)⟩,⟨⟨(R Z1072 u87 87),(R Z7032 u108 108),(R Z1072 u87 87),(R Z1072 u87 87)⟩,Z2145,Z3428,(R (R (R Z5192 u20 20) u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5416 u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1197,(R Z7148 u108 108),Z1197,Z1197⟩,Z2244,Z3500⟩,⟨⟨(R (R (R (R u7 Z317 7) u8 8) u15 15) u23 23),(R (R Z5631 u96 96) u127 127),(R (R (R (R u7 Z317 7) u8 8) u15 15) u23 23),(R (R (R (R u7 Z317 7) u8 8) u15 15) u23 23)⟩,⟨Z1398,(R Z7593 u108 108),Z1398,Z1398⟩,(R u121 Z2542 121),Z3754⟩,⟨⟨(R u76 Z580 76),Z5821,(R u76 Z580 76),(R u76 Z580 76)⟩,Z1750,(R (R Z2767 u118 118) u125 125),(R (R (R Z4920 u20 20) u84 84) u127 127)⟩,⟨⟨(R u65 Z849 65),Z6887,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u110 Z1968 110),(R u64 (R u62 Z3265 62) 64),(R (R (R Z5118 u20 20) u84 84) u96 96)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5439 u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u121 Z1270 121),(R Z7260 u104 104),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R (R Z2320 u46 46) u61 61),Z3563⟩,⟨⟨(R u1 Z389 1),Z5656,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z7692 u104 104),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R (R Z2611 u118 118) u122 122),Z3801⟩,⟨⟨Z644,(R Z5871 u127 127),Z644,Z644⟩,(R u99 Z1802 99),(R (R Z2875 u87 87) u127 127),Z5014⟩,⟨⟨Z910,Z6915,Z910,Z910⟩,Z2035,Z3326,(R (R Z5141 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5511 u96 96),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1336 u94 94) u122 122),Z7360,(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,(R u126 (R u110 Z2391 110) 126),Z3633⟩,⟨⟨(R Z462 u12 12),Z5691,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R (R Z1604 u87 87) u96 96) u127 127),Z7757,(R (R (R Z1604 u87 87) u96 96) u127 127),(R (R (R Z1604 u87 87) u96 96) u127 127)⟩,(R u99 Z2659 99),Z3868⟩,⟨⟨Z689,Z6764,Z689,Z689⟩,Z1835,(R u57 Z2946 57),(R (R (R Z5072 u20 20) u84 84) u127 127)⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z6996 u104 104),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,(R u57 Z2095 57),Z3385,(R (R Z5172 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5589 u96 96),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1375,(R Z7485 u108 108),Z1375,Z1375⟩,(R Z2451 u127 127),Z3708⟩,⟨⟨(R Z519 u15 15),Z5748,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z7809 u104 104),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,Z2706,(R Z4421 u96 96)⟩,⟨⟨Z774,(R Z6859 u108 108),Z774,Z774⟩,Z1897,(R u121 Z3047 121),(R (R Z5092 u20 20) u84 84)⟩,⟨⟨Z1076,(R Z7064 u108 108),Z1076,Z1076⟩,(R (R Z2161 u46 46) u58 58),Z3446,Z5275⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5326 u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z7090 u104 104),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,(R (R Z2186 u108 108) u122 122),Z3469⟩,⟨⟨(R Z268 u8 8),(R Z5604 u96 96),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1381,(R Z7526 u104 104),Z1381,Z1381⟩,Z2461,Z3718⟩,⟨⟨(R u76 Z526 76),Z5766,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1715,(R Z7834 u104 104),Z1715,Z1715⟩,Z2719,Z4469⟩,⟨⟨(R u76 Z797 76),(R Z6870 u108 108),(R u76 Z797 76),(R u76 Z797 76)⟩,Z1922,(R Z3069 u127 127),(R (R Z5098 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z5422,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1224,(R Z7166 u104 104),Z1224,Z1224⟩,Z2253,Z3517⟩,⟨⟨(R u71 Z326 71),(R Z5636 u96 96),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1424,(R Z7601 u108 108),Z1424,Z1424⟩,Z2560,Z3775⟩,⟨⟨(R (R u76 Z594 76) u108 108),(R Z5842 u127 127),(R (R u76 Z594 76) u108 108),(R (R u76 Z594 76) u108 108)⟩,Z1757,Z2826,(R Z4966 u96 96)⟩,⟨⟨Z859,Z6892,Z859,Z859⟩,(R u7 Z1987 7),(R u64 (R u62 Z3276 62) 64),(R (R (R Z5123 u20 20) u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5471,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u121 Z1279 121),(R Z7268 u108 108),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2332,Z3572⟩,⟨⟨(R u65 Z421 65),Z5666,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1553,Z7735,Z1553,Z1553⟩,(R Z2637 u35 35),Z3824⟩,⟨⟨Z652,Z6723,Z652,Z652⟩,(R u99 (R Z1814 u67 67) 99),Z2885,(R Z5041 u127 127)⟩,⟨⟨Z915,Z6936,Z915,Z915⟩,Z2047,Z3353,(R (R Z5150 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R Z5518 u96 96),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1341,(R Z7392 u108 108),Z1341,Z1341⟩,Z2402,Z3661⟩,⟨⟨(R u76 Z479 76),(R Z5701 u127 127),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1623,(R Z7772 u108 108),Z1623,Z1623⟩,Z2687,(R (R Z4131 u20 20) u84 84)⟩,⟨⟨(R u71 Z736 71),(R Z6825 u108 108),(R u71 Z736 71),(R u71 Z736 71)⟩,(R u99 Z1847 99),(R u121 Z2957 121),(R (R Z5079 u20 20) u84 84)⟩,⟨⟨(R Z1044 u23 23),(R Z7005 u108 108),(R Z1044 u23 23),(R Z1044 u23 23)⟩,(R u121 Z2121 121),Z3413,(R (R Z5183 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z5349 u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1114,Z7128,Z1114,Z1114⟩,(R u99 Z2226 99),Z3473⟩,⟨⟨Z288,(R Z5614 u96 96),Z288,Z288⟩,⟨Z1389,Z7568,Z1389,Z1389⟩,(R (R (R Z2505 u104 104) u108 108) u128 128),Z3729⟩,⟨⟨Z538,Z5781,Z538,Z538⟩,⟨Z1729,Z7840,Z1729,Z1729⟩,(R (R Z2743 u54 54) u61 61),Z4563⟩,⟨⟨(R u1 Z814 1),(R Z6876 u104 104),(R u1 Z814 1),(R u1 Z814 1)⟩,Z1928,(R (R (R Z3118 u108 108) u122 122) u128 128),(R (R (R Z5102 u20 20) u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5431 u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u96 96),(R Z7223 u108 108),(R (R (R Z1233 u84 84) u87 87) u96 96),(R (R (R Z1233 u84 84) u87 87) u96 96)⟩,(R Z2264 u12 12),Z3531⟩,⟨⟨(R u71 Z362 71),(R Z5647 u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1447,(R (R Z7623 u104 104) u108 108),Z1447,Z1447⟩,(R Z2584 u58 58),Z3783⟩,⟨⟨(R (R u76 Z598 76) u108 108),(R Z5852 u127 127),(R (R u76 Z598 76) u108 108),(R (R u76 Z598 76) u108 108)⟩,Z1762,Z2836,(R Z4989 u96 96)⟩,⟨⟨(R Z885 u20 20),(R Z6897 u108 108),(R Z885 u20 20),(R Z885 u20 20)⟩,(R u99 (R u71 Z2016 71) 99),(R u64 (R u62 Z3280 62) 64),(R (R Z5127 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5493 u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1310 u30 30) u58 58),Z7297,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,(R u126 (R u110 Z2377 110) 126),Z3593⟩,⟨⟨(R u65 Z428 65),Z5673,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1566,Z7739,Z1566,Z1566⟩,(R u99 Z2645 99),Z3835⟩,⟨⟨Z663,Z6732,Z663,Z663⟩,Z1818,Z2911,(R (R (R Z5060 u20 20) u84 84) u96 96)⟩,⟨⟨(R (R Z938 u20 20) u23 23),Z6950,(R (R Z938 u20 20) u23 23),(R (R Z938 u20 20) u23 23)⟩,(R Z2055 u8 8),Z3372,(R (R (R Z5156 u20 20) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z5550 u127 127),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1358,(R Z7449 u108 108),Z1358,Z1358⟩,(R Z2423 u15 15),Z3675⟩,⟨⟨Z483,(R Z5707 u127 127),Z483,Z483⟩,⟨(R Z1680 u35 35),(R Z7788 u104 104),(R Z1680 u35 35),(R Z1680 u35 35)⟩,Z2694,(R (R Z4179 u20 20) u84 84)⟩,⟨⟨(R u71 Z745 71),(R Z6843 u104 104),(R u71 Z745 71),(R u71 Z745 71)⟩,(R (R Z1870 u104 104) u108 108),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z5085 u20 20) u84 84)⟩,⟨⟨Z1058,(R (R Z7027 u104 104) u108 108),Z1058,Z1058⟩,(R u121 Z2128 121),Z3424,(R (R Z5188 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5402 u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z7141 u108 108),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,(R u99 Z2235 99),Z3493⟩,⟨⟨Z297,(R (R Z5624 u96 96) u127 127),Z297,Z297⟩,⟨Z1393,Z7589,Z1393,Z1393⟩,(R u121 Z2535 121),Z3738⟩,⟨⟨(R u76 Z575 76),(R Z5788 u127 127),(R u76 Z575 76),(R u76 Z575 76)⟩,Z1741,Z2761,(R (R (R Z4908 u20 20) u84 84) u96 96)⟩,⟨⟨(R u65 Z843 65),Z6884,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u110 Z1955 110),(R u64 Z3219 64),(R (R (R Z5115 u20 20) u84 84) u96 96)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5436 u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u57 Z1248 57),(R Z7252 u104 104),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2295,Z3548⟩,⟨⟨(R u71 Z368 71),(R (R Z5651 u96 96) u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1485,(R Z7648 u108 108),Z1485,Z1485⟩,(R (R Z2607 u118 118) u122 122),Z3795⟩,⟨⟨(R Z625 u15 15),(R Z5868 u127 127),(R Z625 u15 15),(R Z625 u15 15)⟩,(R u99 Z1796 99),(R Z2851 u23 23),Z5000⟩,⟨⟨Z899,Z6909,Z899,Z899⟩,(R u99 (R u71 Z2022 71) 99),Z3321,(R (R Z5135 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5508 u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1317,Z7322,Z1317,Z1317⟩,(R u126 (R u110 Z2386 110) 126),Z3620⟩,⟨⟨Z440,Z5685,Z440,Z440⟩,⟨(R (R Z1600 u87 87) u96 96),(R Z7744 u108 108),(R (R Z1600 u87 87) u96 96),(R (R Z1600 u87 87) u96 96)⟩,(R u99 Z2655 99),Z3854⟩,⟨⟨Z680,Z6745,Z680,Z680⟩,Z1832,(R (R Z2929 u104 104) u128 128),(R (R Z5066 u20 20) u84 84)⟩,⟨⟨Z958,Z6992,Z958,Z958⟩,(R u57 Z2089 57),Z3380,(R (R Z5168 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5575,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1369,Z7458,Z1369,Z1369⟩,(R Z2448 u127 127),Z3692⟩,⟨⟨(R (R Z515 u12 12) u15 15),(R Z5737 u127 127),(R (R Z515 u12 12) u15 15),(R (R Z515 u12 12) u15 15)⟩,⟨(R u65 Z1695 65),(R Z7803 u104 104),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2700,Z4248⟩,⟨⟨(R u71 Z751 71),Z6855,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1893,(R u57 Z3033 57),(R (R (R Z5089 u20 20) u84 84) u96 96)⟩,⟨⟨(R Z1073 u87 87),Z7058,(R Z1073 u87 87),(R Z1073 u87 87)⟩,Z2151,Z3430,(R Z5236 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5417 u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R Z1203 u8 8) u20 20) u23 23),(R Z7158 u104 104),(R (R (R Z1203 u8 8) u20 20) u23 23),(R (R (R Z1203 u8 8) u20 20) u23 23)⟩,Z2245,Z3501⟩,⟨⟨(R u71 Z318 71),(R Z5632 u96 96),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1401,Z7594,Z1401,Z1401⟩,(R u121 Z2544 121),Z3755⟩,⟨⟨(R u76 Z583 76),(R Z5822 u127 127),(R u76 Z583 76),(R u76 Z583 76)⟩,Z1751,(R (R Z2769 u118 118) u125 125),Z4952⟩,⟨⟨(R u65 Z851 65),Z6888,(R u65 Z851 65),(R u65 Z851 65)⟩,(R (R Z1973 u104 104) u118 118),(R u64 (R u62 Z3266 62) 64),(R (R (R Z5119 u20 20) u84 84) u96 96)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5440 u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u121 Z1271 121),(R Z7261 u108 108),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u110 Z2323 110),Z3564⟩,⟨⟨(R u1 Z392 1),Z5657,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z7693 u108 108),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R (R Z2612 u118 118) u122 122),Z3806⟩,⟨⟨Z646,(R Z5872 u127 127),Z646,Z646⟩,(R u99 Z1803 99),(R (R Z2876 u87 87) u127 127),Z5019⟩,⟨⟨(R Z911 u84 84),Z6922,(R Z911 u84 84),(R Z911 u84 84)⟩,Z2038,Z3328,(R (R Z5142 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5512 u96 96),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1337 u94 94) u122 122),(R Z7366 u108 108),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,(R u126 (R u110 Z2393 110) 126),Z3635⟩,⟨⟨(R u76 Z469 76),(R Z5692 u127 127),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R (R Z1605 u87 87) u127 127),(R (R Z7759 u104 104) u108 108),(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,Z2661,Z3875⟩,⟨⟨(R u110 Z693 110),Z6771,(R u110 Z693 110),(R u110 Z693 110)⟩,Z1836,(R u57 Z2947 57),(R (R Z5073 u20 20) u84 84)⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R Z6997 u108 108),(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,(R u121 Z2112 121),Z3386,(R (R Z5173 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5595 u96 96),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1376,Z7491,Z1376,Z1376⟩,(R Z2452 u127 127),Z3710⟩,⟨⟨(R u76 Z520 76),Z5750,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u65 Z1703 65),(R Z7810 u104 104),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2709,(R Z4441 u96 96)⟩,⟨⟨(R (R (R Z779 u8 8) u12 12) u15 15),Z6860,(R (R (R Z779 u8 8) u12 12) u15 15),(R (R (R Z779 u8 8) u12 12) u15 15)⟩,Z1903,(R u121 Z3048 121),(R (R Z5093 u20 20) u84 84)⟩,⟨⟨Z1077,Z7072,Z1077,Z1077⟩,(R (R Z2162 u46 46) u58 58),Z3449,(R Z5297 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5339 u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1103,Z7097,Z1103,Z1103⟩,Z2189,Z3470⟩,⟨⟨(R Z269 u8 8),(R Z5606 u96 96),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1384,(R Z7527 u108 108),Z1384,Z1384⟩,Z2463,Z3725⟩,⟨⟨(R u76 Z529 76),Z5772,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1723,(R Z7835 u104 104),Z1723,Z1723⟩,Z2735,Z4485⟩,⟨⟨(R u76 Z802 76),Z6872,(R u76 Z802 76),(R u76 Z802 76)⟩,Z1923,Z3071,(R (R Z5099 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z5424,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R (R Z1229 u84 84) u87 87) u96 96),Z7186,(R (R (R Z1229 u84 84) u87 87) u96 96),(R (R (R Z1229 u84 84) u87 87) u96 96)⟩,Z2254,Z3519⟩,⟨⟨(R u71 Z331 71),(R (R Z5637 u96 96) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u76 Z1430 76),Z7603,(R u76 Z1430 76),(R u76 Z1430 76)⟩,Z2576,Z3776⟩,⟨⟨(R (R u76 Z595 76) u108 108),Z5848,(R (R u76 Z595 76) u108 108),(R (R u76 Z595 76) u108 108)⟩,Z1759,Z2827,(R Z4978 u127 127)⟩,⟨⟨Z864,Z6893,Z864,Z864⟩,(R u7 Z1992 7),(R u64 (R u62 Z3277 62) 64),(R (R (R Z5124 u20 20) u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5472 u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u121 Z1280 121),(R Z7278 u104 104),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2334,Z3574⟩,⟨⟨(R u65 Z422 65),Z5668,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1554,(R Z7736 u104 104),Z1554,Z1554⟩,Z2640,Z3825⟩,⟨⟨Z653,Z6725,Z653,Z653⟩,(R u99 (R Z1815 u67 67) 99),Z2888,Z5045⟩,⟨⟨(R Z916 u84 84),Z6938,(R Z916 u84 84),(R Z916 u84 84)⟩,(R Z2052 u8 8),Z3355,(R (R Z5151 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),(R Z5519 u96 96),(R (R (R Z166 u8 8) u12 12) u20 20),(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨Z1346,Z7413,Z1346,Z1346⟩,Z2404,Z3663⟩,⟨⟨(R u76 Z480 76),Z5703,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u64 Z1624 64),Z7775,(R u64 Z1624 64),(R u64 Z1624 64)⟩,(R Z2691 u20 20),(R (R (R Z4139 u20 20) u84 84) u96 96)⟩,⟨⟨(R u71 Z739 71),(R Z6835 u108 108),(R u71 Z739 71),(R u71 Z739 71)⟩,(R u99 Z1848 99),(R u121 Z2961 121),(R (R Z5081 u20 20) u84 84)⟩,⟨⟨(R Z1046 u23 23),(R Z7011 u104 104),(R Z1046 u23 23),(R Z1046 u23 23)⟩,(R u121 Z2123 121),Z3415,(R (R Z5184 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z5350 u96 96),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z1124 u94 94) u118 118),Z7135,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,(R u99 Z2230 99),Z3475⟩,⟨⟨Z294,(R Z5615 u96 96),Z294,Z294⟩,⟨Z1390,Z7578,Z1390,Z1390⟩,(R u57 Z2509 57),Z3732⟩,⟨⟨(R Z545 u67 67),Z5784,(R Z545 u67 67),(R Z545 u67 67)⟩,⟨Z1734,(R (R Z7844 u104 104) u108 108),Z1734,Z1734⟩,(R (R Z2744 u54 54) u61 61),Z4716⟩,⟨⟨(R u1 Z817 1),(R Z6878 u108 108),(R u1 Z817 1),(R u1 Z817 1)⟩,Z1931,(R (R (R Z3120 u108 108) u122 122) u128 128),(R (R Z5108 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z5432 u96 96),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1235,Z7225,Z1235,Z1235⟩,(R Z2266 u12 12),Z3545⟩,⟨⟨(R u71 Z363 71),(R Z5648 u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1461,(R Z7629 u108 108),Z1461,Z1461⟩,(R (R Z2585 u54 54) u58 58),Z3784⟩,⟨⟨Z599,Z5858,Z599,Z599⟩,Z1763,(R Z2848 u23 23),(R (R Z4990 u96 96) u127 127)⟩,⟨⟨(R Z887 u20 20),Z6898,(R Z887 u20 20),(R Z887 u20 20)⟩,(R u71 Z2018 71),Z3317,(R (R Z5128 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5497,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1311 u30 30) u58 58),Z7299,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,(R u126 (R u110 Z2380 110) 126),Z3609⟩,⟨⟨(R u65 Z430 65),Z5678,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1574 u15 15) u23 23),Z7740,(R (R Z1574 u15 15) u23 23),(R (R Z1574 u15 15) u23 23)⟩,(R u99 Z2647 99),Z3837⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z6733,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,Z1829,(R (R (R Z2925 u104 104) u118 118) u128 128),(R (R Z5061 u20 20) u84 84)⟩,⟨⟨(R (R Z940 u20 20) u23 23),Z6961,(R (R Z940 u20 20) u23 23),(R (R Z940 u20 20) u23 23)⟩,(R Z2056 u8 8),Z3373,(R (R Z5158 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R Z5558 u127 127),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨Z1363,Z7453,Z1363,Z1363⟩,(R Z2426 u15 15),Z3689⟩,⟨⟨Z491,Z5715,Z491,Z491⟩,⟨(R u99 (R u65 Z1689 65) 99),(R Z7791 u108 108),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,Z2695,(R (R Z4184 u20 20) u84 84)⟩,⟨⟨(R u71 Z746 71),(R Z6844 u108 108),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1871,(R u57 Z3029 57),(R (R Z5086 u20 20) u84 84)⟩,⟨⟨Z1067,(R Z7029 u104 104),Z1067,Z1067⟩,Z2136,Z3425,(R (R (R Z5189 u20 20) u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5406,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1128 u94 94) u118 118),Z7146,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,(R Z2238 u108 108),Z3495⟩,⟨⟨Z298,(R Z5625 u96 96),Z298,Z298⟩,⟨Z1394,Z7591,Z1394,Z1394⟩,(R u121 Z2538 121),Z3750⟩,⟨⟨(R u76 Z577 76),Z5800,(R u76 Z577 76),(R u76 Z577 76)⟩,Z1744,Z2764,(R (R Z4911 u20 20) u84 84)⟩,⟨⟨(R u65 Z845 65),Z6885,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1957,(R u64 Z3220 64),(R (R (R Z5116 u20 20) u84 84) u96 96)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5437 u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u121 Z1265 121),(R Z7253 u108 108),(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2310,Z3550⟩,⟨⟨(R Z386 u104 104),(R (R Z5652 u96 96) u127 127),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1487,(R Z7656 u108 108),Z1487,Z1487⟩,(R (R Z2608 u118 118) u122 122),Z3799⟩,⟨⟨Z631,Z5869,Z631,Z631⟩,(R u99 Z1797 99),Z2852,Z5010⟩,⟨⟨Z908,Z6911,Z908,Z908⟩,(R u71 Z2023 71),Z3322,(R (R (R Z5137 u20 20) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5509 u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1322,Z7353,Z1322,Z1322⟩,(R u126 (R u110 Z2388 110) 126),Z3627⟩,⟨⟨Z459,(R Z5686 u127 127),Z459,Z459⟩,⟨(R (R (R Z1601 u87 87) u96 96) u127 127),Z7746,(R (R (R Z1601 u87 87) u96 96) u127 127),(R (R (R Z1601 u87 87) u96 96) u127 127)⟩,(R u99 Z2656 99),Z3861⟩,⟨⟨Z683,Z6746,Z683,Z683⟩,Z1833,(R (R (R Z2930 u104 104) u118 118) u128 128),(R (R Z5067 u20 20) u84 84)⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),Z6993,(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,(R u57 Z2091 57),Z3382,(R (R Z5170 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5576 u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1370,(R Z7463 u104 104),Z1370,Z1370⟩,Z2449,Z3694⟩,⟨⟨(R Z517 u12 12),Z5741,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z7804 u108 108),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,Z2703,Z4364⟩,⟨⟨Z754,Z6857,Z754,Z754⟩,Z1894,(R u57 Z3034 57),(R (R Z5090 u20 20) u84 84)⟩,⟨⟨Z1074,Z7060,Z1074,Z1074⟩,(R (R Z2157 u46 46) u58 58),Z3441,(R Z5244 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5419,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1204 u20 20) u23 23),(R (R Z7163 u104 104) u108 108),(R (R Z1204 u20 20) u23 23),(R (R Z1204 u20 20) u23 23)⟩,Z2247,Z3503⟩,⟨⟨(R u71 Z320 71),(R Z5633 u96 96),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1407,Z7595,Z1407,Z1407⟩,(R u121 Z2547 121),Z3756⟩,⟨⟨(R u76 Z584 76),Z5826,(R u76 Z584 76),(R u76 Z584 76)⟩,Z1752,(R (R Z2770 u118 118) u125 125),(R Z4953 u96 96)⟩,⟨⟨(R u65 Z853 65),Z6889,(R u65 Z853 65),(R u65 Z853 65)⟩,Z1977,(R u64 (R u62 Z3267 62) 64),(R (R (R Z5120 u20 20) u84 84) u96 96)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5441 u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u121 Z1274 121),Z7263,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u110 Z2325 110),Z3568⟩,⟨⟨(R u1 Z398 1),Z5661,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z7701 u108 108),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,Z2613,Z3809⟩,⟨⟨Z647,Z6713,Z647,Z647⟩,(R u99 Z1805 99),(R (R Z2877 u87 87) u127 127),Z5022⟩,⟨⟨(R Z912 u84 84),Z6924,(R Z912 u84 84),(R Z912 u84 84)⟩,Z2041,Z3339,(R (R Z5146 u20 20) u84 84)⟩⟩,⟨⟨⟨Z141,(R Z5514 u96 96),Z141,Z141⟩,⟨(R Z1338 u122 122),(R Z7372 u104 104),(R Z1338 u122 122),(R Z1338 u122 122)⟩,(R u126 (R u110 Z2394 110) 126),Z3637⟩,⟨⟨(R u76 Z470 76),Z5696,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1611,(R Z7761 u104 104),Z1611,Z1611⟩,Z2666,Z3881⟩,⟨⟨(R u110 Z696 110),(R Z6774 u104 104),(R u110 Z696 110),(R u110 Z696 110)⟩,Z1837,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R Z5075 u20 20) u84 84) u96 96)⟩,⟨⟨(R (R Z969 u67 67) u87 87),Z6999,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,(R u121 Z2115 121),Z3388,(R (R Z5176 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5596 u96 96),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1377,Z7503,Z1377,Z1377⟩,(R Z2453 u127 127),Z3712⟩,⟨⟨(R u76 Z522 76),(R Z5752 u127 127),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u65 Z1704 65),(R Z7812 u108 108),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R Z2715 u84 84),(R Z4443 u96 96)⟩,⟨⟨(R (R (R Z780 u8 8) u12 12) u15 15),Z6861,(R (R (R Z780 u8 8) u12 12) u15 15),(R (R (R Z780 u8 8) u12 12) u15 15)⟩,Z1914,(R u121 Z3058 121),(R (R Z5095 u20 20) u84 84)⟩,⟨⟨Z1079,Z7074,Z1079,Z1079⟩,(R u110 Z2167 110),Z3454,Z5301⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5345 u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1105,(R Z7102 u104 104),Z1105,Z1105⟩,Z2196,Z3471⟩,⟨⟨(R Z270 u8 8),(R (R Z5607 u96 96) u127 127),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1386,(R Z7535 u108 108),Z1386,Z1386⟩,Z2472,Z3726⟩,⟨⟨Z531,(R Z5773 u127 127),Z531,Z531⟩,⟨Z1724,(R Z7837 u108 108),Z1724,Z1724⟩,(R (R Z2740 u54 54) u61 61),Z4508⟩,⟨⟨(R Z808 u96 96),(R (R Z6874 u104 104) u108 108),(R Z808 u96 96),(R Z808 u96 96)⟩,Z1924,Z3091,(R (R Z5100 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5425,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u96 96),Z7200,(R (R (R Z1230 u84 84) u87 87) u96 96),(R (R (R Z1230 u84 84) u87 87) u96 96)⟩,Z2256,Z3521⟩,⟨⟨(R (R u71 (R Z333 u67 67) 71) u87 87),(R (R Z5642 u96 96) u127 127),(R (R u71 (R Z333 u67 67) 71) u87 87),(R (R u71 (R Z333 u67 67) 71) u87 87)⟩,⟨(R u76 Z1436 76),(R Z7607 u104 104),(R u76 Z1436 76),(R u76 Z1436 76)⟩,(R (R Z2581 u54 54) u58 58),Z3780⟩,⟨⟨(R (R u76 Z596 76) u108 108),(R Z5849 u127 127),(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,Z1760,Z2830,(R Z4979 u96 96)⟩,⟨⟨Z882,Z6895,Z882,Z882⟩,(R u7 Z1993 7),(R u64 (R u62 Z3278 62) 64),(R (R (R Z5125 u20 20) u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5480 u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1282,(R (R Z7283 u104 104) u108 108),Z1282,Z1282⟩,Z2336,Z3579⟩,⟨⟨(R u65 Z424 65),Z5670,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1557,(R Z7737 u108 108),Z1557,Z1557⟩,(R u99 Z2642 99),Z3830⟩,⟨⟨Z654,(R Z6726 u104 104),Z654,Z654⟩,(R u99 (R Z1816 u67 67) 99),(R u64 Z2895 64),(R Z5055 u127 127)⟩,⟨⟨Z917,(R Z6941 u104 104),Z917,Z917⟩,(R Z2053 u8 8),Z3357,(R (R Z5152 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z5531 u127 127),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1347,(R Z7440 u108 108),Z1347,Z1347⟩,Z2407,Z3665⟩,⟨⟨(R u76 Z481 76),(R Z5704 u127 127),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1659,(R Z7783 u108 108),Z1659,Z1659⟩,(R Z2692 u20 20),(R (R (R Z4140 u20 20) u84 84) u96 96)⟩,⟨⟨(R u71 Z740 71),Z6839,(R u71 Z740 71),(R u71 Z740 71)⟩,(R u99 Z1854 99),(R u121 Z2962 121),(R (R Z5082 u20 20) u84 84)⟩,⟨⟨(R Z1049 u23 23),(R Z7012 u108 108),(R Z1049 u23 23),(R Z1049 u23 23)⟩,(R u121 Z2125 121),Z3417,(R (R (R Z5186 u20 20) u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5351 u96 96) u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1125 u118 118),Z7137,(R Z1125 u118 118),(R Z1125 u118 118)⟩,(R u99 Z2232 99),Z3488⟩,⟨⟨Z295,(R (R Z5616 u96 96) u127 127),Z295,Z295⟩,⟨Z1391,(R Z7584 u108 108),Z1391,Z1391⟩,(R u57 Z2512 57),Z3733⟩,⟨⟨(R u76 Z573 76),Z5786,(R u76 Z573 76),(R u76 Z573 76)⟩,Z1735,Z2757,(R Z4732 u127 127)⟩,⟨⟨(R u1 Z823 1),(R Z6879 u108 108),(R u1 Z823 1),(R u1 Z823 1)⟩,Z1937,(R (R Z3121 u108 108) u122 122),(R (R Z5113 u20 20) u84 84)⟩⟩,⟨⟨⟨Z35,(R Z5433 u96 96),Z35,Z35⟩,⟨(R u57 Z1239 57),(R Z7244 u108 108),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R Z2267 u12 12),Z3546⟩,⟨⟨(R u71 Z365 71),(R (R Z5649 u96 96) u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1469 u30 30) u61 61),Z7634,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,Z2590,Z3786⟩,⟨⟨Z609,Z5864,Z609,Z609⟩,Z1764,(R Z2849 u23 23),Z4996⟩,⟨⟨Z895,Z6899,Z895,Z895⟩,(R u71 Z2019 71),Z3318,(R (R Z5131 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5498 u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z7302 u104 104),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,(R u126 (R u110 Z2382 110) 126),Z3611⟩,⟨⟨(R u65 Z431 65),(R Z5679 u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1578 u15 15) u23 23),Z7742,(R (R Z1578 u15 15) u23 23),(R (R Z1578 u15 15) u23 23)⟩,(R u99 Z2649 99),Z3839⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z6739,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,Z1830,(R (R Z2926 u118 118) u128 128),(R (R Z5062 u20 20) u84 84)⟩,⟨⟨(R (R Z942 u20 20) u23 23),Z6973,(R (R Z942 u20 20) u23 23),(R (R Z942 u20 20) u23 23)⟩,Z2083,Z3375,(R (R Z5163 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5566,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1364,(R Z7456 u104 104),Z1364,Z1364⟩,Z2434,Z3690⟩,⟨⟨Z493,Z5730,Z493,Z493⟩,⟨(R u65 Z1692 65),(R Z7792 u108 108),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2697,(R (R (R Z4187 u20 20) u84 84) u127 127)⟩,⟨⟨(R u71 Z748 71),Z6848,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1873,(R u57 Z3031 57),(R (R (R Z5087 u20 20) u84 84) u127 127)⟩,⟨⟨(R Z1070 u87 87),(R Z7031 u108 108),(R Z1070 u87 87),(R Z1070 u87 87)⟩,Z2140,Z3427,(R (R (R Z5191 u20 20) u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5414 u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1182,(R Z7147 u104 104),Z1182,Z1182⟩,Z2243,Z3498⟩,⟨⟨(R u7 Z310 7),(R Z5630 u96 96),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1395,(R Z7592 u104 104),Z1395,Z1395⟩,(R u121 Z2541 121),Z3753⟩,⟨⟨(R u76 Z578 76),(R Z5801 u127 127),(R u76 Z578 76),(R u76 Z578 76)⟩,Z1746,(R (R Z2766 u118 118) u125 125),(R (R Z4919 u20 20) u84 84)⟩,⟨⟨(R u65 Z847 65),Z6886,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u110 Z1959 110),Z3231,(R (R (R Z5117 u20 20) u84 84) u96 96)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5438 u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u121 Z1268 121),Z7255,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R (R Z2316 u46 46) u61 61),Z3551⟩,⟨⟨Z387,Z5655,Z387,Z387⟩,⟨Z1490,Z7689,Z1490,Z1490⟩,(R Z2610 u122 122),Z3800⟩,⟨⟨Z635,(R Z5870 u127 127),Z635,Z635⟩,(R u99 Z1799 99),Z2854,Z5012⟩,⟨⟨Z909,(R Z6912 u104 104),Z909,Z909⟩,Z2032,Z3323,(R (R Z5138 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5510 u96 96),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1328,(R Z7358 u108 108),Z1328,Z1328⟩,(R u126 (R u110 Z2390 110) 126),Z3632⟩,⟨⟨(R Z461 u12 12),Z5690,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R (R Z1603 u87 87) u96 96) u127 127),(R Z7754 u104 104),(R (R (R Z1603 u87 87) u96 96) u127 127),(R (R (R Z1603 u87 87) u96 96) u127 127)⟩,(R u99 Z2658 99),Z3866⟩,⟨⟨(R u110 Z685 110),Z6747,(R u110 Z685 110),(R u110 Z685 110)⟩,Z1834,(R u57 Z2945 57),(R (R Z5071 u20 20) u84 84)⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),Z6995,(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,(R u57 Z2093 57),Z3384,(R (R (R Z5171 u20 20) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5586 u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1372,(R Z7483 u108 108),Z1372,Z1372⟩,(R Z2450 u127 127),Z3696⟩,⟨⟨(R (R Z518 u12 12) u15 15),Z5745,(R (R Z518 u12 12) u15 15),(R (R Z518 u12 12) u15 15)⟩,⟨(R u99 (R u65 Z1700 65) 99),(R (R Z7808 u104 104) u108 108),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,Z2704,Z4416⟩,⟨⟨Z758,(R Z6858 u104 104),Z758,Z758⟩,Z1895,(R u121 Z3046 121),(R (R Z5091 u20 20) u84 84)⟩,⟨⟨(R Z1075 u87 87),(R Z7063 u104 104),(R Z1075 u87 87),(R Z1075 u87 87)⟩,(R (R Z2159 u46 46) u58 58),Z3443,(R (R Z5246 u96 96) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5420,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R Z1205 u8 8) u20 20) u23 23),(R Z7164 u104 104),(R (R (R Z1205 u8 8) u20 20) u23 23),(R (R (R Z1205 u8 8) u20 20) u23 23)⟩,Z2248,Z3505⟩,⟨⟨(R u71 Z322 71),(R Z5634 u96 96),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1418 u12 12) u20 20),Z7596,(R (R Z1418 u12 12) u20 20),(R (R Z1418 u12 12) u20 20)⟩,(R u121 Z2548 121),Z3757⟩,⟨⟨(R u76 Z586 76),(R Z5837 u127 127),(R u76 Z586 76),(R u76 Z586 76)⟩,Z1753,(R Z2771 u125 125),Z4959⟩,⟨⟨(R u65 Z854 65),Z6890,(R u65 Z854 65),(R u65 Z854 65)⟩,(R u7 Z1981 7),(R u64 (R u62 Z3268 62) 64),(R (R (R Z5121 u20 20) u84 84) u96 96)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5453 u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u121 Z1276 121),Z7266,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u110 Z2326 110),Z3569⟩,⟨⟨(R u65 Z415 65),Z5663,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z7708 u108 108),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,Z2620,Z3822⟩,⟨⟨Z650,Z6715,Z650,Z650⟩,(R u99 Z1808 99),Z2878,Z5027⟩,⟨⟨(R Z913 u84 84),(R Z6927 u104 104),(R Z913 u84 84),(R Z913 u84 84)⟩,Z2042,Z3351,(R (R (R Z5147 u20 20) u84 84) u127 127)⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),(R Z5515 u96 96),(R (R (R Z162 u8 8) u12 12) u20 20),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z7373 u108 108),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,(R u110 Z2396 110),Z3641⟩,⟨⟨Z472,Z5698,Z472,Z472⟩,⟨Z1612,Z7766,Z1612,Z1612⟩,Z2669,Z4080⟩,⟨⟨(R Z699 u94 94),Z6808,(R Z699 u94 94),(R Z699 u94 94)⟩,Z1838,(R u121 Z2955 121),(R (R Z5077 u20 20) u84 84)⟩,⟨⟨Z1023,Z7001,Z1023,Z1023⟩,(R u121 Z2117 121),Z3390,(R (R (R Z5177 u20 20) u84 84) u127 127)⟩⟩,⟨⟨⟨Z247,(R (R Z5597 u96 96) u127 127),Z247,Z247⟩,⟨Z1378,Z7513,Z1378,Z1378⟩,Z2454,Z3713⟩,⟨⟨(R u76 Z523 76),Z5754,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1712,(R Z7813 u108 108),Z1712,Z1712⟩,(R Z2716 u84 84),(R Z4464 u96 96)⟩,⟨⟨(R (R (R Z783 u8 8) u12 12) u15 15),Z6862,(R (R (R Z783 u8 8) u12 12) u15 15),(R (R (R Z783 u8 8) u12 12) u15 15)⟩,Z1919,(R u121 Z3059 121),(R (R Z5096 u20 20) u84 84)⟩,⟨⟨Z1082,(R Z7077 u104 104),Z1082,Z1082⟩,Z2171,Z3456,(R Z5311 u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21077 ok21077)
