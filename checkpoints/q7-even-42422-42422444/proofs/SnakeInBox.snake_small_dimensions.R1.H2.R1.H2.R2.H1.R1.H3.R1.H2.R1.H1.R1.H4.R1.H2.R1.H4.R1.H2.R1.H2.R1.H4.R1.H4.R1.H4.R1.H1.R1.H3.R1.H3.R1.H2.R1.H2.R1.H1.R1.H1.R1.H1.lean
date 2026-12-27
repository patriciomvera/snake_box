import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s39298 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3309935) (lf 12751192096) (lf 90117)) (node (lf 2886000675) (lf 128650914381864) (lf 2886000675) (lf 2886000675)) (node (lf 1613893) (lf 1130485978969063432) (lf 1613893) (lf 1613893)) (node (lf 1603336999258325028) (lf 6125057697579801018376) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 221195) (lf 981884783653765174) (lf 7453367402570055188518) (lf 221195)) (node (lf 1400875) (lf 98964100153396) (lf 1400875) (lf 1400875)) (node (lf 129207314800843) (lf 16442884116) (lf 129207314800843) (lf 129207314800843)) (node (lf 974947) (lf 7010456379322219577356) (lf 974947) (lf 974947))) (node (node (lf 1812111379) (lf 1008892084880736284) (lf 1812111379) (lf 1812111379)) (node (lf 26941055115281) (lf 8855355991966666555450) (lf 26941055115281) (lf 26941055115281)) (node (lf 117112149942421) (lf 1130511269615927332) (lf 117112149942421) (lf 117112149942421)) (node (lf 3293449) (lf 693635708623208468) (lf 3293449) (lf 3293449))) (node (node (lf 50031738724379) (lf 98960878764072) (lf 50031738724379) (lf 50031738724379)) (node (lf 9076653869361651925142) (lf 1053954471044661324) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956933029675210) (lf 16443277380) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3359035) (lf 7231952421693516349462) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1204359) (lf 3416479) (lf 7305658340891777351716) (lf 1204359)) (node (lf 55528894308389) (lf 837764096744439852) (lf 55528894308389) (lf 55528894308389)) (node (lf 125908377182341) (lf 1130514566271811592) (lf 125908377182341) (lf 125908377182341)) (node (lf 16577781959) (lf 7969741112153366380552) (lf 16577781959) (lf 16577781959))) (node (node (lf 86321394720901) (lf 1105992) (lf 7969822198936891752496) (lf 86321394720901)) (node (lf 129205167055019) (lf 1026919679140855860) (lf 129205167055019) (lf 129205167055019)) (node (lf 121509793800333) (lf 1130511268676403222) (lf 121509793800333) (lf 121509793800333)) (node (lf 2056419) (lf 972854491231813644) (lf 2056419) (lf 2056419))) (node (node (lf 46732801122309) (lf 7527091322972686172188) (lf 46732801122309) (lf 46732801122309)) (node (lf 3959857203) (lf 125356808634426) (lf 3959857203) (lf 3959857203)) (node (lf 103367511405016791359471638) (lf 1130511269750145062) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3277079) (lf 891794094777696276) (lf 3277079) (lf 3277079))) (node (node (lf 8043492070650799079562) (lf 1053942375476805672) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1531963) (lf 1026937271326900308) (lf 1531963) (lf 1531963)) (node (lf 1826911) (lf 16443441240) (lf 1826911) (lf 1826911)) (node (lf 3227975) (lf 882790193923620890) (lf 3227975) (lf 3227975)))) (node (node (node (lf 2483134469) (lf 10470088732) (lf 7453313358275015016484) (lf 2483134469)) (node (lf 1026919682631049348) (lf 8855401020266358947884) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 118211393151171) (lf 1130494775330652172) (lf 118211393151171) (lf 118211393151171)) (node (lf 1630361895557480490) (lf 8781478916191355863048) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 385055) (lf 1053962168901124186) (lf 8191246182614638837816) (lf 385055)) (node (lf 1351106279510409228) (lf 100063611781174) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14966972615) (lf 1130511268944838682) (lf 14966972615) (lf 14966972615)) (node (lf 7986667575) (lf 7231889365801174908940) (lf 7986667575) (lf 7986667575))) (node (node (lf 10256632915856606773254) (lf 8486421093999130017820) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1387139475112869908) (lf 1053958868151468104) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 9076798002144061472918) (lf 16443064362) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3195173) (lf 7231916391796985692180) (lf 3195173) (lf 3195173))) (node (node (lf 86321998758028) (lf 125351037042728) (lf 86321998758028) (lf 86321998758028)) (node (lf 34638576148527) (lf 126458199326806) (lf 34638576148527) (lf 34638576148527)) (node (lf 1008928926708908190) (lf 7231754255613330292744) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3424597) (lf 101165404979226) (lf 3424597) (lf 3424597)))) (node (node (node (lf 188423) (lf 94567060668460) (lf 6789167522324991524902) (lf 188423)) (node (lf 1035927981061849222) (lf 11543707692) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 50032947060803) (lf 137998641659924) (lf 50032947060803) (lf 50032947060803)) (node (lf 13503516619794991923246) (lf 6272559594774731063308) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1695903) (lf 15704342535) (lf 8781560015069509140550) (lf 1695903)) (node (lf 7449468971) (lf 8486511180285328752694) (lf 7449468971) (lf 7449468971)) (node (lf 14698602707) (lf 138001997414432) (lf 14698602707) (lf 14698602707)) (node (lf 211114286514272) (lf 8781532961585907662860) (lf 211114286514272) (lf 211114286514272))) (node (node (lf 12416376969) (lf 125354795368476) (lf 12416376969) (lf 12416376969)) (node (lf 65425170161703) (lf 1053968763756265544) (lf 65425170161703) (lf 65425170161703)) (node (lf 15101272277) (lf 1130534360165761072) (lf 15101272277) (lf 15101272277)) (node (lf 3211569) (lf 6125012669280108625942) (lf 3211569) (lf 3211569))) (node (node (lf 10671579287) (lf 116556286296104) (lf 10671579287) (lf 10671579287)) (node (lf 12752191664) (lf 128657893703776) (lf 12752191664) (lf 12752191664)) (node (lf 7181475939) (lf 6272568599774962565128) (lf 7181475939) (lf 7181475939)) (node (lf 3375461) (lf 11006148640) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 548871) (lf 3424627) (lf 13288128544) (lf 548871)) (node (lf 15235063971) (lf 6715425585324827770924) (lf 15235063971) (lf 15235063971)) (node (lf 55531042054213) (lf 1130493675550572552) (lf 55531042054213) (lf 55531042054213)) (node (lf 15369789605) (lf 7231862342004387381256) (lf 15369789605) (lf 15369789605))) (node (node (lf 1269899) (lf 100064887242806) (lf 118758396592166) (lf 1269899)) (node (lf 58827831861283) (lf 112162266251316) (lf 58827831861283) (lf 58827831861283)) (node (lf 8634058124478226456714) (lf 1130525562193559572) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 811059) (lf 84671790792716) (lf 811059) (lf 811059))) (node (node (lf 10403094675) (lf 6641602571436743295004) (lf 10403094675) (lf 10403094675)) (node (lf 11216124826914795126800) (lf 8855392020763685584954) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 121510330671253) (lf 16443015204) (lf 121510330671253) (lf 121510330671253)) (node (lf 3260685) (lf 6789095454835348815892) (lf 3260685) (lf 3260685))) (node (node (lf 85232590831888008332066826) (lf 981883680853491752) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1515577) (lf 8265105231896812109908) (lf 1515577) (lf 1515577)) (node (lf 9224371956382669815962) (lf 1103512763743715396) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3506491) (lf 107762206408726) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1335435) (lf 774704907143184412) (lf 8191102056431446442020) (lf 1335435)) (node (lf 88255274414894044227608580) (lf 963864884029227052) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1026937276495052932) (lf 1130522262853320712) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 9076870067985174806694) (lf 7010528434717234380808) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 112711552868493) (lf 13691314252) (lf 7305793455477668479024) (lf 112711552868493)) (node (lf 8633913991695816810634) (lf 128654940913716) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 990904631520952460) (lf 16845553686) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1859763) (lf 6789140486433576091660) (lf 1859763) (lf 1859763))) (node (node (lf 117108525670547) (lf 819740902141902876) (lf 117108525670547) (lf 117108525670547)) (node (lf 12148170915) (lf 128655343566906) (lf 12148170915) (lf 12148170915)) (node (lf 135804653084887) (lf 16845684774) (lf 135804653084887) (lf 135804653084887)) (node (lf 3195163) (lf 6272631656766815633428) (lf 3195163) (lf 3195163))) (node (node (lf 1286173) (lf 954865381221548072) (lf 1286173) (lf 1286173)) (node (lf 1414164371814629402) (lf 1053958869091172436) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 12913153249393756454942) (lf 16846274670) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3408201) (lf 999883785980084250) (lf 3408201) (lf 3408201)))) (node (node (node (lf 10000343173) (lf 117656804573224) (lf 8781478931584518651940) (lf 10000343173)) (node (lf 56628540153895) (lf 981879284820557868) (lf 56628540153895) (lf 56628540153895)) (node (lf 963883583311200390) (lf 1130507969470382092) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1126030764498763946) (lf 108860778528776) (lf 1126030764498763946) (lf 1126030764498763946))) (node (node (lf 1187979) (lf 1053965467436007520) (lf 130854232637496) (lf 1187979)) (node (lf 97318390243469) (lf 8265096208204882935862) (lf 97318390243469) (lf 97318390243469)) (node (lf 1728595) (lf 1130522264061280282) (lf 1728595) (lf 1728595)) (node (lf 135805122822326) (lf 7969759128750899150860) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 84023517546408279781031942) (lf 954848890963263516) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 99517816152213) (lf 1008923970718318664) (lf 99517816152213) (lf 99517816152213)) (node (lf 48934106603593) (lf 1130525563669954602) (lf 48934106603593) (lf 48934106603593)) (node (lf 3260711) (lf 101165002326036) (lf 3260711) (lf 3260711))) (node (node (lf 120956816359564) (lf 954875276826345512) (lf 120956816359564) (lf 120956816359564)) (node (lf 1432179320012783646) (lf 14362280022) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 6510338137) (lf 5682263782215928414216) (lf 6510338137) (lf 6510338137)) (node (lf 3359063) (lf 107762474844186) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1237127) (lf 11543863340) (lf 6789194543922755797030) (lf 1237127)) (node (lf 31338833174565) (lf 8264961099116549947444) (lf 31338833174565) (lf 31338833174565)) (node (lf 58829979607107) (lf 1130494775867523092) (lf 58829979607107) (lf 58829979607107)) (node (lf 132507192058063) (lf 7305577262904345001996) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1140957193) (lf 16107233392) (lf 8191327255104513048646) (lf 1140957193)) (node (lf 11879702699) (lf 8634112154473037873206) (lf 11879702699) (lf 11879702699)) (node (lf 14698569875) (lf 138003608223776) (lf 14698569875) (lf 14698569875)) (node (lf 3219847) (lf 8191246158425383026700) (lf 3219847) (lf 3219847))) (node (node (lf 14563844233) (lf 1053928082765594652) (lf 14563844233) (lf 14563844233)) (node (lf 105015777091763) (lf 16107044936) (lf 105015777091763) (lf 105015777091763)) (node (lf 52232909840411) (lf 16443179064) (lf 52232909840411) (lf 52232909840411)) (node (lf 3375413) (lf 10066591766) (lf 3375413) (lf 3375413))) (node (node (lf 14966579351) (lf 14362001448) (lf 14966579351) (lf 14966579351)) (node (lf 5033730115) (lf 1053967665184194660) (lf 5033730115) (lf 5033730115)) (node (lf 15504023779) (lf 8781325793804024987656) (lf 15504023779) (lf 15504023779)) (node (lf 3506533) (lf 11140382752) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 548883) (lf 3408249) (lf 14496235552) (lf 548883)) (node (lf 12013887651) (lf 810742498980167724) (lf 12013887651) (lf 12013887651)) (node (lf 97926681079912863791333380) (lf 1103478674856214536) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 61029808136231) (lf 7969732104954111623176) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 24740152582149) (lf 102263642062906) (lf 7453313361573549899818) (lf 24740152582149)) (node (lf 90068884532267569981440010) (lf 954862085102796852) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 42336231399437) (lf 1103472078725873686) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056437) (lf 747674506507845644) (lf 2056437) (lf 2056437))) (node (node (lf 12013723795) (lf 774704905868115996) (lf 12013723795) (lf 12013723795)) (node (lf 16174686383) (lf 963872582892437562) (lf 16174686383) (lf 16174686383)) (node (lf 9003002017000365523092) (lf 1130525563267301412) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3244303) (lf 84672327663636) (lf 3244303) (lf 3244303))) (node (node (lf 102815008792731) (lf 98964099989544) (lf 102815008792731) (lf 102815008792731)) (node (lf 66524279119913) (lf 117661971955796) (lf 66524279119913) (lf 66524279119913)) (node (lf 14832853149) (lf 16845946950) (lf 14832853149) (lf 14832853149)) (node (lf 3277119) (lf 118757322850326) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1597603) (lf 85771235688476) (lf 7010528450110397169700) (lf 1597603)) (node (lf 125906229502117) (lf 11543314476) (lf 125906229502117) (lf 125906229502117)) (node (lf 47833655337027) (lf 1130484879725854732) (lf 47833655337027) (lf 47833655337027)) (node (lf 1966310) (lf 8781415865796572561416) (lf 1966310) (lf 1966310))) (node (node (lf 112711552966797) (lf 116557561659476) (lf 8781541988576371720240) (lf 112711552966797)) (node (lf 26941055131685) (lf 8043618185729653817398) (lf 26941055131685) (lf 26941055131685)) (node (lf 6375989323) (lf 137999044313114) (lf 6375989323) (lf 6375989323)) (node (lf 2007253) (lf 90169349013516) (lf 2007253) (lf 2007253))) (node (node (lf 14295474325) (lf 8043618171436002656284) (lf 14295474325) (lf 14295474325)) (node (lf 12282388627) (lf 963882476215304264) (lf 12282388627) (lf 12282388627)) (node (lf 118211661586583) (lf 1130534359494672422) (lf 118211661586583) (lf 118211661586583)) (node (lf 3473693) (lf 90169885884436) (lf 3473693) (lf 3473693))) (node (node (lf 18143888187405) (lf 1035930175722176552) (lf 18143888187405) (lf 18143888187405)) (node (lf 105015911211163) (lf 8634058128869695373398) (lf 105015911211163) (lf 105015911211163)) (node (lf 123710025195679) (lf 5460866824533992112136) (lf 123710025195679) (lf 123710025195679)) (node (lf 3260747) (lf 8191093043734633545754) (lf 3260747) (lf 3260747)))) (node (node (node (lf 11074117765) (lf 126450682626059) (lf 7969876235535350530084) (lf 11074117765)) (node (lf 88858040197222780681601030) (lf 1008900882584829996) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8486466157489704943750) (lf 16442818572) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 62129856929895) (lf 118756383326216) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1695889) (lf 15033171979) (lf 7969885257028256448574) (lf 1695889)) (node (lf 96768634421388) (lf 116560447045686) (lf 96768634421388) (lf 96768634421388)) (node (lf 5704933395) (lf 137999715434528) (lf 5704933395) (lf 5704933395)) (node (lf 2056411) (lf 7231952416195958210572) (lf 2056411) (lf 2056411))) (node (node (lf 14429708439) (lf 963856090218020892) (lf 14429708439) (lf 14429708439)) (node (lf 1098977826827436180) (lf 14362001480) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 66526426882121) (lf 1130511270421233712) (lf 66526426882121) (lf 66526426882121)) (node (lf 3162411) (lf 108861583835156) (lf 3162411) (lf 3162411))) (node (node (lf 4228128799) (lf 13690830888) (lf 4228128799) (lf 4228128799)) (node (lf 12819325087) (lf 126458467762266) (lf 12819325087) (lf 12819325087)) (node (lf 123710025212121) (lf 6272559592575707807752) (lf 123710025212121) (lf 123710025212121)) (node (lf 3440987) (lf 111061009776666) (lf 3440987) (lf 3440987)))) (node (node (node (lf 40134926016521) (lf 98965375615028) (lf 7231952430489609371686) (lf 40134926016521)) (node (lf 31338833174537) (lf 819754096281436212) (lf 31338833174537) (lf 31338833174537)) (node (lf 99740291233317385788735498) (lf 1130504671472320532) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1080995317913796814) (lf 5682272791614206427148) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 3288473609) (lf 1106040) (lf 122060286967896) (lf 3288473609)) (node (lf 11745452199) (lf 131953610063926) (lf 11745452199) (lf 11745452199)) (node (lf 48933972254741) (lf 1103475378200330276) (lf 48933972254741) (lf 48933972254741)) (node (lf 3285391) (lf 8781559983183671934988) (lf 3285391) (lf 3285391))) (node (node (lf 118757323341960) (lf 810742494416699432) (lf 118757323341960) (lf 118757323341960)) (node (lf 101717107859607) (lf 954875279242330188) (lf 101717107859607) (lf 101717107859607)) (node (lf 1558295504352788506) (lf 1130511271360757822) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3506485) (lf 7453223278585886048278) (lf 3506485) (lf 3506485))) (node (node (lf 10625756950164884652048) (lf 1026943867054456872) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 14161584323) (lf 128658296356966) (lf 14161584323) (lf 14161584323)) (node (lf 15772475619) (lf 7231817306008113594376) (lf 15772475619) (lf 15772475619)) (node (lf 3391851) (lf 855780690384781344) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 1138821) (lf 3506553) (lf 6272640672762163413028) (lf 1138821)) (node (lf 29139809902627) (lf 100067101294636) (lf 29139809902627) (lf 29139809902627)) (node (lf 125908377182403) (lf 1103489669972656136) (lf 125908377182403) (lf 125908377182403)) (node (lf 15504007335) (lf 6789149491433807593480) (lf 15504007335) (lf 15504007335))) (node (node (lf 80999653353768227677749252) (lf 117656804573256) (lf 107763548586026) (lf 80999653353768227677749252)) (node (lf 102815948431523) (lf 981883682867068980) (lf 102815948431523) (lf 102815948431523)) (node (lf 182524098150412) (lf 1130500273559961622) (lf 182524098150412) (lf 182524098150412)) (node (lf 2056439) (lf 882782497342226444) (lf 2056439) (lf 2056439))) (node (node (lf 7748434236364146507923) (lf 7822230220953321111580) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16174686353) (lf 119859250413626) (lf 16174686353) (lf 16174686353)) (node (lf 52232775720983) (lf 1130500274633703462) (lf 52232775720983) (lf 52232775720983)) (node (lf 3195157) (lf 765693303332274196) (lf 3195157) (lf 3195157))) (node (node (lf 120409073885339) (lf 963870381587218472) (lf 120409073885339) (lf 120409073885339)) (node (lf 12416639157) (lf 8486511196778003169364) (lf 12416639157) (lf 12416639157)) (node (lf 14832804045) (lf 16845979722) (lf 14832804045) (lf 14832804045)) (node (lf 3178821) (lf 747682203089240090) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1409359877) (lf 1008892087766876188) (lf 7305703376888051138596) (lf 1409359877)) (node (lf 1026919682631049378) (lf 8412670155297269645356) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 98531217785703672605851654) (lf 134699569905676) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61030076604459) (lf 7969786148149640167432) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 7527046286980976582794) (lf 1008923973335646294) (lf 7305793459875714990136) (lf 7527046286980976582794)) (node (lf 11068262641749675245580) (lf 837769594302578742) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 7449862223) (lf 1130496975293464602) (lf 7449862223) (lf 7449862223)) (node (lf 8121147479) (lf 7231871351402665394188) (lf 8121147479) (lf 8121147479))) (node (node (lf 117108525670533) (lf 981870486714122268) (lf 117108525670533) (lf 117108525670533)) (node (lf 1482805) (lf 13690830920) (lf 1482805) (lf 1482805)) (node (lf 9076798002144061571270) (lf 1103489672254357546) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3211553) (lf 6789167512429386874900) (lf 3211553) (lf 3211553))) (node (node (lf 86322065875085) (lf 112155286896680) (lf 86322065875085) (lf 86322065875085)) (node (lf 1126004372998013082) (lf 1008923972329013334) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 122610245099679) (lf 6124949611188743929864) (lf 122610245099679) (lf 122610245099679)) (node (lf 3457357) (lf 7231889373497756303386) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13221798021) (lf 327691) (lf 118758262374436) (lf 13221798021)) (node (lf 88859811120685952352403462) (lf 126455380754476) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933166948361) (lf 1130534357749841932) (lf 48933166948361) (lf 48933166948361)) (node (lf 61030076833871) (lf 8781623031379431981064) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1302663) (lf 15301640199) (lf 118760409858116) (lf 1302663)) (node (lf 4228259887) (lf 117659958689846) (lf 4228259887) (lf 4228259887)) (node (lf 14430150867) (lf 138001057775648) (lf 14430150867) (lf 14430150867)) (node (lf 16779215068) (lf 8191183108030599725068) (lf 16779215068) (lf 16779215068))) (node (node (lf 7896026205551422750854) (lf 119857237147676) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 34638441930775) (lf 123153356161096) (lf 34638441930775) (lf 34638441930775)) (node (lf 66526963769417) (lf 16845766704) (lf 66526963769417) (lf 66526963769417)) (node (lf 3391789) (lf 122055723565076) (lf 3391789) (lf 3391789))) (node (node (lf 6375596059) (lf 1026937269984591912) (lf 6375596059) (lf 6375596059)) (node (lf 12819308721) (lf 14630715482) (lf 12819308721) (lf 12819308721)) (node (lf 15101313240) (lf 81372987424776) (lf 15101313240) (lf 15101313240)) (node (lf 3318163) (lf 747687700647411744) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9740205152083120300038) (lf 837769590141796359) (lf 8191183122324250886182) (lf 9740205152083120300038)) (node (lf 31339370061833) (lf 102266661453876) (lf 31339370061833) (lf 31339370061833)) (node (lf 120410282221763) (lf 1130511268542185492) (lf 120410282221763) (lf 120410282221763)) (node (lf 1076488969238724782) (lf 6051225687487578062860) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 11879456905) (lf 810733698323644444) (lf 11879456905) (lf 11879456905)) (node (lf 16040452263) (lf 963872580610621498) (lf 16040452263) (lf 16040452263)) (node (lf 1531272257522401300) (lf 1103483074781839396) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3178761) (lf 8191327223218675843084) (lf 3178761) (lf 3178761))) (node (node (lf 118759605043336) (lf 1008900880973791272) (lf 118759605043336) (lf 118759605043336)) (node (lf 105015642742935) (lf 123158993305676) (lf 105015642742935) (lf 105015642742935)) (node (lf 121510733373595) (lf 16845881406) (lf 121510733373595) (lf 121510733373595)) (node (lf 3424567) (lf 91269531746326) (lf 3424567) (lf 3424567))) (node (node (lf 1297089471455658000) (lf 125352379449384) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 15235342531) (lf 15704457322) (lf 15235342531) (lf 15235342531)) (node (lf 15772442787) (lf 765686706262507528) (lf 15772442787) (lf 15772442787)) (node (lf 3539307) (lf 891813885987192864) (lf 3539307) (lf 3539307)))))) (node (node (node (node (node (lf 155653) (lf 3482023) (lf 972881979022753824) (lf 155653)) (node (lf 11208532131) (lf 15704342568) (lf 11208532131) (lf 11208532131)) (node (lf 46734412128323) (lf 1130488177992351752) (lf 46734412128323) (lf 46734412128323)) (node (lf 1603336999258325028) (lf 6272631650169745866760) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 352267) (lf 1008906381418037302) (lf 107763280150566) (lf 352267)) (node (lf 58827026571307) (lf 12080185396) (lf 58827026571307) (lf 58827026571307)) (node (lf 129207314768067) (lf 16845537300) (lf 129207314768067) (lf 129207314768067)) (node (lf 974931) (lf 7231817308207136849932) (lf 974931) (lf 974931))) (node (node (lf 1812127763) (lf 1026906483658653724) (lf 1812127763) (lf 1812127763)) (node (lf 62125695672361) (lf 918836586618650682) (lf 62125695672361) (lf 62125695672361)) (node (lf 121510599237829) (lf 1103490771363348516) (lf 121510599237829) (lf 121510599237829)) (node (lf 3178765) (lf 6051225691885624573972) (lf 3178765) (lf 3178765))) (node (node (lf 50031738740763) (lf 918833285130780712) (lf 50031738740763) (lf 50031738740763)) (node (lf 9076626847213796245654) (lf 128656551526476) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9224371956933029675162) (lf 16845930564) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3391803) (lf 7305739397988488773654) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1335431) (lf 3383707) (lf 7453232293481722200100) (lf 1335431)) (node (lf 55528894341157) (lf 102266124582956) (lf 55528894341157) (lf 55528894341157)) (node (lf 1026937276964839618) (lf 16442785800) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16577781927) (lf 8781397851398063046664) (lf 16577781927) (lf 16577781927))) (node (node (lf 112709673787525) (lf 1138760) (lf 7305766433879904206896) (lf 112709673787525)) (node (lf 129205167022243) (lf 125356405981236) (lf 129205167022243) (lf 129205167022243)) (node (lf 120960038027460) (lf 1130512368188047382) (lf 120960038027460) (lf 120960038027460)) (node (lf 2056403) (lf 6125057699778824273932) (lf 2056403) (lf 2056403))) (node (node (lf 10182981046450943836164) (lf 8264961085922410414108) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 3959873587) (lf 8634112156672061128762) (lf 3959873587) (lf 3959873587)) (node (lf 122610110882003) (lf 1130512369261789222) (lf 122610110882003) (lf 122610110882003)) (node (lf 3293463) (lf 9932374036) (lf 3293463) (lf 3293463))) (node (node (lf 8043618172539944263818) (lf 100063611633704) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 34638576115755) (lf 125358553464916) (lf 34638576115755) (lf 34638576115755)) (node (lf 53332690034775) (lf 16846094424) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260743) (lf 891797393312579610) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4630618117) (lf 10470121500) (lf 101166076067876) (lf 4630618117)) (node (lf 1368103) (lf 963864886311043116) (lf 1368103) (lf 1368103)) (node (lf 127007486173379) (lf 1130496974353940492) (lf 127007486173379) (lf 127007486173379)) (node (lf 131407411962027) (lf 104462731952136) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 647199) (lf 119856096542810) (lf 111063023042616) (lf 647199)) (node (lf 97318390292645) (lf 12214403126) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040714439) (lf 1130512368456482842) (lf 16040714439) (lf 16040714439)) (node (lf 16577781975) (lf 7305676342096147333132) (lf 16577781975) (lf 16577781975))) (node (node (lf 10256777031044682629126) (lf 8633995046589074866204) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 11363446580124630417428) (lf 1080980466318344264) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 9076798001593970114710) (lf 16845717546) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3309861) (lf 7305703368091958116372) (lf 3309861) (lf 3309861))) (node (node (lf 120956816408724) (lf 128649974579240) (lf 120956816408724) (lf 120956816408724)) (node (lf 34638576148511) (lf 1053959968602800214) (lf 34638576148511) (lf 34638576148511)) (node (lf 1008928926440472734) (lf 7453115184498247565320) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3473749) (lf 8191183115727181119514) (lf 3473749) (lf 3473749)))) (node (node (node (lf 319495) (lf 94567329103916) (lf 7453250308979743342630) (lf 319495)) (node (lf 1035927981531652230) (lf 7527091336166825705524) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 58829040083011) (lf 1103472078591655956) (lf 58829040083011) (lf 58829040083011)) (node (lf 132507192090855) (lf 6789068428839538032652) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1695919) (lf 15704580202) (lf 118760544075846) (lf 1695919)) (node (lf 4228243495) (lf 1008906380142968886) (lf 4228243495) (lf 4228243495)) (node (lf 14430134467) (lf 138002265882656) (lf 14430134467) (lf 14430134467)) (node (lf 3162371) (lf 7453376395475658784780) (lf 3162371) (lf 3162371))) (node (node (lf 14563860617) (lf 8634112140179386712092) (lf 14563860617) (lf 14563860617)) (node (lf 93696104730989123407855654) (lf 15435874376) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 123159866687700) (lf 1130507972423172152) (lf 123159866687700) (lf 123159866687700)) (node (lf 3244337) (lf 84672461881366) (lf 3244337) (lf 3244337))) (node (node (lf 12819095707) (lf 14227767336) (lf 12819095707) (lf 12819095707)) (node (lf 1507504) (lf 1080987063925211232) (lf 1507504) (lf 1507504)) (node (lf 6778806339) (lf 7305586267904576503816) (lf 6778806339) (lf 6778806339)) (node (lf 3391845) (lf 765703198936973344) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 155659) (lf 3539315) (lf 972886377069330464) (lf 155659)) (node (lf 11476983971) (lf 7527082324569524437036) (lf 11476983971) (lf 11476983971)) (node (lf 55531042086981) (lf 1103473177297993736) (lf 55531042086981) (lf 55531042086981)) (node (lf 15369543845) (lf 7305649318299359805448) (lf 15369543845) (lf 15369543845))) (node (node (lf 1400971) (lf 12214919222) (lf 8191327237512327004198) (lf 1400971)) (node (lf 90067113590792198824411146) (lf 7896161325630509187124) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8634058123378647646346) (lf 1130534358286712852) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 679987) (lf 7969687071156861091852) (lf 679987) (lf 679987))) (node (node (lf 12013707411) (lf 774704902646890524) (lf 12013707411) (lf 12013707411)) (node (lf 11216124826914795094032) (lf 954865383637680186) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 9003002018649834406084) (lf 16845668388) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3293453) (lf 7010456383720266088468) (lf 3293453) (lf 3293453))) (node (node (lf 85232590957989897477251082) (lf 1008905279020367912) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 31339772813353) (lf 8412679184486756958292) (lf 31339772813353) (lf 31339772813353)) (node (lf 15101305051) (lf 1130534361507938372) (lf 15101305051) (lf 15101305051)) (node (lf 3522875) (lf 108861718052886) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1597579) (lf 810733704162213916) (lf 8781397866791225835556) (lf 1597579)) (node (lf 99517413499043) (lf 1008900880974020652) (lf 99517413499043) (lf 99517413499043)) (node (lf 8412670172895966150788) (lf 1130525561388253192) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16175128805) (lf 7305676339897124077576) (lf 16175128805) (lf 16175128805))) (node (node (lf 95118293049477) (lf 963886877550231636) (lf 107763951239216) (lf 95118293049477)) (node (lf 8633913990596238000266) (lf 131953475846196) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 120960037978252) (lf 1130525562327777302) (lf 120960037978252) (lf 120960037978252)) (node (lf 1728691) (lf 7231862344203410636812) (lf 1728691) (lf 1728691))) (node (node (lf 117110136283283) (lf 100066027552796) (lf 117110136283283) (lf 117110136283283)) (node (lf 12148170899) (lf 131953878499386) (lf 12148170899) (lf 12148170899)) (node (lf 122610110881943) (lf 1103500667102363686) (lf 122610110881943) (lf 122610110881943)) (node (lf 3244315) (lf 6493992585651732906004) (lf 3244315) (lf 3244315))) (node (node (lf 18143888236565) (lf 963872580610506792) (lf 18143888236565) (lf 18143888236565)) (node (lf 1414162721943142426) (lf 128657088397396) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 12913153249393488019486) (lf 1130525566756962392) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3457353) (lf 6272631660065350516762) (lf 3457353) (lf 3457353)))) (node (node (node (lf 11074084997) (lf 119856096297000) (lf 7969849213937586257956) (lf 11074084997)) (node (lf 30239724199971) (lf 119858310889516) (lf 30239724199971) (lf 30239724199971)) (node (lf 1035941177349128326) (lf 1130511268005314572) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1126030764498567338) (lf 7969885227341442498568) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 1187975) (lf 123154362990688) (lf 8781623057767711047736) (lf 1187975)) (node (lf 96768634470564) (lf 8486457137089800208438) (lf 96768634470564) (lf 96768634470564)) (node (lf 5839167571) (lf 1130525562596212762) (lf 5839167571) (lf 5839167571)) (node (lf 8121147481) (lf 7010555458514021908492) (lf 8121147481) (lf 8121147481))) (node (node (lf 12282159251) (lf 116558702215196) (lf 12282159251) (lf 12282159251)) (node (lf 101716973625493) (lf 1026938369496236104) (lf 101716973625493) (lf 101716973625493)) (node (lf 66526426882133) (lf 1130534359763107882) (lf 66526426882133) (lf 66526426882133)) (node (lf 3309863) (lf 7969849205141493235732) (lf 3309863) (lf 3309863))) (node (node (lf 1302559) (lf 963882476215304232) (lf 1302559) (lf 1302559)) (node (lf 1432179319744348190) (lf 123159932829786) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 53332690018337) (lf 666607513789169672) (lf 53332690018337) (lf 53332690018337)) (node (lf 3424599) (lf 8781532969282489057306) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1368199) (lf 981883684142137396) (lf 7305703377987562766374) (lf 1368199)) (node (lf 22542605918217) (lf 8412535051706494795828) (lf 22542605918217) (lf 22542605918217)) (node (lf 99739700883462732043010058) (lf 1130496974890811412) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 132507192058031) (lf 81373255860236) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 2214731789) (lf 16107044875) (lf 8781623065464292442182) (lf 2214731789)) (node (lf 11879702695) (lf 126456051843126) (lf 11879702695) (lf 11879702695)) (node (lf 8043744303020015894674) (lf 138004682096672) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3227907) (lf 8781541968785162420236) (lf 3227907) (lf 3227907))) (node (node (lf 14564139157) (lf 128653330300956) (lf 14564139157) (lf 14564139157)) (node (lf 105015777091751) (lf 983112) (lf 105015777091751) (lf 105015777091751)) (node (lf 1558297154224275530) (lf 16845832248) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3391797) (lf 999881586956828694) (lf 3391797) (lf 3391797))) (node (node (lf 14966841503) (lf 1053962166686400552) (lf 14966841503) (lf 14966841503)) (node (lf 5033746499) (lf 128658162139236) (lf 5033746499) (lf 5033746499)) (node (lf 15772459235) (lf 693629111553441800) (lf 15772459235) (lf 15772459235)) (node (lf 3539301) (lf 999890383049900064) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 548899) (lf 3424633) (lf 14898937888) (lf 548899)) (node (lf 15235113123) (lf 98967589650476) (lf 15235113123) (lf 15235113123)) (node (lf 97926681115941660810297348) (lf 1130500272620437512) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13208400242012121219110) (lf 8781388844198808289288) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 42333143965709) (lf 12482723851) (lf 101166478721066) (lf 42333143965709)) (node (lf 96218878664867) (lf 116560312827956) (lf 96218878664867) (lf 96218878664867)) (node (lf 182524098199620) (lf 1130493676490096662) (lf 182524098199620) (lf 182524098199620)) (node (lf 2007267) (lf 765688905285763084) (lf 2007267) (lf 2007267))) (node (node (lf 14161207443) (lf 94568469331996) (lf 14161207443) (lf 14161207443)) (node (lf 11879686289) (lf 117660227125306) (lf 11879686289) (lf 11879686289)) (node (lf 9003002018649834291348) (lf 1130534359360454692) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3260687) (lf 7969687075554907602964) (lf 3260687) (lf 3260687))) (node (node (lf 120407194837147) (lf 12080021544) (lf 120407194837147) (lf 120407194837147)) (node (lf 1405154423445291048) (lf 981901275053113428) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 15101305045) (lf 1130525565549002822) (lf 15101305045) (lf 15101305045)) (node (lf 3309887) (lf 122055857782806) (lf 3309887) (lf 3309887)))) (node (node (node (lf 7158066364012550996100) (lf 963856091493089308) (lf 7969759141945038684196) (lf 7158066364012550996100)) (node (lf 125905692565637) (lf 112161729380396) (lf 125905692565637) (lf 125905692565637)) (node (lf 47834058006599) (lf 1130485979237498892) (lf 47834058006599) (lf 47834058006599)) (node (lf 1966308) (lf 6789194527430081380360) (lf 1966308) (lf 1966308))) (node (node (lf 6346382602072256233604) (lf 14228185172) (lf 118759067680816) (lf 6346382602072256233604)) (node (lf 26941055131661) (lf 8412553067204515938358) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449731147) (lf 1103472078994309146) (lf 7449731147) (lf 7449731147)) (node (lf 2007221) (lf 7969732107153134878732) (lf 2007221) (lf 2007221))) (node (node (lf 12147925125) (lf 8855274910680699322396) (lf 12147925125) (lf 12147925125)) (node (lf 12550824099) (lf 981896874993221704) (lf 12550824099) (lf 12550824099)) (node (lf 122609976533143) (lf 1130500274902138922) (lf 122609976533143) (lf 122609976533143)) (node (lf 3490077) (lf 7969732111551181389844) (lf 3490077) (lf 3490077))) (node (node (lf 1279039888305635348) (lf 1053944574500093992) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 102816351084699) (lf 981902374564741206) (lf 102816351084699) (lf 102816351084699)) (node (lf 123710025162959) (lf 5682227753418909384712) (lf 123710025162959) (lf 123710025162959)) (node (lf 3375437) (lf 6272640667264605274138) (lf 3375437) (lf 3375437)))) (node (node (node (lf 13221601413) (lf 9060679720) (lf 108862657576996) (lf 13221601413)) (node (lf 88859811084653856798556166) (lf 123156845821996) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 48933166964805) (lf 16845471756) (lf 48933166964805) (lf 48933166964805)) (node (lf 62129856929871) (lf 122054918258696) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1302667) (lf 15033524320) (lf 7453376426261984362564) (lf 1302667)) (node (lf 1433647) (lf 8043744286519220420662) (lf 1433647) (lf 1433647)) (node (lf 6107619411) (lf 137999849668640) (lf 6107619411) (lf 6107619411)) (node (lf 2056379) (lf 7305739392490930634764) (lf 2056379) (lf 2056379))) (node (node (lf 14429905047) (lf 117658213859356) (lf 14429905047) (lf 14429905047)) (node (lf 1098979476296204436) (lf 119854821228616) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 53332287332425) (lf 1130512369932877872) (lf 53332287332425) (lf 53332287332425)) (node (lf 3195179) (lf 7969885233938512265236) (lf 3195179) (lf 3195179))) (node (node (lf 6375612447) (lf 963886874261880872) (lf 6375612447) (lf 6375612447)) (node (lf 12819292335) (lf 1053962167626055770) (lf 12819292335) (lf 12819292335)) (node (lf 123709958095064) (lf 6493920521460625080328) (lf 123709958095064) (lf 123709958095064)) (node (lf 3473755) (lf 118757591285786) (lf 3473755) (lf 3473755)))) (node (node (node (lf 9740061023700435124228) (lf 12080701492) (lf 7305739406784581795878) (lf 9740061023700435124228)) (node (lf 31339370061861) (lf 100067638165556) (lf 31339370061861) (lf 31339370061861)) (node (lf 113813212455107) (lf 1103486372243030036) (lf 113813212455107) (lf 113813212455107)) (node (lf 1080995317913796782) (lf 675616912067182604) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 3288604689) (lf 983051) (lf 130856380121176) (lf 3288604689)) (node (lf 12819226795) (lf 12214796342) (lf 12819226795) (lf 12819226795)) (node (lf 1531272257522516036) (lf 1130496975964553252) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3318163) (lf 118756651761676) (lf 3318163) (lf 3318163))) (node (node (lf 118759605059732) (lf 819749693805658152) (lf 118759605059732) (lf 118759605059732)) (node (lf 105015642841255) (lf 116561923440716) (lf 105015642841255) (lf 105015642841255)) (node (lf 122610379350219) (lf 1130512370872401982) (lf 122610379350219) (lf 122610379350219)) (node (lf 3522869) (lf 90170020102166) (lf 3522869) (lf 3522869))) (node (node (lf 1297089471455674396) (lf 1080987063388209192) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 15235326147) (lf 131956831289446) (lf 15235326147) (lf 15235326147)) (node (lf 15504007363) (lf 7305604282303086018568) (lf 15504007363) (lf 15504007363)) (node (lf 3441003) (lf 891809487940616224) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 1204357) (lf 3539321) (lf 6494001601647080685604) (lf 1204357)) (node (lf 29140078370853) (lf 7822257251347178405932) (lf 29140078370853) (lf 29140078370853)) (node (lf 125908377247941) (lf 1130511267736879112) (lf 125908377247941) (lf 125908377247941)) (node (lf 16577847527) (lf 7305658325498614562824) (lf 16577847527) (lf 16577847527))) (node (node (lf 81000833945388945089052676) (lf 119856096297032) (lf 108863060230186) (lf 81000833945388945089052676)) (node (lf 129204227498147) (lf 119858847760436) (lf 129204227498147) (lf 129204227498147)) (node (lf 121509793849541) (lf 1130504671606538262) (lf 121509793849541) (lf 121509793849541)) (node (lf 2023651) (lf 891789696731185164) (lf 2023651) (lf 2023651))) (node (node (lf 1220629) (lf 8412526031313100505116) (lf 1220629) (lf 1220629)) (node (lf 1080961229026328720) (lf 1008908579166224442) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 48934106488855) (lf 1130504672680280102) (lf 48934106488855) (lf 48934106488855)) (node (lf 3162391) (lf 828743699054985236) (lf 3162391) (lf 3162391))) (node (node (lf 120409073901723) (lf 981884780365135912) (lf 120409073901723) (lf 120409073901723)) (node (lf 12416639157) (lf 8855446078252865290324) (lf 12416639157) (lf 12416639157)) (node (lf 14832803997) (lf 1103500669518282826) (lf 14832803997) (lf 14832803997)) (node (lf 3195205) (lf 765696601867157530) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2483101701) (lf 1053928084040663068) (lf 7969786163542802956324) (lf 2483101701)) (node (lf 1026915284114751620) (lf 8855392013067104190508) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 98531217821732469624815622) (lf 137998104789004) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1630363545429098570) (lf 7453313342881852227592) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 7527046286980775231620) (lf 1008923970718318603) (lf 107764488110136) (lf 7527046286980775231620)) (node (lf 1351106279510458404) (lf 102266795671606) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 13893198023) (lf 1130500273828397082) (lf 13893198023) (lf 13893198023)) (node (lf 8121147447) (lf 91268860657676) (lf 8121147447) (lf 8121147447))) (node (node (lf 117110136348821) (lf 1008892084880998428) (lf 117110136348821) (lf 117110136348821)) (node (lf 29140480991253) (lf 963886874261880904) (lf 29140480991253) (lf 29140480991253)) (node (lf 8191327264458147414166) (lf 1130511270018580522) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3244321) (lf 7231889370199221420052) (lf 3244321) (lf 3244321))) (node (node (lf 121506572230805) (lf 116553870278696) (lf 121506572230805) (lf 121506572230805)) (node (lf 1126002723126591642) (lf 123159664394326) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1008928926708973774) (lf 6272523563778688778248) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3490125) (lf 7969759136447480545306) (lf 3490125) (lf 3490125)))) (node (node (node (lf 7231862348606289805445) (lf 1138728) (lf 122056797306916) (lf 7231862348606289805445)) (node (lf 127005875298467) (lf 1053936878858616876) (lf 127005875298467) (lf 127005875298467)) (node (lf 1477229061188665412) (lf 1130485979774369812) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 61030076833839) (lf 5682263784414951669772) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1433735) (lf 15301640203) (lf 122058944790596) (lf 1433735)) (node (lf 7449485359) (lf 8634058111277509328950) (lf 7449485359) (lf 7449485359)) (node (lf 14698586323) (lf 138001460477984) (lf 14698586323) (lf 14698586323)) (node (lf 991345) (lf 7305793435686459179020) (lf 991345) (lf 991345))) (node (node (lf 10134659209) (lf 8486511165991677591580) (lf 10134659209) (lf 10134659209)) (node (lf 31339772698647) (lf 15033172040) (lf 31339772698647) (lf 31339772698647)) (node (lf 123709622509781) (lf 1103500667773452336) (lf 123709622509781) (lf 123709622509781)) (node (lf 3457325) (lf 130851816718356) (lf 3457325) (lf 3457325))) (node (node (lf 4228112407) (lf 1035944469373550632) (lf 4228112407) (lf 4228112407)) (node (lf 12752191664) (lf 125359358771296) (lf 12752191664) (lf 12752191664)) (node (lf 15101296856) (lf 5682272789415183171592) (lf 15101296856) (lf 15101296856)) (node (lf 3342687) (lf 765702099425329184) (lf 3342687) (lf 3342687)))) (node (node (node (lf 9731907717) (lf 837769595577647158) (lf 8781478932684030279718) (lf 9731907717)) (node (lf 10920724719606218145828) (lf 918833285130944564) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 129206375243971) (lf 1103490770289606676) (lf 129206375243971) (lf 129206375243971)) (node (lf 1974385) (lf 6125012663782550487052) (lf 1974385) (lf 1974385))) (node (node (lf 96766755176584) (lf 819740897712603164) (lf 96766755176584) (lf 96766755176584)) (node (lf 16040583343) (lf 102262635036730) (lf 16040583343) (lf 16040583343)) (node (lf 121510599237843) (lf 1130504672546062372) (lf 121510599237843) (lf 121510599237843)) (node (lf 3211529) (lf 8781650055176219508748) (lf 3211529) (lf 3211529))) (node (node (lf 1269787) (lf 1080958476085461032) (lf 1269787) (lf 1269787)) (node (lf 135802505322647) (lf 1026932873280389196) (lf 135802505322647) (lf 135802505322647)) (node (lf 122610245066907) (lf 1130525565012131902) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178809) (lf 7453250300183650320406) (lf 3178809) (lf 3178809))) (node (node (lf 1335331) (lf 15301640232) (lf 1335331) (lf 1335331)) (node (lf 14161633475) (lf 16107110512) (lf 14161633475) (lf 14161633475)) (node (lf 1876069) (lf 891787497707929608) (lf 1876069) (lf 1876069)) (node (lf 3211631) (lf 12348489760) (lf 3211631) (lf 3211631)))))) (node (node (node (node (node (lf 286725) (lf 3359091) (lf 891820483057057824) (lf 286725)) (node (lf 11476967587) (lf 16107044904) (lf 11476967587) (lf 11476967587)) (node (lf 46734412161093) (lf 137997836353544) (lf 46734412161093) (lf 46734412161093)) (node (lf 195719848296484) (lf 6493992579054663139336) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 614411) (lf 1053942377691824182) (lf 108862791794726) (lf 614411)) (node (lf 58827831877675) (lf 7822338320538517733428) (lf 58827831877675) (lf 58827831877675)) (node (lf 8043708269824413548682) (lf 1103500665894404116) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 974899) (lf 7305604284502109274124) (lf 974899) (lf 974899))) (node (node (lf 3422740499) (lf 85769960357916) (lf 3422740499) (lf 3422740499)) (node (lf 11215841098488869093392) (lf 112162668904506) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 121510599237781) (lf 1130512369127571492) (lf 121510599237781) (lf 121510599237781)) (node (lf 3195149) (lf 6125012668180596998164) (lf 3195149) (lf 3195149))) (node (node (lf 50031738707987) (lf 954862082686615592) (lf 50031738707987) (lf 50031738707987)) (node (lf 9076653869361651826838) (lf 131955086458956) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956933029609626) (lf 1103503967650562116) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3440955) (lf 101165136543766) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1597575) (lf 3178881) (lf 91270471270436) (lf 1597575)) (node (lf 88253503491431971867082756) (lf 918828887084433452) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 954875284410613892) (lf 16845438984) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15503777959) (lf 6494019600652427411464) (lf 15503777959) (lf 15503777959))) (node (node (lf 95118293082253) (lf 112159246712908) (lf 104465416306736) (lf 95118293082253)) (node (lf 6862972516324592599178) (lf 126455917625396) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 112713499443340) (lf 1130514567211335702) (lf 112713499443340) (lf 112713499443340)) (node (lf 2056371) (lf 6272631652368769122316) (lf 2056371) (lf 2056371))) (node (node (lf 12147925139) (lf 8486322014807327686684) (lf 12147925139) (lf 12147925139)) (node (lf 12282405043) (lf 126456320278586) (lf 12282405043) (lf 12282405043)) (node (lf 119311441748167) (lf 1130514568285077542) (lf 119311441748167) (lf 119311441748167)) (node (lf 3326231) (lf 972858889278324756) (lf 3326231) (lf 3326231))) (node (node (lf 8043618171440365453450) (lf 12214255656) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 34638576050203) (lf 8634112170965712289876) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690034767) (lf 16443490398) (lf 53332690034767) (lf 53332690034767)) (node (lf 3293511) (lf 10335027226) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4630683653) (lf 94560953106443) (lf 7969822192339821985828) (lf 4630683653)) (node (lf 30239321546787) (lf 117659287601196) (lf 30239321546787) (lf 30239321546787)) (node (lf 127008023044291) (lf 1130500272888872972) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407411765419) (lf 7969849198544423469064) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 647215) (lf 14630838362) (lf 118759604551736) (lf 647215)) (node (lf 97318390292621) (lf 918834387595395126) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040845519) (lf 1130514567479771162) (lf 16040845519) (lf 16040845519)) (node (lf 16577781943) (lf 7453250294686092181516) (lf 16577781943) (lf 16577781943))) (node (node (lf 10256777044238822162438) (lf 918820093944234012) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1387137825643986964) (lf 116556286296136) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1777753) (lf 1103500667370799146) (lf 1777753) (lf 1777753)) (node (lf 3162407) (lf 7231952420594004721684) (lf 3162407) (lf 3162407))) (node (node (lf 120956816408716) (lf 8053653544) (lf 120956816408716) (lf 120956816408716)) (node (lf 11732412989545260630046) (lf 128657222615126) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1004422578034032798) (lf 76974940848136) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3490133) (lf 7969849208440028119066) (lf 3490133) (lf 3490133)))) (node (node (node (lf 581639) (lf 11543830572) (lf 93469628776486) (lf 581639)) (node (lf 8486322024707295297670) (lf 7822239241346715402292) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 58829979623499) (lf 1130493676355878932) (lf 58829979623499) (lf 58829979623499)) (node (lf 132507192090831) (lf 7010429357724455305228) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 7600842271574581133446) (lf 15704342539) (lf 122059079008326) (lf 7600842271574581133446)) (node (lf 7449468967) (lf 123157516910646) (lf 7449468967) (lf 7449468967)) (node (lf 14430134419) (lf 2007072) (lf 14430134419) (lf 14430134419)) (node (lf 3187075) (lf 108861046964236) (lf 3187075) (lf 3187075))) (node (node (lf 14564139159) (lf 1035913684256079900) (lf 14564139159) (lf 14564139159)) (node (lf 93696104730989123407855638) (lf 128650914381896) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1794139) (lf 1130512370469748792) (lf 1794139) (lf 1794139)) (node (lf 3260721) (lf 747680004065984534) (lf 3260721) (lf 3260721))) (node (node (lf 14966579355) (lf 1008923970718318632) (lf 14966579355) (lf 14966579355)) (node (lf 1597507) (lf 131956428636256) (lf 1597507) (lf 1597507)) (node (lf 7181492323) (lf 7453160220494521352200) (lf 7181492323) (lf 7181492323)) (node (lf 3424613) (lf 828753594659684384) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 548875) (lf 3252619) (lf 1071965570347876384) (lf 548875)) (node (lf 12013854883) (lf 7822230229749414133804) (lf 12013854883) (lf 12013854883)) (node (lf 46734412128261) (lf 1130494775062216712) (lf 46734412128261) (lf 46734412128261)) (node (lf 1099004218327990436) (lf 7453223270889304653832) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1663115) (lf 102263910105146) (lf 7305703380186586021930) (lf 1663115)) (node (lf 90068884478223274941366282) (lf 8265096207105371308084) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8634058124478159274122) (lf 1130488178931875862) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1666396739890462770) (lf 8781343810401557757964) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 14161191059) (lf 8043555121041219354652) (lf 14161191059) (lf 14161191059)) (node (lf 11879702701) (lf 116560715481146) (lf 11879702701) (lf 11879702701)) (node (lf 9003002018649834406036) (lf 1103500666968145956) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3162383) (lf 7231817312605183361044) (lf 3162383) (lf 3162383))) (node (node (lf 85232590957989897410068490) (lf 1026919677798285352) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 66524279136309) (lf 8634040113371674230868) (lf 66524279136309) (lf 66524279136309)) (node (lf 14832853205) (lf 1130514570432561222) (lf 14832853205) (lf 14832853205)) (node (lf 3211583) (lf 8781541974282720559126) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1335443) (lf 819740903416971292) (lf 6494019616045590200356) (lf 1335443)) (node (lf 125905692565667) (lf 1035922479140896812) (lf 125905692565667) (lf 125905692565667)) (node (lf 1026937276964839556) (lf 1130534357481406472) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 16108011748) (lf 93467615510536) (lf 16108011748) (lf 16108011748))) (node (node (lf 112710479093893) (lf 1008922874092453972) (lf 108863462883376) (lf 112710479093893)) (node (lf 8633913991695749628042) (lf 12080578612) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1695823) (lf 1130534358420930582) (lf 1695823) (lf 1695823)) (node (lf 9224480056518695862450) (lf 7305649320498383061004) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10537312389) (lf 837755297430192156) (lf 10537312389) (lf 10537312389)) (node (lf 12550856883) (lf 12483231802) (lf 12550856883) (lf 12550856883)) (node (lf 135804250415303) (lf 1130522264866586662) (lf 135804250415303) (lf 135804250415303)) (node (lf 3277083) (lf 6789140490831622602772) (lf 3277083) (lf 3277083))) (node (node (lf 18143888236557) (lf 981886979388424232) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015911276715) (lf 131955623329876) (lf 105015911276715) (lf 105015911276715)) (node (lf 123710025195735) (lf 1103512765085892696) (lf 123710025195735) (lf 123710025195735)) (node (lf 3162443) (lf 6789140494130157486106) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13221568645) (lf 123154362794024) (lf 7453367401470543560740) (lf 13221568645)) (node (lf 56628003266595) (lf 8412724198492798189612) (lf 56628003266595) (lf 56628003266595)) (node (lf 1035945575395639430) (lf 1130512367516958732) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1126029114627145898) (lf 111059801817096) (lf 1126029114627145898) (lf 1126029114627145898))) (node (node (lf 1302673) (lf 15033171975) (lf 107764890763326) (lf 1302673)) (node (lf 96768634470540) (lf 8634031089679745056822) (lf 96768634470540) (lf 96768634470540)) (node (lf 6107603027) (lf 1130534358689366042) (lf 6107603027) (lf 6107603027)) (node (lf 1693419988264353848) (lf 7305703363693911605260) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 14429642899) (lf 8043744272225569259548) (lf 14429642899) (lf 14429642899)) (node (lf 1098979476296319140) (lf 1053959967663112264) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 53332287348809) (lf 1130507971886301232) (lf 53332287348809) (lf 53332287348809)) (node (lf 3408169) (lf 107762072190996) (lf 3408169) (lf 3408169))) (node (node (lf 2214846491) (lf 1026932871938015272) (lf 2214846491) (lf 2214846491)) (node (lf 12819325111) (lf 125358956118106) (lf 12819325111) (lf 12819325111)) (node (lf 6510338081) (lf 6051198663690790535176) (lf 6510338081) (lf 6510338081)) (node (lf 3359067) (lf 108861986488346) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1630343) (lf 1008905281906409524) (lf 7453277330577507614758) (lf 1630343)) (node (lf 31339370061863) (lf 8486322028001467220020) (lf 31339370061863) (lf 31339370061863)) (node (lf 99740291179273090748661770) (lf 1103478675661520916) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407411994831) (lf 7969660049559096819724) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 3288473613) (lf 16107266160) (lf 122059347443786) (lf 3288473613)) (node (lf 12819243183) (lf 1053942376416755766) (lf 12819243183) (lf 12819243183)) (node (lf 1744981) (lf 1103473179177041956) (lf 1744981) (lf 1744981)) (node (lf 3252619) (lf 111060070252556) (lf 3252619) (lf 3252619))) (node (node (lf 14564139145) (lf 131951865233436) (lf 14564139145) (lf 14564139145)) (node (lf 105015777091735) (lf 8486457149184428113996) (lf 105015777091735) (lf 105015777091735)) (node (lf 1558297154224275482) (lf 1130522266074546232) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3424565) (lf 6125057705276382412822) (lf 3424565) (lf 3424565))) (node (node (lf 999903581552459926) (lf 119854821228584) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 13356277955) (lf 131956697071716) (lf 13356277955) (lf 13356277955)) (node (lf 15369789635) (lf 6125012661583527231496) (lf 15369789635) (lf 15369789635)) (node (lf 3457383) (lf 1071947978161569824) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3449251) (lf 15972810784) (lf 77978150488493595035746308)) (node (lf 8338730055520019054755) (lf 819749695013699628) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 117111747289283) (lf 1130504670667014152) (lf 117111747289283) (lf 117111747289283)) (node (lf 13208400238163494748198) (lf 6272640657369000624136) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 42333143932933) (lf 12483387450) (lf 7453340383171314171946) (lf 42333143932933)) (node (lf 102816082665643) (lf 963869284357554228) (lf 102816082665643) (lf 102816082665643)) (node (lf 182524098199564) (lf 1130494776001740822) (lf 182524098199564) (lf 182524098199564)) (node (lf 2007251) (lf 828739301008474124) (lf 2007251) (lf 2007251))) (node (node (lf 12013756563) (lf 6715425576528734748700) (lf 12013756563) (lf 12013756563)) (node (lf 16174686381) (lf 8634058113476532584506) (lf 16174686381) (lf 16174686381)) (node (lf 1761367) (lf 1130496976098770982) (lf 1761367) (lf 1761367)) (node (lf 3293455) (lf 738671705165398036) (lf 3293455) (lf 3293455))) (node (node (lf 102814874558611) (lf 918834384642424872) (lf 102814874558611) (lf 102814874558611)) (node (lf 1405189058262908980) (lf 119860995244116) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 15101305037) (lf 1130534361642156102) (lf 15101305037) (lf 15101305037)) (node (lf 3350935) (lf 130851950936086) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1089541) (lf 981870490002604060) (lf 6789194542823244169252) (lf 1089541)) (node (lf 125906229436549) (lf 7896161321232462676012) (lf 125906229436549) (lf 125906229436549)) (node (lf 56630687899719) (lf 1103466580496564236) (lf 56630687899719) (lf 56630687899719)) (node (lf 1925227) (lf 7305703361494888349704) (lf 1925227) (lf 1925227))) (node (node (lf 7526974222789667537028) (lf 14228217940) (lf 8191327243009885143088) (lf 7526974222789667537028)) (node (lf 24741897609229) (lf 8486340043499488362550) (lf 24741897609229) (lf 24741897609229)) (node (lf 6375989319) (lf 1130493676758532122) (lf 6375989319) (lf 6375989319)) (node (lf 2023543) (lf 8191093036038052151308) (lf 2023543) (lf 2023543))) (node (node (lf 14295408773) (lf 102265050841116) (lf 14295408773) (lf 14295408773)) (node (lf 12550824083) (lf 1053954470104891464) (lf 12550824083) (lf 12550824083)) (node (lf 135804653068439) (lf 1130504672948715562) (lf 135804653068439) (lf 135804653068439)) (node (lf 3522845) (lf 6494001592850987663380) (lf 3522845) (lf 3522845))) (node (node (lf 1279038238836817932) (lf 102262634922024) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1126004372998078634) (lf 119861129461846) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 123710025162911) (lf 630578716770140168) (lf 123710025162911) (lf 123710025162911)) (node (lf 3391821) (lf 91269800181786) (lf 3391821) (lf 3391821)))) (node (node (node (lf 11074183301) (lf 9329115176) (lf 8191246171619522560036) (lf 11074183301)) (node (lf 88859811120682653817520134) (lf 1026915281094344748) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 40136939708425) (lf 1103500665357533196) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129856929839) (lf 130851011411976) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1433739) (lf 125353386246244) (lf 108864805060676) (lf 1433739)) (node (lf 3288719403) (lf 8265105215404137693238) (lf 3288719403) (lf 3288719403)) (node (lf 6107586627) (lf 138000118136864) (lf 6107586627) (lf 6107586627)) (node (lf 2056413) (lf 7453313345080875483148) (lf 2056413) (lf 2056413))) (node (node (lf 118209782145171) (lf 8486484144393913319452) (lf 118209782145171) (lf 118209782145171)) (node (lf 1499191) (lf 14630469704) (lf 1499191) (lf 1499191)) (node (lf 66526963769429) (lf 1130514568956166192) (lf 66526963769429) (lf 66526963769429)) (node (lf 3244331) (lf 8781541973183208931348) (lf 3244331) (lf 3244331))) (node (node (lf 2080595991) (lf 981901273039798312) (lf 2080595991) (lf 2080595991)) (node (lf 12819292319) (lf 128657491050586) (lf 12819292319) (lf 12819292319)) (node (lf 123709958095064) (lf 6789068426640514777096) (lf 123709958095064) (lf 123709958095064)) (node (lf 3490139) (lf 8191327230915257237530) (lf 3490139) (lf 3490139)))) (node (node (node (lf 9740205138888510980100) (lf 12080021515) (lf 101166210285606) (lf 9740205138888510980100)) (node (lf 26940786647049) (lf 8855274923874838855732) (lf 26940786647049) (lf 26940786647049)) (node (lf 120410416455883) (lf 1130507970007253012) (lf 120410416455883) (lf 120410416455883)) (node (lf 1080995317913600174) (lf 6051207673089068548108) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 9731940489) (lf 1138808) (lf 130856782774366) (lf 9731940489)) (node (lf 16040452267) (lf 918836583665827898) (lf 16040452267) (lf 16040452267)) (node (lf 1531272257522515988) (lf 1103478676735262756) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3326211) (lf 122055186694156) (lf 3326211) (lf 3326211))) (node (node (lf 972878684649324680) (lf 94562832187432) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 105015642841239) (lf 963882478497087564) (lf 105015642841239) (lf 105015642841239)) (node (lf 122610379350171) (lf 1130514569895690302) (lf 122610379350171) (lf 122610379350171)) (node (lf 3359031) (lf 8191093041535610290198) (lf 3359031) (lf 3359031))) (node (node (lf 10625756950164884652048) (lf 123153356161064) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 13624729795) (lf 15436021862) (lf 13624729795) (lf 13624729795)) (node (lf 15504007331) (lf 84671522357256) (lf 15504007331) (lf 15504007331)) (node (lf 3457387) (lf 11811553312) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 1335429) (lf 3187075) (lf 6789149506826970382372) (lf 1335429)) (node (lf 55528357437477) (lf 7896044227642150830124) (lf 55528357437477) (lf 55528357437477)) (node (lf 117111747289221) (lf 1103490769484300296) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040911047) (lf 7453232278088559411208) (lf 16040911047) (lf 16040911047))) (node (node (lf 81000834017446539126980612) (lf 123154362794056) (lf 8781541985277836836906) (lf 81000834017446539126980612)) (node (lf 129205167038635) (lf 1008905280631341108) (lf 129205167038635) (lf 129205167038635)) (node (lf 112713566560397) (lf 1130507970141470742) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023635) (lf 909804095509102604) (lf 2023635) (lf 2023635))) (node (node (lf 46732801122323) (lf 810733702887145500) (lf 46732801122323) (lf 46732801122323)) (node (lf 1466419) (lf 123157785346106) (lf 1466419) (lf 1466419)) (node (lf 52232641372183) (lf 1130507971215212582) (lf 52232641372183) (lf 52232641372183)) (node (lf 3211543) (lf 855765297221861396) (lf 3211543) (lf 3211543))) (node (node (lf 120409073868947) (lf 1008906378532012072) (lf 120409073868947) (lf 120409073868947)) (node (lf 1515703) (lf 1008922872817385556) (lf 1515703) (lf 1515703)) (node (lf 14832738461) (lf 1130525565817438282) (lf 14832738461) (lf 14832738461)) (node (lf 3162439) (lf 828746997589868570) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4630585349) (lf 85770967646236) (lf 7231952429390097743908) (lf 4630585349)) (node (lf 1026919682161262724) (lf 954857687056285740) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 98531217821735768226848774) (lf 1103472078054785036) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1630363545429098538) (lf 101164197019656) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 253969) (lf 117656804851798) (lf 8781532985775163473976) (lf 253969)) (node (lf 1351106279510458380) (lf 1035927976699035702) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14966972619) (lf 1130504671874973722) (lf 14966972619) (lf 14966972619)) (node (lf 7986798679) (lf 7969741114352389636108) (lf 7986798679) (lf 7986798679))) (node (node (lf 7822230220957683957892) (lf 85769960620060) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 31339638464533) (lf 1008922871206674504) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076798002144061571222) (lf 1130512369530224682) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3277089) (lf 7969759133148945661972) (lf 3277089) (lf 3277089))) (node (node (lf 121506572230797) (lf 117653516124200) (lf 121506572230797) (lf 121506572230797)) (node (lf 9224227823600260169882) (lf 1026938370838528086) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8265145767599913156766) (lf 6493884492663606050824) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3375445) (lf 7231952423892539605018) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1105927) (lf 94567328710700) (lf 8191327236412815376420) (lf 1105927)) (node (lf 819750800901554310) (lf 128654404042796) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1663051) (lf 1103466581033435156) (lf 1663051) (lf 1663051)) (node (lf 13503521126143666798638) (lf 6051198665889813790732) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 1695879) (lf 15435874315) (lf 130855037943876) (lf 1695879)) (node (lf 3154468903) (lf 8855419040162426601526) (lf 3154468903) (lf 3154468903)) (node (lf 14295916739) (lf 134703328296992) (lf 14295916739) (lf 14295916739)) (node (lf 991329) (lf 7453367388276404027404) (lf 991329) (lf 991329))) (node (node (lf 12416376981) (lf 1008892086491807772) (lf 12416376981) (lf 12416376981)) (node (lf 34638307680295) (lf 125352379449416) (lf 34638307680295) (lf 34638307680295)) (node (lf 14564384981) (lf 1130522265537675312) (lf 14564384981) (lf 14564384981)) (node (lf 3522861) (lf 8191327227616722354196) (lf 3522861) (lf 3522861))) (node (node (lf 6375596055) (lf 1053958868151468072) (lf 6375596055) (lf 6375596055)) (node (lf 1556664) (lf 1035951067651424352) (lf 1556664) (lf 1556664)) (node (lf 1859683) (lf 675614713043927048) (lf 1859683) (lf 1859683)) (node (lf 3514795) (lf 828752495148040224) (lf 3514795) (lf 3514795)))) (node (node (node (lf 79174032212100) (lf 918834388870463542) (lf 7969849215037097885734) (lf 79174032212100)) (node (lf 10920688686960707141640) (lf 954862082686779444) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 129207314784459) (lf 1130512368053829652) (lf 129207314784459) (lf 129207314784459)) (node (lf 16175194289) (lf 6272586616372495335436) (lf 16175194289) (lf 16175194289))) (node (node (lf 1204243) (lf 918820090991149084) (lf 1204243) (lf 1204243)) (node (lf 8781505959783715651750) (lf 12482838586) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 119311307530389) (lf 1130507971080994852) (lf 119311307530389) (lf 119311307530389)) (node (lf 3227913) (lf 5682272796012252938260) (lf 3227913) (lf 3227913))) (node (node (lf 32437539397651) (lf 94566053412904) (lf 32437539397651) (lf 32437539397651)) (node (lf 7010591510958326464662) (lf 125358016593996) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610245001371) (lf 1130534361105285182) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227961) (lf 7305703369191469744150) (lf 3227961) (lf 3227961))) (node (node (lf 2617548835) (lf 126451891093544) (lf 2617548835) (lf 2617548835)) (node (lf 15235375299) (lf 1130480481410842632) (lf 15235375299) (lf 15235375299)) (node (lf 195719848542276) (lf 909801896485847048) (lf 195719848542276) (lf 195719848542276)) (node (lf 3244399) (lf 999900278654697504) (lf 3244399) (lf 3244399)))))) (node (node (node (node (node (lf 548869) (lf 3391859) (lf 13153894432) (lf 548869)) (node (lf 12013838499) (lf 983080) (lf 12013838499) (lf 12013838499)) (node (lf 55530505183301) (lf 1103472077786349576) (lf 55530505183301) (lf 55530505183301)) (node (lf 15369789637) (lf 6789140484234552836104) (lf 15369789637) (lf 15369789637))) (node (node (lf 1155211) (lf 100064618807350) (lf 8191246172719034187814) (lf 1155211)) (node (lf 58827831894059) (lf 918833288083767348) (lf 58827831894059) (lf 58827831894059)) (node (lf 8634004080183119200394) (lf 1103503964429336596) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 811091) (lf 7453178237092054122508) (lf 811091) (lf 811091))) (node (node (lf 10134659219) (lf 10469310492) (lf 10134659219) (lf 10134659219)) (node (lf 91882494582086001678942224) (lf 7896161328929044070458) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 119311307415701) (lf 1130514568150859812) (lf 119311307415701) (lf 119311307415701)) (node (lf 3244301) (lf 6272586620770541846548) (lf 3244301) (lf 3244301))) (node (node (lf 85231410240267290920763402) (lf 963869282075574312) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 9076653868811560468630) (lf 13691191372) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224362949183415074970) (lf 1130525565414785092) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3473723) (lf 104463671476246) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1204363) (lf 85771235426332) (lf 7969741127546529169444) (lf 1204363)) (node (lf 88255274414891845003001860) (lf 954857684640268332) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1026932878448541828) (lf 1103500665089097736) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 131407143297191) (lf 6789167505832317108232) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 112710479126669) (lf 112159515148364) (lf 7969849220534656024624) (lf 112710479126669)) (node (lf 8633859947400709554314) (lf 1053941276905127988) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 120960038027404) (lf 16442900502) (lf 120960038027404) (lf 120960038027404)) (node (lf 1859795) (lf 6493992581253686394892) (lf 1859795) (lf 1859795))) (node (node (lf 14295408787) (lf 8633895967397272535068) (lf 14295408787) (lf 14295408787)) (node (lf 12550840499) (lf 1053944575440011322) (lf 12550840499) (lf 12550840499)) (node (lf 122610110881991) (lf 16443031590) (lf 122610110881991) (lf 122610110881991)) (node (lf 3162395) (lf 6125057704176870785044) (lf 3162395) (lf 3162395))) (node (node (lf 8043618172539877081226) (lf 102259413696552) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1414164371814629418) (lf 126458065109076) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 52232909938767) (lf 16846143582) (lf 52232909938767) (lf 52232909938767)) (node (lf 3342663) (lf 972862187813208090) (lf 3342663) (lf 3342663)))) (node (node (node (lf 9463472261) (lf 112159514787880) (lf 8191183121224739258404) (lf 9463472261)) (node (lf 30239724216359) (lf 8634058105779951190060) (lf 30239724216359) (lf 30239724216359)) (node (lf 127008023109831) (lf 1130504670935449612) (lf 127008023109831) (lf 127008023109831)) (node (lf 1126030764498763978) (lf 107761266884616) (lf 1126030764498763978) (lf 1126030764498763978))) (node (node (lf 81605370723245044590002182) (lf 14630871130) (lf 122058139484216) (lf 81605370723245044590002182)) (node (lf 95119232770189) (lf 112162400469046) (lf 95119232770189) (lf 95119232770189)) (node (lf 1071978770998051014) (lf 16845586458) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16577650871) (lf 93467883945996) (lf 16577650871) (lf 16577650871))) (node (node (lf 10256777044239291965446) (lf 112160655638556) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1387139475112755220) (lf 14227767368) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 53332287348821) (lf 1130522265135022122) (lf 53332287348821) (lf 53332287348821)) (node (lf 3227943) (lf 7305739396888977145876) (lf 3227943) (lf 3227943))) (node (node (lf 990878240020267148) (lf 589864) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1432179320012849182) (lf 131955757547606) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 1843297) (lf 8781280757807751200776) (lf 1843297) (lf 1843297)) (node (lf 3539285) (lf 7453367395972985421850) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1122439) (lf 11543085067) (lf 7969759143044550311974) (lf 1122439)) (node (lf 26940786663461) (lf 7896026217641687826484) (lf 26940786663461) (lf 26940786663461)) (node (lf 58829979639883) (lf 1103473178103300116) (lf 58829979639883) (lf 58829979639883)) (node (lf 132507192090799) (lf 7231790286609372577804) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1187857) (lf 15704612970) (lf 130855172161606) (lf 1187857)) (node (lf 7449600047) (lf 125356540198966) (lf 7449600047) (lf 7449600047)) (node (lf 14698569923) (lf 2056224) (lf 14698569923) (lf 14698569923)) (node (lf 3195139) (lf 7969885229540465754124) (lf 3195139) (lf 3195139))) (node (node (lf 12416360585) (lf 126454307012636) (lf 12416360585) (lf 12416360585)) (node (lf 93696104703966975552176150) (lf 15704342600) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 52232909905947) (lf 1130514569493037112) (lf 52232909905947) (lf 52232909905947)) (node (lf 3309873) (lf 891795194289324054) (lf 3309873) (lf 3309873))) (node (node (lf 12819095703) (lf 117655797940264) (lf 12819095703) (lf 12819095703)) (node (lf 4765294659) (lf 15033368672) (lf 4765294659) (lf 4765294659)) (node (lf 106993846205060452603936802) (lf 82472499068936) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3457381) (lf 891803990382395424) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 286739) (lf 3375481) (lf 13556596768) (lf 286739)) (node (lf 15235080355) (lf 8412526040109193527340) (lf 15235080355) (lf 15235080355)) (node (lf 97926090784102505085681668) (lf 1130496974085505032) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1892455) (lf 90169080578056) (lf 1892455) (lf 1892455))) (node (node (lf 1155085) (lf 1053944576715079738) (lf 7969786166841337839658) (lf 1155085)) (node (lf 90068884532267570048622602) (lf 8412670159695316156468) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1679437) (lf 137998775877654) (lf 1679437) (lf 1679437)) (node (lf 2023669) (lf 738667307118886924) (lf 2023669) (lf 2023669))) (node (node (lf 10403111059) (lf 8412490002516081475612) (lf 10403111059) (lf 10403111059)) (node (lf 132503030849709) (lf 8855401027962940342330) (lf 132503030849709) (lf 132503030849709)) (node (lf 9002984002601856041108) (lf 1103503965503078436) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3211535) (lf 7305604288900155785236) (lf 3211535) (lf 3211535))) (node (node (lf 87421711769747) (lf 1053941275965161512) (lf 87421711769747) (lf 87421711769747)) (node (lf 66524279136297) (lf 963886876543598676) (lf 66524279136297) (lf 66524279136297)) (node (lf 14832853197) (lf 16443293766) (lf 14832853197) (lf 14832853197)) (node (lf 3244351) (lf 111060741341206) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1597587) (lf 837755301926486044) (lf 6789167521225479897124) (lf 1597587)) (node (lf 125906229436579) (lf 94566053642284) (lf 125906229436579) (lf 125906229436579)) (node (lf 1630279) (lf 1103463281961631756) (lf 1630279) (lf 1630279)) (node (lf 1884388) (lf 7969759126551875895304) (lf 1884388) (lf 1884388))) (node (node (lf 112711552835717) (lf 116557293224020) (lf 7969885249331675054128) (lf 112711552835717)) (node (lf 1417261) (lf 7527109351664846848054) (lf 1417261) (lf 1417261)) (node (lf 5302214727) (lf 134700509429786) (lf 5302214727) (lf 5302214727)) (node (lf 2007269) (lf 7453223273088327909388) (lf 2007269) (lf 2007269))) (node (node (lf 12147990677) (lf 7527109337371195686940) (lf 12147990677) (lf 12147990677)) (node (lf 12282388643) (lf 954875276826345544) (lf 12282388643) (lf 12282388643)) (node (lf 135804250415255) (lf 1130525563401519142) (lf 135804250415255) (lf 135804250415255)) (node (lf 3440925) (lf 7231862348601457147924) (lf 3440925) (lf 3440925))) (node (node (lf 15944730714125) (lf 1008908577555300392) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015911276699) (lf 14228062292) (lf 105015911276699) (lf 105015911276699)) (node (lf 123710025195727) (lf 1130534363252768862) (lf 123710025195727) (lf 123710025195727)) (node (lf 3195211) (lf 7969732114849716273178) (lf 3195211) (lf 3195211)))) (node (node (node (lf 10000375941) (lf 123154631229480) (lf 107763145932836) (lf 10000375941)) (node (lf 56628540203047) (lf 8855446056262632734764) (lf 56628540203047) (lf 56628540203047)) (node (lf 1035945575865442438) (lf 1130514566540247052) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1957999) (lf 7969903241739952013320) (lf 1957999) (lf 1957999))) (node (node (lf 1433745) (lf 15033491552) (lf 108864402407486) (lf 1433745)) (node (lf 95119165653132) (lf 954863184614424630) (lf 95119165653132) (lf 95119165653132)) (node (lf 5704933443) (lf 134701180551200) (lf 5704933443) (lf 5704933443)) (node (lf 2056427) (lf 7969786150348663422988) (lf 2056427) (lf 2056427))) (node (node (lf 12282224791) (lf 8265105201110486532124) (lf 12282224791) (lf 12282224791)) (node (lf 1098979476296319124) (lf 117655797940296) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 66526963769431) (lf 1103489672657010736) (lf 66526963769431) (lf 66526963769431)) (node (lf 3457321) (lf 8191237155624174780436) (lf 3457321) (lf 3457321))) (node (node (lf 2214846487) (lf 112158239719464) (lf 2214846487) (lf 2214846487)) (node (lf 12819325103) (lf 8634112174264247173210) (lf 12819325103) (lf 12819325103)) (node (lf 6510288929) (lf 6124985639985762959368) (lf 6510288929) (lf 6510288929)) (node (lf 3391835) (lf 8191246166121964421146) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1122313) (lf 98965107179572) (lf 7969786164642314584102) (lf 1122313)) (node (lf 26940786663433) (lf 8633895980591412068404) (lf 26940786663433) (lf 26940786663433)) (node (lf 99740291233317385855918090) (lf 1130500273425743892) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 131407411994799) (lf 8191020978444014092300) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 2214731785) (lf 983047) (lf 130855440597066) (lf 2214731785)) (node (lf 16040468655) (lf 128655075131446) (lf 16040468655) (lf 16040468655)) (node (lf 48933972369477) (lf 1130494776941264932) (lf 48933972369477) (lf 48933972369477)) (node (lf 3260675) (lf 8191264172823892541452) (lf 3260675) (lf 3260675))) (node (node (lf 101165137297544) (lf 10469965852) (lf 101165137297544) (lf 101165137297544)) (node (lf 135802505339063) (lf 8634031101774372962380) (lf 135802505339063) (lf 135802505339063)) (node (lf 1558297154224209946) (lf 1130525564609478712) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3473717) (lf 6272631657866327261206) (lf 3473717) (lf 3473717))) (node (node (lf 1297054836638056464) (lf 14630469672) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 13624713411) (lf 15301804132) (lf 13624713411) (lf 13624713411)) (node (lf 15369789603) (lf 6272586614173472079880) (lf 15369789603) (lf 15369789603)) (node (lf 3359083) (lf 972870983906312224) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 1106053) (lf 3473785) (lf 999917870841004064) (lf 1106053)) (node (lf 1351717) (lf 819749698234925100) (lf 1351717) (lf 1351717)) (node (lf 125907840311491) (lf 1130507969201946632) (lf 125907840311491) (lf 125907840311491)) (node (lf 16040911075) (lf 6494001586253917896712) (lf 16040911075) (lf 16040911075))) (node (node (lf 42334217805837) (lf 112159514787912) (lf 7453367404769078444074) (lf 42334217805837)) (node (lf 129204361732267) (lf 117659824472116) (lf 129204361732267) (lf 129204361732267)) (node (lf 1495237412451287052) (lf 1130496975025029142) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2007219) (lf 855760899175350284) (lf 2007219) (lf 2007219))) (node (node (lf 14161240211) (lf 7527082315773431414812) (lf 14161240211) (lf 14161240211)) (node (lf 132503030833297) (lf 981886981401952314) (lf 132503030833297) (lf 132503030833297)) (node (lf 52232775721031) (lf 1103478676869480486) (lf 52232775721031) (lf 52232775721031)) (node (lf 3178773) (lf 747678904554356756) (lf 3178773) (lf 3178773))) (node (node (lf 120407060603027) (lf 954863182198259752) (lf 120407060603027) (lf 120407060603027)) (node (lf 1405189058262892584) (lf 8412724220483030745172) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 15101304989) (lf 16443326538) (lf 15101304989) (lf 15101304989)) (node (lf 3547567) (lf 738675003700281370) (lf 3547567) (lf 3547567)))) (node (node (node (lf 872488965) (lf 1008892087498440732) (lf 7231916400593078714404) (lf 872488965)) (node (lf 810742502000967812) (lf 8265096202707324796972) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 98530627489893313900199942) (lf 1130488178260787212) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 61030076801067) (lf 96766150443016) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 7527046280383705464964) (lf 981902375571374166) (lf 104465953177656) (lf 7527046280383705464964)) (node (lf 26941055082509) (lf 8633913996089433210934) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449731143) (lf 1130494776270176282) (lf 7449731143) (lf 7449731143)) (node (lf 8121147495) (lf 6789149493632830849036) (lf 8121147495) (lf 8121147495))) (node (node (lf 14295670933) (lf 918820090991411228) (lf 14295670933) (lf 14295670933)) (node (lf 6863008549520194945170) (lf 112158239719496) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 135804116066455) (lf 1130507971483648042) (lf 135804116066455) (lf 135804116066455)) (node (lf 3178785) (lf 91269397528596) (lf 3178785) (lf 3178785))) (node (node (lf 1279039888305586188) (lf 12482723880) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1126004372998078618) (lf 8634085150467459645526) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 122610245099727) (lf 6051162634893771505672) (lf 122610245099727) (lf 122610245099727)) (node (lf 3440973) (lf 8191102050933888303130) (lf 3440973) (lf 3440973)))) (node (node (node (lf 13221666949) (lf 1105960) (lf 7969903257133114802212) (lf 13221666949)) (node (lf 88859811120685952419553286) (lf 125355869110316) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 48933166964745) (lf 1130525561656688652) (lf 48933166964745) (lf 48933166964745)) (node (lf 62129856897103) (lf 8191327221019652587528) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1695883) (lf 125353654681700) (lf 111063828348996) (lf 1695883)) (node (lf 3288719399) (lf 963870383869182006) (lf 3288719399) (lf 3288719399)) (node (lf 6107586579) (lf 138000520839200) (lf 6107586579) (lf 6107586579)) (node (lf 2007261) (lf 101164465455116) (lf 2007261) (lf 2007261))) (node (node (lf 118209782210711) (lf 981870488727535644) (lf 118209782210711) (lf 118209782210711)) (node (lf 34638441930791) (lf 1080987063388209224) (lf 34638441930791) (lf 34638441930791)) (node (lf 66526426865737) (lf 16443113520) (lf 66526426865737) (lf 66526426865737)) (node (lf 3260715) (lf 118757188632596) (lf 3260715) (lf 3260715))) (node (node (lf 4228112411) (lf 1008922871206674472) (lf 4228112411) (lf 4228112411)) (node (lf 860289795624386718) (lf 131956025983066) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15101313244) (lf 7305577260705321746440) (lf 15101313244) (lf 15101313244)) (node (lf 3277151) (lf 8781650062872800903194) (lf 3277151) (lf 3277151)))) (node (node (node (lf 79791760605864921497911300) (lf 12080734260) (lf 7969822193439333613606) (lf 79791760605864921497911300)) (node (lf 31338833158153) (lf 837768494790950964) (lf 31338833158153) (lf 31338833158153)) (node (lf 129206509478091) (lf 1103489670777962516) (lf 129206509478091) (lf 129206509478091)) (node (lf 1080995317645164718) (lf 82472767504396) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 11879456909) (lf 774704900767809564) (lf 11879456909) (lf 11879456909)) (node (lf 12819226791) (lf 954865381221662778) (lf 12819226791) (lf 12819226791)) (node (lf 1531270608053633044) (lf 1130500274499485732) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3514795) (lf 130851279847436) (lf 3514795) (lf 3514795))) (node (node (lf 118759605059720) (lf 954857684640038952) (lf 118759605059720) (lf 118759605059720)) (node (lf 100617327796375) (lf 117661435084876) (lf 100617327796375) (lf 100617327796375)) (node (lf 121510733439179) (lf 16443228222) (lf 121510733439179) (lf 121510733439179)) (node (lf 3408183) (lf 8781388851895389683734) (lf 3408183) (lf 3408183))) (node (node (lf 1297089471455674384) (lf 15033172008) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 14161600707) (lf 131957099724906) (lf 14161600707) (lf 14161600707)) (node (lf 15772442819) (lf 747672307484590088) (lf 15772442819) (lf 15772442819)) (node (lf 3506539) (lf 882806686598234144) (lf 3506539) (lf 3506539))))) (node (node (node (node (lf 1597573) (lf 3219847) (lf 7231871364596804927524) (lf 1597573)) (node (lf 29139809902597) (lf 8633913990591875072044) (lf 29139809902597) (lf 29139809902597)) (node (lf 125907840311429) (lf 1130512367248523272) (lf 125907840311429) (lf 125907840311429)) (node (lf 16040911015) (lf 91268592222216) (lf 16040911015) (lf 16040911015))) (node (node (lf 81000834017453136398098442) (lf 128652189450312) (lf 8191327239711350259754) (lf 81000834017453136398098442)) (node (lf 102816082649251) (lf 123157382692916) (lf 102816082649251) (lf 102816082649251)) (node (lf 121509793849485) (lf 1103489670912180246) (lf 121509793849485) (lf 121509793849485)) (node (lf 2023603) (lf 9395503116) (lf 2023603) (lf 2023603))) (node (node (lf 46732801187861) (lf 98966515908636) (lf 46732801187861) (lf 46732801187861)) (node (lf 3691421747) (lf 1026922977675739194) (lf 3691421747) (lf 3691421747)) (node (lf 103367511432038939215151174) (lf 1103489671985922086) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3227927) (lf 882786895388737556) (lf 3227927) (lf 3227927))) (node (node (lf 6862900449933387776138) (lf 1026920777309929512) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1515701) (lf 123159530176596) (lf 1515701) (lf 1515701)) (node (lf 8265136760400524181660) (lf 1130534361910591562) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3211591) (lf 855768595756744730) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1409392645) (lf 85771236081692) (lf 7305739405685070168100) (lf 1409392645)) (node (lf 8412526040113556504708) (lf 116559775957036) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217821735768159698950) (lf 1130493675819008012) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1630363545428901930) (lf 8191183105831576469512) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 385041) (lf 14362402902) (lf 108863999754296) (lf 385041)) (node (lf 1351104630041640972) (lf 1080963973643829302) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 16040714443) (lf 1130507970409906202) (lf 16040714443) (lf 16040714443)) (node (lf 7986798647) (lf 8191102043237306908684) (lf 7986798647) (lf 7986798647))) (node (node (lf 1237015) (lf 10469572636) (lf 1237015) (lf 1237015)) (node (lf 1387139475112869924) (lf 1026937269984591944) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 9076770979996205891734) (lf 1130514568553513002) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3293473) (lf 7010555462912068419604) (lf 3293473) (lf 3293473))) (node (node (lf 121506572181645) (lf 123151745351720) (lf 121506572181645) (lf 121506572181645)) (node (lf 1564735) (lf 125358687682646) (lf 1564735) (lf 1564735)) (node (lf 1008928926708973726) (lf 6789032397843495747592) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3391829) (lf 7305739400187512029210) (lf 3391829) (lf 3391829)))) (node (node (node (lf 73735) (lf 981879282806915079) (lf 8781623046772594769956) (lf 73735)) (node (lf 1035923583015338118) (lf 131952938975276) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 50033081294923) (lf 1130488178797658132) (lf 50033081294923) (lf 50033081294923)) (node (lf 13503521126143398363182) (lf 6124985642184786214924) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1433759) (lf 128652189565034) (lf 111063962566726) (lf 1433759)) (node (lf 4228243499) (lf 119858981978166) (lf 4228243499) (lf 4228243499)) (node (lf 14295916691) (lf 138001863180320) (lf 14295916691) (lf 14295916691)) (node (lf 925793) (lf 107761535320076) (lf 925793) (lf 925793))) (node (node (lf 14563860629) (lf 123155772080156) (lf 14563860629) (lf 14563860629)) (node (lf 34638307581975) (lf 15301640264) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101272279) (lf 1130525564072607792) (lf 15101272279) (lf 15101272279)) (node (lf 3178801) (lf 693636808134836246) (lf 3178801) (lf 3178801))) (node (node (lf 6375858207) (lf 1080980466318344232) (lf 6375858207) (lf 6375858207)) (node (lf 1556656) (lf 126458870415456) (lf 1556656) (lf 1556656)) (node (lf 6913040483) (lf 6124994647185017716744) (lf 6913040483) (lf 6913040483)) (node (lf 3342691) (lf 882795691481792544) (lf 3342691) (lf 3342691)))) (node (node (node (lf 106507) (lf 954863185889493046) (lf 7305793449980110340134) (lf 106507)) (node (lf 10920724715757726105608) (lf 1008905279020531764) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 129206509461699) (lf 1130514567077117972) (lf 129206509461699) (lf 129206509461699)) (node (lf 16175186096) (lf 6789095450437302304780) (lf 16175186096) (lf 16175186096))) (node (node (lf 1543675923) (lf 981870486713860124) (lf 1543675923) (lf 1543675923)) (node (lf 1450033) (lf 7822338323837052616762) (lf 1450033) (lf 1450033)) (node (lf 121510330785989) (lf 1103489671851704356) (lf 121510330785989) (lf 121510330785989)) (node (lf 3260681) (lf 82473304375316) (lf 3260681) (lf 3260681))) (node (node (lf 50029725442067) (lf 11543085096) (lf 50029725442067) (lf 50029725442067)) (node (lf 9076653869361651925158) (lf 126457528238156) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 120410684874907) (lf 1103490773510832196) (lf 120410684874907) (lf 120410684874907)) (node (lf 3277113) (lf 96767089967126) (lf 3277113) (lf 3277113))) (node (node (lf 2885984291) (lf 15435874344) (lf 2885984291) (lf 2885984291)) (node (lf 8338874188302428700867) (lf 1130484879457419272) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 195719848542244) (lf 9127067656) (lf 195719848542244) (lf 195719848542244)) (node (lf 3285391) (lf 891817184522125344) (lf 3285391) (lf 3285391)))))))
set_option maxRecDepth 524288 in
private def p39298 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b4436784b3096e35548a18d52a43f18e41f5856908e1487604491aca427450c6c946f180c21bc2374c0fd0206470c65c40099b52002437483e2a41701cc0018140988b484c063490d82061bc242fc06102811ba68f191b905ee01ac36a86d30da21b3c1b583d704ba034c07081cb03d6078c01881fb04060714246885f0dd2335c65d8c4519ee34cc6af8d55035a15a415a890c8dd30184906920b243a1ba415882b3187d487616d8ce3189e33146ce80f3035a12e48e2520b8daa07143688c4319e632e466a8d3f1a920adc0d685691219217e0f380d32372482c64b400985ee01ac004820310be0f8a90dd217018d1bc637880c6a433203438f52178e3e485640687108de31bc438952138e2a0c243b3c6f30ecd001e0038438a42318e4652520d8102020c65c520781e230928fcc81d0e35471603091c4a3bb018401d80ef234b01cc06391a50df1002600483e3148f0bdc035885f86d60972004c2f7010e48141658da90daa1b44367801d005a00c48e1885f23f2033407081cb03d602dc059848d0386123c0d4800903ce481a004c02d238607ec17b92050596020c170920d00c200245238cbb1abe355408184b90ad218e423791dd0311483e3ff872c948f09d413982b10dd2359c0b38c208dd30b8404186d10d9e12cc31c8a47051a1d4c374870f018e03cc658856919d1002667b8cb519a23444683810301e600228fcc2f70da647e41eb520d85ee481416586d324160f5c1b58379193632641398c92a41700b48e180310da21b3c07081eb03ce123464c8c93191a329465582b10c7215a45235207a40e325a42fcda923f2217a680cd011812115468252098da60a144db485f805a470c018801d05ee021c90282cb0da61b44367919b07ae02dc05980e1039607ac0f3848f035212349048c99192e323c6558c93191a329416d808301e612e42b482b110be46aa904c061240e482417080831aaa341c6718d9d056203cc25c91aaa4131b3c31c8a02a40f33546998cb91a9234fc07982db0102040c004c4b90ad20022902c6d30d9e082c1565203835207ba900c06723ff011c03e46f18de21c840a051fd85ae018c8d551fb84ba0d540a051f986d60f8a8fbc1d5028147d601c8072a3e71d14372875f060947c6182913f04a147be40e8744a3db0e741f151eb903e1ca28f4c70523cf1ba48f2c73903dd478e36986cf059a0b4404582f323bd478616891df840a0ab23d8c81d0f3911ae40f870e80130624394872d0dd21bc438787b1018e002423551dd8e5a1ffc3d851db8e6e07c28dbd1b70e2920be36a86d30d9e021c04481c510760a1441751d981ca12b48ebc1ef23ab031c8e9d1a50e6d47460ad81c2a39f1b4c36891cd8112068a645cc8b035a021c62c51cb8da647261eb82ed07c5471e352869900d201ac1c1919ea38308048e051c58206031c386870f0e221b9437486ed0e6e1ca438f81f10312168c0a151c383c6461a8e0c06304de050412887210ffe1d228dfc14100e61c6c40e86f88e33207c38c51bd873e08e28ddc823100946e636986cf2367022c8d9512d811a44b28dbc2510de61d2a3f8c8210fe146d63a580c70de61c528d6c6d30da246b28d9c2f3055108e611c801d048146c604491aca35f080412851ad821e069a8d5c3052353031c8d3c75f234b20743864c8b835206ac0d68c8b18b2468e02780b2a3431b4436784b5096236548a18d9ea33f1b4c8cec0d901b60f5a8cdc6d32333033406783d6a32f01ac17b9195840609728c8c0672321464e03582f70406097a8c8c07d02da463e07c83e2a31b01b41f69182a317007c8c4c031046d461e36986d1230b02240d351838d461a64225844d098214f28b7d16f0f012066106820f0d591bde37b8818a303054c1c1517f830206ca8bec81122f720843b551778d6645da8bcc6bd086a147a8bbc325069d45d689880328eeb208c3ba51738262070a8b8c6b109b215742cd81310a1945be4118768a2db1ac41938137069d45ae26684f4a2d309241b1480990121a323e0c8150f81459e1ec867e8fab15b41d487898faa1f743c451658f7a1f3641187cca2c71ef43e4c8230f91458636983b707720ccc153472f8e5e1db640a876ca2bf0c6418880e4a2bb134c2b6515b8b3a029c0e251598d421a4c886515785e60a928aac2f1054d454e2cc841b094545462c7847d0945453e2a4914d899613ca8a5c01b005e10928a4c207040a0eea8a3c3b707764516045820505e60a9a88bc3f5222d450e04684bb07ea12328a0c307227f1d1440e875e87771b4c1dd513d819a03442e0513b80da112c3618448a2731e8c89bc7ff0e4144d6193834ca267035c06e8032a263081c10486ac8a771b0c29d806d0976112a897c06d09761122896c4bd091944ae26280e4a253043427551278b2a129a892c69b0d4e14f2891c595095544863698b2ca23f1b3c3698b28a23b019c88dc0f900f94466033807ca22f023425d84848a83150434e853aa22b1b542ed45bf984215a461545bb8b7e03842dd511389c613943558695069a444611a822f0065443e3518695221b167436c510b85ea0aa2884c20b054918fe232863e8fc720843f151078d461a54882c5950db1440e355869d03c2078c1c0510188ca15c287fc117034143f626e84df006543ee10582f104c943e62d184d30ad543de2a6843508b5) (ReplayFast.packedGroup 6 0x1b5436885db0b7519860b08c0288bf21144b54241810e03dc16492388347082c17882ac831f1b546d5818f03861b3c3c0896b0da22f5462f83bf07ba1a44351839f1552047c5d5850d0ac215745f085bb255a168c665418fa5361e0488f8dab08be4a8c90e8089077e0f7c47186910da21a9436783c111ca1fec0d180df01c20794655818f192a098c90292a504ba183c64b8351192600c40fd8aa90436123452e828d194a0c543a984b10cea207c3308cac831f48743fd81a3019a037c04483bf07be238c36a86d10d9e1b4c1248bf1031e06940e48241192623841358047180109061df83df07ba0144164831b073e09020c7c0cd243a316c04486cf0036063c470896b036230cc16480b2834748743fd8089077e0f7c1ee88e30daa1b4436981a3230e0724016801b01ee2edc64a88e1073e4a7a470cc9304d601f460047fb877e0f7c1ee88e306be1fec8c3802d11c22ede175825c91c31b3c1cf8aa9253e2fe4677821b14ba0c5494847fb86be022447186d50da21b3c36980df0ff607244b581a5005a097463481b118811fee0f280cd01be0d7c90e8089077e0f7c47186910da21a9435086cf0da61fec4b581a5005a006c12e80b3016a31a4164835119de2aa4110811f17d62eac20d860c8ff70d7c36788e111ca0efc1ee81d103521fec6348bb71a5e03fc0b68c0d01de07bc955873b2432050a3fdc8e30ff6098a3a7c8030e9d1fee34c86a30c4a150c9568da70a3a364222fcdab0f02447c47183bf25361b5434886d10d4a1b3c36992a307822f5447388e507be32c490e8c8f06be334c1758263240a4a9412e860f19aa0d44668802d006207ec554821b034a069c52e828d0392038418a80b10ea6123433a8b83103e338c675845f0cc31fec33052b1a50a2fe2957c1c9034936ae3c086d10da6331c044921d021206948c381e51b554ab63678bc4a5571b4436783c117aa168c2d392a9a3aa07d26d5c3bf07ba1b5436886990d9e1a8c098816b0a7a17545ea8bab17f22f145f0854b0b4636aa5dbc6d50baa1a64351853d0d9e32546698d2f1a5a14642e58bb691c71b3c47152a782ba0f7237bc6f70f894a9617591948f031e0488f52a38d9e2bba3c0c6cf0f022bba94fc0890da21b4c0d381a30daa00b400d8109253e08da950c2ff07bd4a7e16481c88f9f20843e7478186464a6c3678bf90d760e3c94f8aa907521e043c28823102a1da43bc833f06c608841248beb17e21b6c3158bf6a53f0e7c34886a51ac632f44bb834e90272054409529d8e2a031a94dc6cf14054a6664d921d19791efe41087bea52f0c841a0529586420ea2949c48d1ae94a4636d8bf6a51f0c8419f528da49635d2945cd75096635f2943c0890d9e1b4c943528983c60f5a943c2ab055200b406f9186a50b1b745f0521d83c24872940c0890da21b4c940528381121b4436980370072312463a9281821206e40d2527f997218e466245bf8b7e300a31bc63705fe0f8a93ec2d505ae345293dc4c50b81495625a84b124a949e636981e706da0f5a93ac0f523a125de08491c28c6f0bfc31b925705f61b54367897101c2078c33c8977038604b44bf816705fe495c17d86cf12e2038433c927504ea187c606527585f61b3c4b880e10cea19e41cf927519de09063158240a4eb0bec367897101c247f630f867892ef244c07080cd01a625dc8d191fd24ea06b430f8cd2a4eb187c65b51fd8c3e31028d1c0cd01a6468a4bbc6d50da21b3c42280b30172007c029848d094521164228977186206ac61b4977836206b462f484598c232c40d78c3a8c6f0e2436a86910d4618dc17d927523fa05b40b3850d073e25c406681e303864744489884501da03cc61d49718da649ca422c3bf24f246e44228977228225c408f8c6aa4f31b4436982671446292c5099251830249428fec97f04de30928a0c2fb05ae018c36791fd095a19e433a860f0cf645049155277869608da93ac63705f61b4c0e59273873a0f5a938cce3039e3292928c32124a149be1cf8236a48f491c64681cd191d49b60e58cd5039a073c65c921d192d49ae137897e8ea320743a846379b520e241df86cf0da625fc5118a5d04ce0e7450c824906460e7c52c8a6114260cfc3b987690f2e208c3f58781074e1b6c31b85ff14be18ac52b52698da21b3c69f91431a79482636791fd2412280a933c08b05e61b4c36782a9055e47f2932c2010c220962931c80d0e8d49860a08c96a4bf099c1378c08a4bb1cec92dc80d0df947d6031826f23e9496631c8d24a4af002469452559a4a450c691525380c2031c90b8148a4a30cfc8b783a8a49f208c3c0524d81c20f5a925c6d10d9e49268a18d90a48f073c0ea8cb08ed71dac19f52459a4a18446c65243903e1c128d4d1a9060d490636886cf196e33143089143198548fe6c892231b4d48f62ff91bb8d1a46ec3f0523b8ca22f5291cc0510165485690a8746a447130491152379a4a308491580f122814746043804701651bce36a91d08dcb12cc25b8d8c800f1d143a586e50de61be43d280068ddb1bb438880c6a46b031c38687110dca1bb437c87a1000f001c03b5233818e10e43889231901a1e82917c06300ca348a916c1fb055948ae1008252a4530fac28e843ea4471b449115227805a0ab2912c2f3055946b60438cd7039a073c65d91ad1931488e29985c4a443)) (q (ReplayFast.packedGroup 6 0x1c3440e873725b60f74101911f24ed1c1607492f323ca09940f181cb01c2036402f80990e0e1c14406881f0e3e1c3c0a380c70a2a147416f82e11ae635f4313844ea5e707946d3525581c2037c36784af0966364c6d792038c4e19e28f2d1e503ca0d542318d2f257235240bd8dab01c2037c06c80d30da21b3c12e80310f2612346d786391b39479623181e30396038406f80d300be1b4436786d324064afc68e8cd324aa4b949468d15250e0ab4157802d006208140d2848d19de06a4692808523ca207c382809918824b2c68c82d904ea46aa946c46324aa09940f18d1d257e05ec6d581cb01c2037c02f86cf01060b7c0638711101a1e849468d250c7234c433c860f2452187469152e5806e00e4620928118d14a36231925504ca0384069805f0da21b3c8a1848d1a460f941f7851d086e115469052558da21b3c92a520381c2037c3679203234312e425a91a10cf2189c6c85203a57209940f192030f421e8c40687ff0e221c849728d37251a0b843c98d7ca5cb480c3d0880d0e224ae40e5805f25e6335407792e5010a1e4c06392fb85ce352a979d2030f42203438881cb00be020c16f92e9a5da031a680c0e101a6017c03786d10d9e341c8a1848d1a0a0f941f7851d1a0210da901d20325cb4ae41aa81e30396038406f80d901a6017c36886cf0da609740168031034a12340d48ce31aea34fc077808305be475a971c73703dd480e95c835504ca05ec6d580df01b2017c901863904c6183c31292291a79465606f80d92329480e1aa826501be036402f82630c1e48a43c986251b290996231817b1b5607940f1921d0396017c64a8c8f193a32ac95c80ef25c6325c04182df018e1c4440687a124060d541328ca50c721e4c656426581c2037c06c80d300be1b443679143091a328c01883e507de0994650860f25bb115421c522d8c1e097a901d21d03ca32ac97181e3193a118c64a92b9192e0b7c64780ef0396017c04192f28f27038406f86cf23f9118e0bd8dab03ca078c90e81cb01be034c02f86d10d4a1a643698243070e480c3c98c8f193a32ac07782e325c64b6497292dd018e30cc386870f0e2200dc40e881f101a1c0c3738747245a09ac64992b7192e080423181a5035202641428abaa45b037c06986cf0da646bc128922d192d4b660f183de8f2701bc3c992d901de481c66b52d98f26480c0bd8dab03ca072c07080df00be4ba4137826b19ae33dc96c87ff0e421cf497052e9a406072c97482e3237d4be606f80d30d9e1b4c8d7825125ef48b466a51bf80be482c3ec874b04a2003c00291bea417017c380872324154bd625c91a08f271e4c901921d03c61a9434c8243070e269290ad21504ad4ba6901921d03c61a9434c8243070e079402f86d12506336c6bd80ef00e61bfc3ff92e915bd4bae671914319c14ba639e87210396034c02f86d10da605040a380fd0b4606940d481f08f2709ac976920303ca072c07080df01a6017c36786d325d20b8c97592f519e6344496582ad187e07ec03f879307954bd695b8d42a5e7031c1e592f18e261ffc3c852ef99aa4adc66852ed81de339a975c2e3240605ec6d581e50396038406f805f25b21ffc3c883caa5c3072c069805f0da21b4c97052e9a40605ec6d581e503c6072c07080df01a6017c36886d319b633f407792b71a6e4b643ff87210e7a4b860a081ef01fa4b82901c1e324064b9e1af8d78a3a7031c8e981f6a407078c1ef921d25ba30cc01b81e519564b8c0f18c9d05c6323c07781cb00be037c97280c70e1e207c373870d103a1cdc37c870302f636ac06986d10da601cc122846324060692231d21d191e038406986d10d9e00bc07e8109091a005462d8ca508c606c404d52dda43a079465592e303c632741718c8f01de072c02f80df25ca031c386881d0e6e1be49408c5b007201cc1358c9325ba0902972c08300fe325c9658c32a5c71b4436784b1096a32948a18ca2a5c306a40d2528d83c6336c07781e51af6072c02f86d10d9e4a3463a80ff028614746b991431aea021425880c6a51b078c66d80ef03ca35ec0e5805f2502312403f80c7096212d494652df9a9a0d7c64c52dd835248740e581ef191d4b6e0e581ef19a14b6616e820101061b3c3898749018e096430786590cf246846d752d78da60bb494452d58206075404183a506be061c95292d3a4321caa235c015018e11ac37351df8cfa19ca67bc6cf0da633dc699808b23bd1e4e367878f0f2620343ec87470e2a0964063860f097246841778678a56f081495b52d1891a3552967c23d259b081416647a78f2a1e9a965c0870d9e1b4c16282a8a59319f433a52c7a2fa4a3a962c051058e4b0e1028236a5831c3c06352bf81de334a95ec10101fe32dc90e8c94a577072c8e79246a573022c0d152b78d9e1b4c04582c305554ad692e81ee948f080c52352b3840608da957c3a5030d4ab602f80e9255930c601b803918ca30c41208c6ea55b026403a92aba4b61c1a952c10302814a8e36e8b5aa53f134c2d1856ca53701ac952523981060a2a3b5c8210ed548168c381090391447e04486d50da21b4c00d805500a24aba88dc2e90559068e36786d3034536ae0c78cc700de0e745f8d21d0d4a1a640b7897707011e0e410878291cb017c07781cf03de0504471d2190e7523863ff87568ff7019c024911a8f03) (q (ReplayFast.packedGroup 6 0x1a643678cad0c5218e48a18ca486b300040f48c950e160994646808103d632741718c8f01de072c07080df00be1b44367865704a6183c9508679193232b43088ca32286329425980c70e1a1c3c40e881f0e061d4c1ac8c97074a18e4148470b81be034c36786d303f608041568c968caf07ac1ef81e9000209946468c9503d6327417181cb0e961f643a3880d0f1e1c2c1ac8c9707830e941e4435984ca07a46468081191e03bc06f80d30d9e1b4c15492cb055e468461940018396037c02f86a50d3204fc00083590cae0efc171835f070e317c6348cd701d231bc97c8c3b0e8e4b2c4068cd50f1e0f0266bc35f18be0b8c0e591be99931b4436784b3096e4baa637c3bf07bd201e97880c684af201c12b4c6984ca32c262fc265196209ac137835f0da6335c9778c47874a2aea32bc0010cae336a403d13f0615195e06f80010e4633a41ac80e10d9e201c32b82d705ba0b9466b8cd519d646e418a86748caf099465880810396038406f80d300be1b3c369865706b633641ec8cd701e2311c67586790cea183c33d830b0ec620343a3825324564bda623ccd70972499c9048cd4900f09c41378cd907b2335a391c1eb19b51c6e41088070d19195e02f81cb25f21d2c3ec87232549118e157828a86b30004669428381c2037c12ac6cf259100061ac8d2903d603bc13281cb01c2034c02f86d10d9e09541418c4708c61cec39e880d0ffe1bac37e871f0e8e1c4c3b2800100e609bc12382451976357c0408103018e005425883e525a1000607781cb00be000400181430cae09bc1238d5f018e1474258924b1aa9195e28a80e101be036402f865719ee357c16e922b0a3a183c2278d528caf001400080ef0396038406f805f0d9e0b5c18580c704a619ec32b86751b51118e14180ef0396017c0f781a908c61c6c390881d0ffe1be43af87130e92317c03980350002001401b8d590396038406680df01a61b3c16b83050616031c12982af0cf6195c059867518b1317e1378d5888c7072c07781ef03ee0a0c1f181eb04ca118c1378cbb1abe06ac2e58c6f02d63572231c1cb01de07dc14183e303d6099402f8c5f0206050c2318da698bf332c2e584631992050c07f816b18bd311e369828301de09940e580df01a6017c367826b0e121be437e881d101a1c6c39d876303ee07bc6238cbb05ae0c1415782b1055232e2623c1a903d6072c08181ab035a050c2318d5f18ae322416b830515bb0abc8d144638da2168c4f7428384aa0d6c1ec8d6a84ab03bc13281cb24420a0c12a8cbb196a4adc65c82dd237e09c41ec8cbc8507072c91080ef00be020408192a511ca1c6c39081a9035a20743ff86f90e261d24384846307b20a0a384c05f04d600ec039428381de072c1418c3f188e4adc1388c4305ba46fa141c241050609c467d43599af2072c1ac870901de037c069805f0d9e1b4c17191bf04d62b741548c6902064a94472871f035206b4406878f07be0f141d28c43048233ca634c265198d2b7638481cb06b203bc17191bf04d6488409f86a50d320e1c13280e101be1b4435086cf15ba36ac65d8cb5256e32e418a8675199a49fc31c9143248218a45754add839603bc17191bf04d6038406f805f0da21b3c0408103254a2394390871f0ffe2034389878f07be0c5406383c50cea0e940c08c6115b6194c56e470986b204fc13281ed01de072c06f805f196e347408192a50e12239438f8c41035206ac4068c690f1e468c95f8d1505be0f061d283c486b304fc13281ed01de072c06f805f25ce32dc68e808102060d6468d870918820f040d481ab18d2468c15792bf1a2a0b7c1d283df048233bc0b5803b03fe34b414587550ea6203440f86fd0e3e1ce403a81430a9a07da95fc2af00be4b2c1638d1919de0b6413a803b060a01cc95ed25b0ec50f063848c4104ca32dc07781cb01be034c02f86cf0da607bc946873d07820e943ff8d150eca0ab415492cb040a0abc68c8cef04ea0c12384c265196e020407781cb01be034c02f86cf0da606b40f7928d0e7a0e943ff8d150e120aa4157803701314a360818081030e4a0e368872b0e52203440f871f0e72050c940c1f10a2a171c2dd520b82d6176a8d0c0372341095607782650396038406f805f0d9e09ac0fe91bf24160b943ec8ccd0e960952910c0ef04de0b5c8df425584aa47963078678a34306b404c4c619a964adc68944638396038406f86cf19ee080416e80c704b2488430786791ac10a0e07781cb01c2037c02f86cf237e01cc16b82dd05ca001401d8cf704aa4b2c30786791a9509960e580e101be034c36886cf0da60794231826523ca0a0c6978cd3251a345494382ad055e00b401881a5091a06a4692808525ca4afc0f788e50e7a4af43ff8c690e124a0404c8c408507038406f86cf25724bcc63091a1050531860418d4285070a0c382d2b91a850a0e97691e504ca078c0e5805f0506000c941814105be486a141d2ed25e6479413281e30396038406f80d901a6017c36886cf0da60a0c0d2802d005e03f424681410e421ffc38987a3018e0b7c170825f1aea35f43078627245235ca141c1e30396017c14192ed0e0a031c16f8d788e0b479413281cb00be1c34388881d101a1cdc38f814101fe4b8461d928118c10a0e0d4817b1b56078c0e5805f0daa023c07481c90e0a0abc14182b5018e) (ReplayFast.packedGroup 6 0xb8464b8d491a0314745da4cfd98f2079c677800107b206a41e2923504ca4ae490681cb00be031c3868711103a203437c871f19ee06b46498cdf0a3a35bc62b82411a22326e13b91dc9927017c64d8c330482324c01d827700e533de0e5805f236a323c668c51d028531e60d483c5246a1e4c677826500024ae490681cb00be34dc6be8cdb05c206ac0d680c718ea312438782412346207c67e82af0dce1d4c67b43c5a46a1e4c1328001257248340e5805f2526031c1e28c309897099400092b9241a0a2c14781ff1a26344431c8d00986348d43c9800104ca038406f80d901a61b4436792db091a48b41f78cc0878b099400092b9241a48d40e5805f0f264a4c063870d103a1cdc1e2878f078a099400092b9241a48d40e5805f0f264a4c063870f103e1ca41d281870022040c96e84571b4632a40af810119051e3e9688cd4878b099400092b9241a48d40e5805f0f264a4c063870f103e1d4c39480cd01be036406981a90f1e0f144228add074a4b840c6800f02020a2c63c82af00a602ca56eccd5035631aa1e2c78f0352099400092b9241a48d40e5805f0f264a4c06387130ffe1e44387881f0ea61ca406680d315ba0e941e2818d19a2003c625828b055e02cc6294add8e0a00023c7c1a904ca000495c920d246a072c02f87932526031c38987ff0f221c3c40f875319de0bfc0c083c519a21e3c002803b186233cc61f8add05151e3e3c785c719ce099400092b9241a48d40e5805f0f264a4c8e9478f80024ae4132920d0f264a4c91a81cb00be031c387881f0ea60604388880d0e261ffc3c883c519a205fc0d4871f0da21e3c0f485bb0a2a4b9c9758143191d4bae0d58cdf18b54b9e1328001257248340e58cdf25cb325c6198c932346118e0ff846299bf017c0a14cd1835a335466881ff056a0a2a3c7c793246a099400092b9241a072c02f9293018e1c4c3ff879103020f140bf81a90e1e207c3a986e7077e038406c80d30daa1a4436886cf0d4607b43c781ab035a320c0838c4b02be337c972850b082a123401984a703f6468c00a82af07d60a2c69f52e5820e1a44352813d02ba0d3266fc0e1019a034c36886cf091202d4627856918ad312e00092b90f264a4c91a8265241a072c06f80d900ae013c9708c4a8f1f000495c879325260efc91a8265241a072c07080df01b2034c36886cf19d6335467492e10f1e337c1f7848c878b000495c92930396037c06c8203078a097296ec26500024ae490692350396017c3c99293018e1c4c3ff87910e2220343d080df01b24b72970c05f018e1c4c3ff87910e2220343d0845507ce4b7621c860f04c60f161aa83c4a5b7000495c826524ff36ac93f8ccc88e318e423852d1839607ba95fc6d10ad22562949c2df25f548b6388880d0f420f94018805f08aa48b421c52358f26488625b8da8a4271454901c103028546d63918ce8a34f18e459451a18d9e480a6c3c2df074a0044009818d08d20a426aec05f246934b68a18d9c9a3714749294cf780024ae469b8265241a0384069805f0da21b3c01d81ff002a0a341f28639252533be00080e101be1b3c677867500120f7a677c7930cfd1b963728d95095e367a66ccd7b03d2327237ec6fd101a1d8c18547938f2600021acc70d018d000600081e707be0a0c1ac4cd7a41a32e4100870a99a7031c8d3830a98d318746a943598002079c1ac86578cae0b941738d1c8caf34c41718d7c86b336a4976800103ce0d6413286d10d9e195c6978d7b199631a46a483a519a612cc25b92131b39334e6348d4904020994665808103960384069805f0da21b3c063870f0e22207c40687530f420a4431c8d9d228612346c983e507de184496e8d8698d3099466580810396038406f80d901a6017c36886cf0da60ab401881fb040a12346888d9d04d612cc385860f0c22112c6c946578002079c1ef84b925da09940e580e101a6017c36886cf0cae36ac65b8c69241a32e493f80c70c72450c24687112482330c1f283ef101a33043d092dc98d309940e580e101be0364069805f0d9e1b4c15692cb256e00c40fd8c37196a01fc135870b0c1e18442258cc28caf12e497681cb00be0204063870d103a1be432b8c6919a61c249774c6989724bb40e5805f0102031c388880d0f42195c634870d103a1be4381826501be034c36786d319ae33642b48d3f05524b2c15791a1189d33669768d4304ca037c36a86d125964adc0e28959035a1c2461f4cd78daa1b446928d150ad24b2c0e28c41035a2562634c0e101be034c02f86d10d9e1b4c22e848d00620f941f782ad1a76345464692688caf12e497681cb00be020406387130ffe1e4400081e70da21a8434c86cf0cae450c3148c68991b184496e4c698002079c25c81cb00be020406387130ffe1e4432b86d31af20e94592924b18bf1844694465783961b4436783c10cae35d23c7c6d10d9e1b4c66d8ce3074a18e42b48b1480030004654470ba36a094a32bc5690c722f521acc00104ca1a9434c86d303d607a41c38c9d191a32541ac826f04d6326464992b7192e0e9432b82491575195e00081e9192a0d641378c990506099464681eb193a09ac64992b7192e0e94385808105c6323c07781cb00be1b4c3c7865716491e3e65686d10d421a6436786d305222c8c3a98629103e450c3878ca50966031a32bc6d10d42)))) (q (q (ReplayFast.packedGroup 6 0xb8466a8cef07b234d49348ca1051e099490680cd01a6017c36881a915ba06b46218241009e468c67980b5007609dc24780730df220743d6846f0caa0c545eb41ed8f260004677817d19420a3c13292b9241a072c02f86d10d9e031c387881f0e521ebc0f683d903ce36a462481890022040c6518c97228631d2624c26500024ae490681cb00be031c387881f0f5e0a3c67786d10d9e31246259143189e00440818c7588e23292627c6cf0da2312c8a18cef1892099400092b9241a072c02f80c70e22203438f870f103e1ebc1478c4f191e338c23881430a2a31d2627c6cf0da2450c0d4826500024ae490681cb00be031c388880d0e3e1c3c40f87af0e1a207437c828f19de06b46498cdf0a2a31d42388d67189e090464d8d0698eb038406c83e50891312e0d4817d19de099400092b9241a072c6708ca31aca06b4626824119363412624c1a904ca000495c920d0396335464b8d35035a310c1208c9b19e507b6387881f0f5e1d4c394920d03961b4436781ed1892062c0c480111a860e946b98d7d228611c46ba4c498396033406986d10d9e06a4625800f18fe35cc66d9143035606b46ba8c75189218e4027846f091e02d263fc6d10da631e61d28b18801f33ac6be8c8b074a0abc0c6800f0515312e9538adc98770e9436786d3234d0f06655856919490a3e0be80010396038406f86d10d9e0f040f581e9051e316c6258c791866450c8d0928b074a332463f8c3a999332b42598ca498ff017c9464c3383d207ac0be826500024ae490681cb00be33846518c3302064a0a63cd2b91a7a46843914c5b98b60b7c1708d73234235f262dd2b91a6e34f48d0929298970a3c1e081e903d605f41328001257248340e580e101be017c36886cf018e1c3c40f87290ea630cc8a191a10f1e312c0c3800f02060a449088cac98970f04147878f0e22203438f870d103a1cdc0f585a103961b440c283a519b2336a3c7c70d103a1cdc00092b90f1d30ce6518d3d1ae6040c957428f878207a41478793186630ee6648cea9867000495c817d0e4603140bf8181035233bc132920d0396038406c805f035606b46d484b32496329463f8c4f1b1a09048d18d07055e00ec0ff828b0eaa2034375871f002a337c1f2851508911c8e93484b31a950a3e1e081eb00024ae43c9828f252648b2147c3c103d21e4c0c081a902fa33bc1328001257248340e580cd01a6017c36886cf018e1c343878711103a207c40687370e521d4c3d7871f0f22118c8a18c3319d61c8c6718d870c7211b4147848f012e0abc05c8c3a986705fc0c081a903d233bc1328001257248340e586d1035606b46198cdf0a2a16ec2e381f69867316c619824125c9118e0d48ce1035606b463e8c4d0482468c2318d048f23099400092b9241a072c02f80c70e22203438f817d01be036469e8c97254a0d543128262878305f41328001257248340e5805f078a32843c98da905c2031c386881d0e6e1e441e081ef19d10f063c88001257205f41e2826507821e4c6d482e1194248340e586d10d9e15a4625914319c647146524c4b82fa099400092b9241a072c67091c519451e461328001257248340be8ca10396017c1e287931b520b84063870f103e1d4c36886cf035206043c88c791b251e460c081a904ca000495c920d19de05f465081cb00be0f141e087931b520b840638711101a1c7c3d0870f103e1d4c36886cf0ad21e448a18ce3194a06ac0d68c7f189e09048d182af18951e460bf818103961b543698ca319be168c2eb8b1c878300040be8ca125720f021e4c05f018e1c4c3ff87910791328607080df0da21b3c64492f51b2649546964c89a34236421e0c3c503ce30c416f8265241a072c02f80c70e261ffc3c883c098f333a48a181ab035a36746448c570c72468c157828e878330c416f83c098631b443678d731af6450c2b48d74878b49a42b48d4882fb099400092b9241a072c02f8793246a05f46668cb918620b84063417d878a1e4c00092b90da21b3c369817d18f22c5465081eb1a6e35f48ee86391ae9328663c921f246a1e4c1328001257248340e5805f1a26031c97092dd236931e60be921f078a072c02f8c79194207ac391928d1939328690f92350f26099400092b9241a072c02f8da91942031c1708d3b0206325a650cc7919ee040c6504c79a43e48d43c9817f18f207ac69d8cfc82fb05f490f83c5246a1e4c1328001257248340e5805f25a24b8406392811a2710bc36886990d46150c6898da8a5c3487c1328001257248340e5870f103e1ca40c492dd820632a2968c17d243e0f1491a879304ca000495c920d0396017c0c28cf7018e34ec940c1eb245b34dc1708d7c9a77000495c81cb01c2034c02f86d10d9e36a41708c971a9214742b48cdf1a7e1c8424687ff07ca0fbc3d1843708aa34ea66cccd92502337a67bc711101a1c7c386881d0e6e487c1e281cb03de33da650d21f246a000407080df01b2034c36886cf195615a4652848d245a0fbc650521f878a48d43c9826500024ae490681cb00be04fc0f38cd91a6e35f417080c70e1e207c3d791dd243e35d28eec26500024ae490692350396017c1e287931afa34dc17080c701c2037c06c80d30da21b3c246922d07de35c20bec18102fa46d663c81eb0f2631e46d481e7085e000495c86d10d321a8c2a18cfd1a27) (q (ReplayFast.packedGroup 6 0x34620c5c001191a13140eb808100be1b3c0638711101a1e843a3818b19b234f464982f523c9336636884c50b8a14540eb80812446328468a8b13192d328636782f50c3a19e2649c05f0d9e1b4c6918d3d1aa6022c17a82ad04de07ec129418b8da2000426285c50a2a017c3678d9907d610fc307818b0cf132362628c758d9e30c617792c8964b149c2ed4b1382060d7c929417f9b5e0b8425b80810002017c36980c70e22203438f817f1a5e0bdc1eb835506f24a94655417f85c212dc040805f040205fc308870b04de357a007c00f1b4d118e31484618c222c8a1e4c2e9259505fe040800100be1b4c17683d719d20d541ec81cd08c635ba0becc8b0132118404fc17f0029003e976809f001e05f41e48b13001235e2589c00f25ea02040ec809f02fa0f246d482e100be031c388880d0e3e000436982eb1af20f5c1aa83790cab4a9465443c983b202041d292ed25ea0b7c1e4417d813e19540078b13164a05f40788d7905da35620bec00f0caa027c5898b251b52023436886cf01c612341f783e505a6450c97a81d90102017c0638711101a1e8461882ed18ea05f430892569863003c6d4805f186234746468d70964b1b44367869922861a8431486d3074a492c6d48c5f16492c4e9768b1298eb348c62d8d529627003c97a808103b2027c5898da905c2017c0638711101a1d1c36786d10caa450c6c882e10002017c3698d291af2080430883d706aa0962589c00f0d321b3c368865522861a84314809f0da60e946d48ca116491ba61f780f70955027e36786d10caa450c00086990da61a8c04f86e925720f1469b82f707ae0d541bc8c970a863354081851d11ca060458946e9801e027c6d48655011a4bd40ec80810da21b3c6a18c7501c60b4c17982e9091a30c468e8d4d07de1844078826f0dd235c263acd43001e36a432a8c9318ea0b946944c758da21b3c04686d3055a00c4245848f05520abc34c91430d4218a497a81d90102017c063870d103a1c0c6458c53093a4b2c63a4ca19a5218446c8409f8e0a195404686d10d9e027c071848d00620b4c3698d4305d20aac6508cd381e23562650c00f0d321b3c368865522861a84314808d091a0fbc24492f503b2020402f80c70e1a207437c8c9b18eb1b5436786d3095619fc0588c7503022ca45928651165531d63678c749937017c6988d951ac2362c137803d08aa01da04fcc930e0a027a649c0f101d2350c6ac92cb18a5027e00783bf0cae1a6436786d10caa450c3508629011a4bd40ec808100be1b4c063870d103a1c0c6d48d4305520ab415780310916123c04f818116522c943288b2b0cfe4b2c6298c8b806e027204fc48f055e017c063870d103a1c0c34c86a10c521b3c04f8c53259602c433f8c7592da25ac3288966989f367c35086990da6313a62dc26f2411313e31492451649312e137830a9867017c36786d30116068c1568d25004600c40fd820505ca341c135870b0c1e112c922478fa4b61d52007c00f1b4d1c8e137830b227e46ba376c1cd19d105f602f84b50dda017c3d08747087211546908d51040209bc129400f82fa0be417782d301c603542b481d90102017c36886cf1b32450c24683ef1a5235646c88d8304de03c425a803d08aa003c06346e988aa35720c2c26f0e1505f6391818500021b5436886cf02fa1e3c33a86790caa02348a18489091a00c4012801f07de039425580a901ee18ac11d86e91866312622a8d8298671b4c57e479380021b4c1eb83551aaa187c16a91c11a491e468af83d9238d1e3e2b484bf1b311c8e00086d50da21b3c0be82df0caa02348a184bf0912123433a86790062009400f83ef0cf6039425580e7015203dc30f862b047636440ec808100be12d46858d291ab209ac66946558ad236620c2c1851b4d07b633d830a830b07b432a86cf030a023436884bf09121b5424683ef0956007c012803104ca07b400086750cf2039405480f70c5608ec6a18d0b1af211bc6ac46e9986234146a9846f856218da0c2c1ed0ad211bc0c2818100021b4c1e08d7505f60f5c1aa88e519c511be6d381ed08de195617d8d7888df1b3c2b48d99011a1b4425f84890daa12341f784ab00d2000407280f71af249e41f14463840209c48db80c6851f03dc1f142658da6022c36782f5055a00c436884bf091907b61d2817c83170bd46a1417d8ad21b4436786d31b32023425f848d0062350c17a82ac801f1c4492d807680034bb4000826501c2037c36886cf02fa003c661914323424b6a007c28f02fa099400092b9241a072c07080df00be1b4436786d303da07ac0f48c5b0f26003c619914308c6062c394881f0e1e1954063418b8312062c08183a51939118e06f80e1000205f40f58c5b04ca4ae490681cb00be1c8c3c780c6801f1e4c0f681eb051e05f436886cf0da611bc00784632286195663c928a88c7492c372400f88de1e4c06f80e1000205f40f681eb18b607a41478cef04ca4ae490681cb019a017c36886cf018e1c3c40f87290ea61ebc007846322861954081818d074a35e232acc9d194a361c23844639ae60e94231446f8f26037c070800102fa07b40f58c5b03d24ae4391879083db0a3c0be826500024ae490681cb01c2037c3c981ed18b6079c6d482e119aa325c374846f0312479c394446f80024ae40f6879301be03840be8c5b1b52) (ReplayFast.packedGroup 6 0x30ce00786d10d421a6426084c5030a320c6838d2895bb34a40eb808100be2b7463a8657018e003c36886d318c236a463c86cf0da2450c21781d70102369c685926905d230ca685c06d001e000436888c71a1603941748d429a1705ec36a80f708c6339c0e281ad257d318600780010da21a8434c86291a7634146304add83ae003c040805f0da21b4c56e8657018e1c3440e86f91a522c641d28d43256e1c246854c61801e1b443698c7918c12b7607181d7001e0204000805f097e130c6cc8da71a5236441f582e3018e1c3c388881f101a1ca43d08cf7245210e421f8ca908ae145456e8da299ef1b3c67b47af903e1eba6a8c08b05d203926a6c08d091134ee36886a10d321b3c3698d950c522f4458c8bd5118a19441d28bd71a7a0ba4690c6cf0da6022c1548d13862e0392683c6291a0b18445e84cf78c1e477a56ec0dd0d4a1a6456e815902ca0dfa56ec1d701c6035c04086cf0da600b407e8107055a06340c483a515b9003e976800e98d3157c29f4257818e485c0a1409f8002017c36786d305f60f5c33a867906aa19ec307861d18d2348c1378256801f1b440078001013e170467b85c499b705ec36981cd248e336c67ec37907ad33de36a8cef8abe176a675c0f7189133660e68ce682fb05f41f283eb1b32317e36886cf13ff0234246417d896e1b4400085c50a2a017c62f843e813f003c641817d001e13146d484c10d421a646bc809f1ab2002469486290c2209bc4ff409f8002038c369817d001e35e41eb8355098a36a4256808100be339c0e6809f25720de46a18ca905c2243204fc00f02fa35e467381cd07b235ac2628da9097a12b4040805f1a520b943088271013e1c2c1008d4299330b6c1728d1899270d7c31c8ab6990713046c8417da5da05f2624c06b05d603920c5cd991b5218e40c5446398a60f246a1418b885e1a8434c86cf0da6118c694417d8316492c624800f031612f40be86cf096e36a46498c6f811a1b4436784bd091a0fbc1f28c7505be020402f8d291ab2360c100826f007a115403b86f9103a1b8c3a28015235e04040818357190632a40ae8d6a98931b440078001031612f42e28515011a1b3c24683ef07ca05f416f81d70102017c0638711101a1e84624924a9897023436886cf091a0fbc012848905d6039407b91229893017c62484368317062c6cc475386be2aea0c5c00f02fa062c66c84ad074a12cc23387531b520be464447538d9e1b4c00084ad077e1a9434c8c6f18ea1b943a98d3124460d7c1c38ab6964b49740fb418b82fa0b7c0eb800f0102000402f86d1018e1c44406871f0316312c61d8d8d244613045928ca49897062c0be82df0102075c02f80c70e22203438f800f03da32646258c9b8d9e324a64cc6d1000207b42e2851500be480c3a94c4b8da2003c00081ed0b8a14540be82df0102075c02f80c70e22203438f85a1188230c617e8b13a47e32a23a9cd95244632b217ec1d701022c4a0f6c4c1098a36520c5c17d031630ec6cc418b801e1b3c0c581ed1b3e131464941ed99320be46d4418b986205f416f808103ae017c0638711101a1d1c386881d0ebe003c367818b1b3e34946aa84c504de48ac30781ed0ce1062e0be82df0102075c02f80c70e2220343d0870f103e1d4c394870d103a1d7c14083bf001e000436886cf1b0e06140c585c505fa145421f860f0ce219ec6948c4b1ab132660be82df0102075c02f80c70e2220343d0870f103e1d4c394800f1b0e062a618c00f0d9e32646cf84c5186132660be82df0102075c02f80c70e2220343d0870f103e1d4c394800f1b0e062c1778da88317000402f86d10d9e06142e28515087e183c33c8da8830b13146d4417d83ae003c040817d030a350c1329221249506163688001097a171428a808d0d9e12341f783e50062450c1df805f0da6350c0d18265055a195c17480c70e1a1c4440e880d0df21e8464d8d9100be10dc21f84550c2234820bec18b02fa12cc6cc417d8e0a062c17381d7001e350c04f817d001e075c173808100be031c388880d0e3e0614620c00100be1b44691922309823254592d2130b89061604582e700be031c388880d0e3e1c3440e875f077e000436886cf0da6061406d80e30b8a14546c892230a4e2c941378c41189b0aac157830498831c44406874700be00c40fd82530c1e460a592c05f25be051c64c41858116000436a86d10d9e1b4c15482af164a1c3440e875f05ce354c137830482fb0b9c04081d700be031c388880d0e8e1c3440e86f9085e05f469292451aaa09bc129800500e505f60408d2907d6022c02f80c70e2220343d080010da21b3c3698611087e14542e280e3055a35640fd8184813f022c040805f018e003c00086cf0da60ba495b83c905520ab415781fb013e30fc0be8d8c987f1b543688b258982171459285c082fb1c3c40f86e70e1a2074381808100be3414626803b02f9027e040805f018e1c3c40f86e70e1a20743818c3f007633ac6928c4107d6027a675c05f0c2209ac3854c3f8e1e207c373870d103a1c0c040805f1a0e30fc1f58037013f027c04c418b801e062c6d44c618e1a207437c8d4b0116068c698870918c1062e36784c50316324e17c91fc8317000426281d7191a324c0c58ce12446328468a8d33192e09bc671c35f237d33866c88cd9895e3662649c2d905c6))) (q (ReplayFast.packedGroup 6 0x436886cf0da6195c5e78cc7243a069c01680fd055a492497681a2989b038c06b800f1b56000436886cf0da6061425e8cc71b32069c31c802d055a350a5e7c699031a1a842178629001e1a8c6d48cc71a52369c308921d1952150c3a2c51d1781118e34c86a1085e18a43948462834712b40078dab00be068c04180c70e22203438f89eb0c7234943a28ca493d7017c65687451a61068e25680e301ae017c0d18d15192e02141af80c7242e49823c8c639192d1d161af81408e53352c3088d1488c7345464b835f15d506366bc8c7508c6003c36886990d461314261818d198e31e490e87451951063600784c502fe130c25680dd01ae4bb4177800100be1b44369818d1986020c16f921d034e031c65180fd0e22203438f81410e520d7c69147458a863402391c2e31a29118e2318d788e2b02248e781a700420424387c72301c9118e9768c75001e13140bf84c3095a037406b846305be020c000805f0da21b4c0638711101a1c7c3878729198e31e490e81a70e2a32a2394c00f0002017c36886d3198648740d38ca3005a03f40a08355176d1c5607e8cd08e1f118c04182df001e13140bf84ad00be031c387881f0dce130c25f80d70e521c546cc47298106003c6d5800100be1b443698cc31a4636340d3820108d203f40848015007231f2231c70508c51c8e07b81c888e31ec437c446398ea118c177800f01ae12fc26284c308e206340d1817f05c61c52231c0e908c51c5604284ad05de003c02f80c70e2220343d08cc718f233dc90e92291951063600780010da21b3c3698cc3031a34f2238c00f00021b4436786d3196e063468a41a3801e000436886cf0da6331469f818da44e069a0bfc1db03be32ac90e8cca82fb34746d486d10d421a6436786291ae618445e7400fa5da003c23840c380be1c8a007c17d02fe068c0c686cf095a030c00780810da21b4c6ac8c9b1a5209bc8a089ad050a27aa0c6c18d1ab1068e23881a302fe12b400780010da21a9434c86cf0da635e464d83a51a521c546c891431b3212c4589923f06be0e1c558471582fe12b464d84af096a36646378da68347068c238c17f0da21b3c6d484b7096609966c891431b31068e0bf8d43095a09946508ce082ff05f40078cc902fe068c64c86d113dd07ee8a18628831b350c179818c834705fc66480010da60bec1eb81a305aa07ec1aa80811a520de464d8ca908e231e408181d51a3507ee66481a305aa00040bf86d305f60f5c1aa808100be1b3c13791af0e961d143ec881d0e2a1d7c063830b03b219ec63c8674834705fc17d8cc9031b000436983d706aa017c3678d430116068c8dc82ad1a520abc0fd826f05ae47c20bfcd790f221c146448cc90102017c0bf8657018e1c34387881d103e1be43948cd9189a35e400786d10d9e1b4c1d28b152496063492c8d30831b3224040800f074a0634001805f04de01ca626cd291912020402f817f0cae33240be800f04de1b443678d430cfe36a4626923b18c1313604580c70e1a20743af86cf0da61c2c0fd8c4c99b305fc00786990d4210bc31486d11a5234146d44c8983ae35e20bfcc891992003c36886d31a5205fc6bc4c8999921b3c3698d291a8635e4171808b05ea0aa40eb82af191133260be8d5882ff09bc0bf4c9984de495a644c08100be09bc8d54c618da22f5a619cc991b51195693e82dd1a3105fe1d289ac82fb00040be82eb02fe12b46198c8925ea36a42598654986712b425784b50cab1b446d38d99189617020bfc17d05d60004619817d05d64ae4040800100be1b4c0bf8c6107ae0d541bc8cc9191236a432a8d429993020402f8d431762195617080c70e22203438f805f0ca9320e6a18c7f1af12ec66d48471898636420bfc17d05d64ae4007808100021b443698c6107ae0d541bc847104aa36a46648103190605fc2e287050a2a0b84929447198c205f400082eb0da60f5c1bc83552572003c040805f176236a46648c8302fe12f46a18d9905c211c2641c42f0d321a8c2d0854319053326630817d00020bac36983d706f232a2238c0c708e21ebc3874c838da234025d8c42f01021b4434c86cf0d46131463c85431a8632a462081030a3a2ec4143925298f313146d34c619af2003c36886d318f21c140be48e391c607da238c3eb08e105fe0bf8d4898831b443698b189867075c66d4c3183ae07646bd407980be01e23c8c00f18fd05f600086a50d321b4c0be82ed07ae0f641c18791095a31d447fcda925ea12dc91f47919a5233640be800f11fe1e446d483d9010230c23c8c2ed00020f6436886cf0cea1e446b58271109530c66188d6a91ff33640be88ff1b520f640408d6b1a5230c600082ed0da60f5c1aa805f05ca031c3a3c70d0e22207440686f90e8e017c1388073000a094247fc00102fa0bb436983d706aa0f64007808102f6017c36a86d1098a1bb46b58d2919ce09c467b8c3105ba118c04781ad038a23fa618d215018d1bb60ec86ec95bb0b748d7417d9af2003c00086d10d4a1a64367817d095a2b7463a92211b22450c9118387199234a41af8ade95bb12b436886cf15ba4bd46d784b7096634b469d4add895a31d20bec1d70102017c56e8c3318ea195c0638711101a1e8438f8da902fa310456e8c3303ae020402f800118ea195c0638711101a1e846d4817d0da2171428a85a11861) (q (ReplayFast.packedGroup 6 0x34f4314872915d5030e6638009030a35e40618c74830b0bbc3528699070e000436a86d10d9e303c69b8d3f1a2a325c03380f906be061426180e5010e221444084a708ca21f20c2cc970da21a643518c8d1a7a150c6a4851d0ad22b4a004c009198d05161d286cf0da6469c04f8dae8013350c0048185244605146ba83a5189d051634c80090d42350c0a28185244618a42d086cf0da6062c68e8d731b52184431c817d164606043798962831704fc1d2818b162506166cc81851af630ec6d741858ad2320a0a2c0010da21a8434c86cf0da6303460b8c21185a0e9431c8b150b7e488c3148461183d00260048c748187366463c809f8ad231fa037c0011849003e00782df05ba3472007c7231a6d00266a184c500020f743308001001200041d281610b7e3102004c161182d00063698001028a01bc04f82f707ae0d541bc800f0012491c0d184bd0e290026007809f00120512007c145013e000436982f707ae0dac1f18bcf028a027c00086d305ee0f5c1bc835525721c5400781850345027e0a280010da21b3c369809f011a2f3c0d3802f091a038c25e83d706aa068a04fc14500021b4436786d3179e02240d3802d244a2f3c90e809f1b52003e037800f1b5649b431c9270813f05144bb8001239e027c03780bd01821b5436786d305f60f5c1aa926d039246b40d184c50cea19ec0618d2883471b4436980890002069c07e91cf0352487403781a311ca077467441a3991e074c655406f828a01bc9768259034600261b080088347051403792ed04b2000436982f707ae0de41aa92b9011a1b445e791cf034e068c38a81a901fa12fc63082e11b510966037808d00021b4436786d3013e09640d3802f091a038c25684bf1866104212cc06f013e1b3c3689143028a003c02f86a10d3232dc6618cbb04de0b5c1ae8da90c5212dc3088cd710a2499a04fc145001e000435286990da60bb41eb83d907064874663406f828a027c00086d305ee0f5c1b586d3179e00040a283d700de2fc20d1c6d10da6022400081a701fa00b48e781a9028a0bdc1eb837906aa4ae4035805f0e2a318406884ad01064764063840f191d027e0a286a50d32027c0d1921d19a6095696b83d90705068e077800f1961027e0a280010da21a9434c86cf0da6027c16983d706aa2f3c044921d239e069c1c181a9005a03f41ec82ad0caa318204fc14500021b4436786d3179e02240d3802d244a068c12a800f1b56017c03786d3013e36a412c84b7096634a432c865324d209bc4db8285246d027e0d184ad0da21b4c5e780890002069c07e91cf0352051490e82550d9e0bec33c83d706aa318404f84af0f2632920d1cbcf028a104417981a30106021469f41a3801e36ac12a8145179e104417982fb04b236a402f80c70e1a207437c81a30c72316c69244118da21b4c0448001034e03f401691cf035248740a2805f0d9e0f5c156835518c2020c063870d0e22207440687370e3e07bc0a08c8e84ab0514007800100be1a9434c86d305da0f5c1ec8355070604fc90e9299198a32dc0428747018e12b412a88fe881f017c388880d0e3e47ea1b0c4bf19350d760078001097e317c0179187198d09963c88cac84b3355469986391ac1068e36886d3011200040d381091a6631ac8fa8d14831b171463485c0828b0f7c6bc818d00021b5436886cf0346051495c82eb0e2a09940468489091a1ba462441458346003c00086d10d9e1b4c1ae8145011a450c2468cc3005e069a0a2c35d031a195c0d1800f1b56000402f86d10d4a1a643698361011248740d38715070e008401780fd05d210442e2851508c6103c31c8d251b1a3294100835f04b20512207d21d1a7e325c0ed840e88c7017c6568d4b1a6236540ed835f040227ac12cc7210ffe1d2412c860f0895104617486d10da6022400081a701fa48740078dab00be05fc6d4840f24d23494652820106be2aec0a082850e4228643ff830f0e922bc43288258881f1b4436980890002069c07e921d001e36ac02f8085096618e468a8c9706be050439087ff0e26031c0778cd486c3003c6d5800100be330c6668cb7198a0994036808509664adc1e482e91a4230fc65a8c3702fe07f413580e90e161944502435d831a195c0d1800f0002017c36886cf0da6118c2e285150dca11740468489091a123c018802f07ca0fbc8c38cc1199a32dc920803d08aa12dc21f879d0f3e1e9440e881f0fb21e64373874b0822103c88d800f1b56178402f920d197208049159265002a09ac1b0835d09a248f2372c1a30da2000423185c50a2a1704217818d0cae1a6435186e5243a31a2372c42f0dca003c02f8ccd196e3314132861107d64adc21f8cb50f4a07f413587d90e96094a231c699031a1a8421786290cae068c007800100be1b44367817f08c61174046848d005e0f941f79187198233349208455096e10e446e87a1101a1c4497444638d320634350842f0c52068c0078dab00021a943518bcf243a1c541c3854305d2118c6d48639248a36743a28ca48e2b1b5436886d30e290996007927e834706340078dab0da21b3c626817f03464ae49498c6f1762350c31c826498df037495c8bcf243a1b4436980d70002069c01680fd189a12b45db835525da369c6548d430a3a020c9294c61992e239466a4bcf801e331a0d1c00f189a05fc07180d7031a) (ReplayFast.packedGroup 6 0x143a285c6b10a15144635885108c971b3c32546478d9e191a1a7c6b3069d0d4e3598352869b1acc1a643bd8da60ef21dcc6d307710ed636983b48cab022487f41a1811206820cfc089033d069604481a48b131b442c4444d80da1132227c06d089d112603684488083117402041a38116068a329c6b3226912361fa912e891301ac87d4469800230b2231c001185511860008c2888bf000461044518002307a208c0011835103e0008c148793000460943c58002303a1e0c00118190d860008c0886bb000460242fd80023002169c00117fd0a460008bfc8517000460142838002305a132d2b500e509662fb803284ab1dbc0ebc8030eb5061e07891f480fb020c0eb83a500fa061a0c1c04701ea44620a2c06d08a101f614888e10e59010600486a50d32010490e8254808300240c1919b233e0bb436983d7028a46e406981a3003a02140e581e703d64adc1e482af00fa00040208c00828b060c0a2825904ca00241ec82ed0da60f5c0f386d10d9e2b6c1418047233e466c03e42838002300460a835b181909960a28cc700120bb4369818307ae079c0c581eb03960f6436a86cf078215a46978d6f1a920b741ad92a5156e1c840c087ff124e1d240e1812f235e29bc1c88aec84b30514663800905da060c1ec86d50da21b3c0e28bd500121b4c1eb81eb03ce1b3c1e085691a5e35bc169835b124d051600482ed0da6060c1eb81eb028a0a2c66341458012060c1ec82ed0da60f5c0f3806f04b207ac36a86d10d321a8c17e81c302d214f41418da904ca051431c8d151a6a351c1ad851915a50a0e00482ed0da60a0c1eb42fd87b20bb436983d703ce01bc070919b0da21b3c12091d1062a19d46d482650c72345469a8cf306b609a44cd428b8ad20a0c0a24259998e060c36a8009038a096417686d307ae03843678d430c7236a433a831505150b4e67481ad18ad0a2e3688c41050a292a12cc00905da1b4c1eb81eb03ce0f6436a8465078215a46748d2f1ade315c1ad81ad094e24820c1c6d50d4a1a64367828b070601bc0c192b7079207140ad8259108a058c0a9878112d61a94348834d05fa11941698917128a23f41c88cbc85fb1b444ac42d38ad211946978d6f1a2209a447e418380de1a64352828b07060b4c0c186d5038a1b3c0ad845e85a700248e380f923fd060e00486990d4a0a2c1c181e70daa1b4435081c50306488c64686291b52331c31c8d1519aa310c69e81ad0c22255423284a71281060e66386d50012071403782ed0d321a9414583830da2060c16982fd19d10b4e36a81c50da20b4c17ec569106a056c42242d381ae1b3c6a4814505a6315a0c1cce700121bb403786990d4a0a2c1c181e7238e0bf400486990d4a0a2c1c181e705da471c03780f901ca1b540e280850da21b4c6a186391b52130c0c1922f02b62114498828723b10bf617680f90dda02142b48d2f1a92315c03182dd035a03ac8ec42d38cea06b418a882f10510a2e1ec8008808300046018c050b7e30245fe8103008206b4075809903121c0c40e872684b31b54253400980120f7a0a0c0ff028105160a28d4883db00bc21541a38d9e1b4c88d418d80964472004c00907ba01bc0d1818c834f19f418d41a381f248020c6c6d500de059c07c806701121b4436981c9034a006c03e418b80c2018c64a40098012331a0c2c2eb0d9e187c8ef400980120f7a04fc203047500266bc8d99013e00243828c3b1b51027e04f800905d61b3c26292c88307339c0758c52813f35e46cc80092572369c04f8d4282ff022c885414980ce012c03e41458c7236ba063c08b0d9e1b4c8f082a881871c4c063400987be331c0048d78806b06b44a140098012037c06980010d4a1a6436786d3028a30846928035070e32941af81491a7e030c15641498da6311a0a2c6d30012037c36780d3028a00243528699006a0e1c0bf814882fb018c96a41498292033406c91ff02f900d601a806e82ff0a0c004417d8daa129c6a183a502fa32a41af8d2882fb1b4436786d3156e2ac42328aae8293000460783a50315002636980090d9e022c1748145855a01bc061c0f9001d024636d8bd6806b05841ee400f8046007403e40098d421a6436786d30012003c66381d703aa30c46ba8d1d1a6e36a464e92230c7218a46b9817d0c22060c591400f801e32fc646817e801f32346184009a41a00240618cc7030a05146bc86a50d320e1c36983a5001e34943a98ca4801f1a9434c8387001e10bc1d2818b01f209641d286d10d9e1b4c43c887b15622adc233856904ca18e423481031a6236bc0f682010b8a145417e81490e421c7c3ff880d0dde1d5c39580150516061c01a8091055e06a40598c58828b06140618cc70d4a1a64004838700021a8436786a30c52051460b8d751a3a35cc6d48c9d0c2218e40be8ae90ad20d6c6bd8d6302da14fc3c041458d32030c3508629030a331c3528009070e1b4c1d281451a4a32946cf924506be2ad20a2c1850186331c352869900120e1c0a281a30da21a64351818c83470e9436886cf0da6068c58a8ab10c72069c69841a3874a062c0d18259834e30ec69841a786be32a20d1c0d101ba1b5436786d3156e119455791ff094d062e00086cf0da630346008c93185906160618cc70d4a1a6400483871a6e345464b835f030a10bc61f86d1078a2b7a0c2c6a10d32))))) (q (q (q (ReplayFast.packedGroup 6 0x22c4438840d07162152206c4cd011a021c04592970ee21d0427b84050816103446b87e711be119476a8e3b21220a143c94d1d836206ac7444d1b9e1606c47404d19835606b47324d15835e3a82689c2f10416097a688c2eb1a01342e02980b69a0f27644e484071375341610882130d593406101825e99ef018c0fe86e299e7040c12b4ce9890e27fc2c78c7c99bf0214258835899b703b40798db499b3172c729422584d607f41124cd781ee0b1405b4cd583c60ec40cf4cd38986113a668c2e90c8e0a9a666c2e90586332e10282a499931b6c5b44cc580d23312604c4e11811331e2f08602998b01b42a04cc39dee12cc7764cc181160bcc0724cbf8dce1bea65dcde90c72379212bc06104ad1e3e3c792389973080491c4cb780b200ca65ac5f30d8a1ab2658c0d1019e19d2656c31301520b32007c0e301a2003c12f4cab83c2043c0ac4ca58982113a635c4bb18d5328e0e7921b028d3286175831a993b03dc05b4c9b879a0cb41da4c998b3a02c40e44c9785da0f5a64ac5930bb5324e2ef85fe991f132c2a384f4991b04bc1a74c8b826e32261cf834e9907164c36c4c7f8b26142a63ec4e10b0531e6084819e98df136c2854c6b87ea112a634c5fd181f1d6c3f9442d981e125a211c423003e10b2630c053093a0fbc2124c5b8e8a0cfa62cc6a90c19315e2d685d298a71ca424b4c4f8b1a136c2864c4d864e0eea624c7bf0fc617f434384f2988f136c2884c43873e0d4a620c41b0a2130fe0a98c3b8d8e150a61bc6c7070130c626c850e985b1cb43204c2b89b21432614c41b0c1930968b7929698431b1c0a98380983f0a741dd4c1b8a8a174a60bc5eb0c8d30562c7847d0b01304e2c88c08981f1c843d94c0d8d8e054c2ae853c981306642c14c058fa21f0427a413982721442601c5ef0bda00ca187c30f1a2530062b085d297ff04c4286478783ae1e1a5fec733023e06d25e7c743057d2ede18a83de97630a743244b2382d6070a58ac29d07692c4e39487d295db0c5433f4ae986420eaa56ec205054d2b6e2f0864095a713342b84abb85e60ec49444731892a1ca43984ab7803608da55ac58f0b0d2ac602980b488e335344ff83ef224510e61a58055047901de21c847100ed2abe16d82e71d95026601f806101d602640a091f90e0502660d8809893d71acc357823c933717c4323409d81da1244021809c92c7165c0e44955807a115421c847100e9250677886111dc524c64988dfd01d23a72498c0ef01d6370a493c0470169245e2db84e10b0123fe0f0810f033d23f62bd865491c30454193819e91bb03e4440c04d223121f60e8826490f713842c585ad0b0121e611c823b06520d3a12cc5f904b1214687684b521bd21162cd86d887f3167405b43f787f20fdc35648358b2a128a417c4cd0ad520a62d181f0904b0c941a6482380d2079c0724821a3f2476a40fc0492231069e17781a6903b0f440724815a3d20262406c1eb0fd9202e33b86750be21932404c66501c920160838158900701642124801a4861ce23ffc79908511fd61ad86ec8faf13143eb47ef86f60dd435647ed85f644aa3f3c5eb0c991d2692e81f08ddf1d2437747e586420e9a3efc5990a191f7601b80728fb700c421347d9a29208da3ebc2fb0ced1f2e0a192d303111f161aa92528f77166436c47b9819a0f5a3dac4c30f5b0fb422547ab8de61da23a4c7490e1a0e4a3d2c237041219323d0c60b08511e7e8fc86ec8f3b0fb4214479b839a06ac01c82648f330fcc1f886ac8f2f1dd43b44755899a101427943858eaa4864376437d86fa1a7c1c2400780ca001a29dc53b0a7901f616f807c8f2b0b64185479380fe4ab23c8c06d23051e2e36991468283073c0a04781839e337a3bfc07f191516fe00085be8efb015493b407780be01da039c05f00e501d602f807484a3018c128409d80fe0272146c0830519062604081888877019421d443980ca10e204cc07f013111b6042846c886f019421b443f80ca10fa21ec0650879094e0318252828701840a1414780c2051a04dc07f01351de640a88088ee720543e5475d902a1de23adc8150fc91d6641087b48eaf20843ac46eb901a1baa3a9c80d0ef90d6640e83588dc72074371474b903a1eb23a3c7970f151d163cb87728e871e5c3ae47358f2e1cd23a0c7dd0f891cf63ee87ba8e671f74399472d90061fd2395c8030fd91ca640187b88e4f200c3d5472390061f9a379c8230de51c8641187ee8bcf1e542f3471f8f2a1f6a38ac7d910011c4e3ec87428e231ffc3eb470d8ffe1dfa385c7ff0e791b9e40f86e68e0b207c3cd46f5903e1d02370c8250dc11a36405868c8de7201434645e78fbe179a00ac6f500291bae37580148dcf1b9c00a46e38dc60052132c0ef00be0992377c06315b91bb6081806123ed1ba60358bb68dcb022c8aa46618116455a242c08d090902ee04380ba816f021c05b43518d660d4212ec06b04b9121e04684868917023424546498d9e1922130c06b04c1097e035825e84c701ac13142ad81160ab2152c08b05490a9e04582a68553022c154465781164422155c08b05550ede36983b68a1b1ac428645838da2160a326c6cf0c99161636885848b0f1b442c345818da21602225c06d089505660348158816b021c05a40b3810e02ca05cc08701711836357860c8a271ac4289450f8d62) (ReplayFast.packedGroup 6 0x148e6d9806b00d200940108017004614542ae8ee308aa35a486390751f0a3fec85d85290a4603bc0e784290f4217ec30390430d5a00ec384826b03fa1be437d91f90dea1e040a3822702060d541af83391f820cdc1d790b68f43009400b87a09de31b74429400d801a10fa771c06d217d3b5628a85629d9701a4033811b02dd3abe28186d89d4b01fc01b809b0e0e1c0c92d921906b201cc123885e9d0b3a147d181af1d353a160d881ab1d0931062cc8c409d4311f43234e9d816212aa6e5c4db0b1a05ac2884cf383aa33ca6e4c0d9004244340d04db5827a05ba6d9c0dd01b2019c36885c108c536c66d98dcb1b6206b46e44db39b6636d40d78dea9b6706c40d58db29d2f1b7441e407784461812009c013000a01da740c31507c539c62c78d2e849f1c2437c824f06b13996034806702ed25561f38954913b408413a906a913322742a385531131227644e854911711eae3d5833e9cc720b42fe4e3984ce09ac71c4e61916a324a72dc5910db138a618a82369c4b09bc13590349bfb08c46fccc59069937a636383f6800f001c1294de5855a370e19683b69b5f16440e44dab87ce114c21b4da785ca094a6cfc01f004a00ac01890fd0a1d3676899844a9b33130c2254cfd85ee33f26cac0d1019e19e26c9c49d1b230fbc2424d8d83a2475a2bdc57b2309362e40c825c9b0f0ff43564d838b1e11d448b47cb83aa040c0d587ca9afb108402a860c9af71cb43e94d798e8a206c3664d7580d2019c0b84d738da61b626b8c4d91adf1b1c3564d6b89ba109a6b3c40909f21f0c3e387230e8a180c34483429acb10246b1c5e10bf93586341868511cd357e2cb85d69abb0e6c8bb4d5989c2160463585429aab101c2fe4d53881231226a5c1c50386013c05b4d4988fa12a26a3c4931a871cf43f44d3f8bd60a5c3244d3d8d8e14e2634c5e118d218ea699c32b02560d42696c5e10fc21c8431d4d218ca2179431d4c5b81620b320f6c01b03d923b602980ba91931784460c5ff116b316c3f54895810e022c11882ce910b0b8412b486d90e2047c41f486b843a181241cce7709223e22370c3590dc1069e2ca8d3681ab069c06a80d3107121a63a084f29097167425348479e363c240d68e62834f23d40d388b510d120ee2ff882d8e461dba415c31f0681069e0d38894904f025c2328eae8ebb164c2ad8c2a87873c540d68e5c834f23d41d2808701160224699886b034e0f0c41388ed1a42185c2cc884b108e060404b8e7c878700a4157801924de0f0c06a802904ba032400c808b20321d74816826f2232380a3aec08901163eac06a802904ba0f6446043c381aa00a412e808b04360f0c3ae9065010e022c1358d2d1bc236ec1ec8e291bf20d7c0d6882c8ebb059c1cf88ed10550f0e0648019011602247d9826b223237ba0d3c86b074a23d469980d50052097415780c9011a022c1428d3d07b20f0c0d3864a8787221441d88c9078634842c9886c8787021c04483c30eb934f606a80d318b92326464858b10d934b613582671c49230669688c1105934ee8bd928e9a6f023404384a69a470874678c5e10bfd21ae69a88f51a6621aa62ec3d707bd23b604588ed18ba06b40d78f1898bb23b4043808b1cc206ac74948c1810e022c75281ad1fb521ae0468019011600a404486d90d2a1acc3498d2313d6161c3268d3718ba21ac4608cf1109534de00c802913d61acc045882b104e20ec678c21b050a33c262ec0870112060461a8c5d036232ba69ac0d501a602341eb80089193232441d4d3391121b744694d2da0623dbc1af90189a5311942b54617811a02242c686169a4b458c27a4d21804e00641cf813c9a370a1423290951ef60d7c83148e789ea0d04441c7450f8d185e26d858687870f0c1af8efd1ebe06c4738440d8c2e1ab21e1c08701123e6478281b11cf50e9647a8883116a0e941df80d501920c6c1ef43a5916a225420683c31106210c1df808d01164a9c1ef83a510d223b414288e70cfa192a1d2c0d3004e0564046808903020e9268cc21d192523b6043808b011239f47cd81b11e0d22d665f86db11d90e9646388b5074a13842958588916b023443d858d11a6155445a4883881a220c4214cbf810e022c18a82cc9107034c06a83d7110523260c088c091074a9c3ae487f873e0f72436c6dd11910f0e06983c302ca035441cc3d707b90f0e1e180d3004e056444188c6874b021c04583a51d9206bc79e475d810e1d7468c8f1d035e3a5a3aec08701121d721e1c5db07851d7668d8f9e8787034c01381591a5230ac2068895078620b443f818110710f0e069802702b230ac09f808701121d740b0839f1a4a060441c86dd115a21b42ab811f1cb637246908f01006e03a403a83c31649213e1f58cbe9073021c0448d2d1e251d763ae83bf07b91d7635d83230dba20e40c083a90f0a1d741b2838f109d34c60c683e29a5f1acc36c4d2d9f4e06c47454d2981a603541eb92a69a4b1b7441c4d23804e006435986b10279220e04680890f2713842c3440d8f260f742068895027e021c04483bf1112070408d812f1a461b744414d239a421b744364d218d760c8c1c6834111af1e5c1b2487f90fe15544414889810e02242cb81c48f27021c044815d0381103644a802701a605648b881a9010e02240e081c5023604bc0ae815b0b3a164445388c31112)) (q (ReplayFast.packedGroup 6 0x174412280108cbf019c00b808300fe02147168dc51c9a127c66b4245801607c402e82e50c2212dc1f38045048a1ff432f483780d6019c70f47cb81b6032c18d47818f02048a126c1f1049a30723c0c4ed0ac5093600581f10f1e1f2c22a803901fe01ac02e8025002e09348038fe90a061d443d084251d3e3f8424d807f01d21c240fe884f201d09363c7800b01fe09342818751106e3b543c04837804a005c212848f01de00e4035871d226e490c37f809b00e63aec13587a11d6109360f8845500160364010824d0b3a163c0d08fc9035620da37bc4cd0ded09363c781f108aa01ac84181cf01de002c01c80ff01ba017401288ab0b22166c242856321ae145404284af07d61e0412b871d0e4a1b9c3d3824d087d22ae0f884550016032c00b80b51dbe06c441bce97106d1f2e22a80dd01b200940108c1d0b16165445585970ba20684242900721b63f2486b851d0ad21f2a60ec455183a000436c4c1da0ca3602472c4eb0d5921260d881ab1d151e3e005811b1ae91bae01f807f01fe073c04d80eb0e0e1c0c90c86eb06b2092c42f4751804a005c2508cc48e3301a40ba452383ba14740a141f183e201b480441f180da01a43a8871903e2073c7c541f19e3a002c077803900da01ac03490851f1642b407f818704de1be429191f90b8e1e0442481f121c51c663a88f1d001601b40358069217e42147c580ff07b23ecc47241f1839e03fc07780390df21bec37f91f90e321c2c3c0812303e2145427685c70ac51d4678e800b01de0364065806d00d601a40108017035206c40d590851f163b947e681cf0166067c15783a10ea20904162905321361c240fe82dd0f1d1d4601080d9033e0e84034806d1f1601ac84290ad183a061c1378ce30df2433c3a88cd51972426a662c5030849309e2c784a6983b01b401082d705c60b748518cd521192c96765800a848b486407f8141048a1baa465c2e505ba427245cc26b2071026e0d8809a916f032c00b82c70165080604182010dcd026e075809a9157009400b8593184d22663538510909315342a888ca8a33019c6ff400b8016019c71e8519001605ac7af474980d2019c6f3471f8b42037406c806d00d2019c01280210d461a6436882fd18be461c2a1851d0b7e22da291c74900e5002e291800b11323bc2005c00b1e0d148e22a800b0a3201b47808f4c8017146401280170016109428384271156148c033860b0aba376403580691dfe3cdc798851d1091002e005851902d6019c1698523115612d483280691ebe3bfc0ee871f1cd6128436c471f80ce0b4c83286d900d63cdc0348eff091e036402e80210b3a163c0d08f230e3e3c42455c06d1ea2002c44cc16b0a31213603680690d4e1a6c2a1471f81de2262127c7c70e8a0d1a008c8530dba2132005c5190016141c7a4400b80ce148c035806900ba3b8c25a8e3d1f0a41d40ee851d0f42410c7fd803b04d603bc03986f90f6247e40a3878100160044127843e8b571c9438f85aa8def1bdc279489982063a9228cc8b90a461684662806d1c963f6c2ec8c1d164a438c03680691132116486a8f8b0a1214644554c1d8b4217646628067183a226422b851708a622ac2848e46983b1684662806b00d2008c66c845521b242247c88f9f0a3a4164424c26b109122e62918c1d1e32336478e85a1198a019c28b85d31ef622e278ec06d00ce392278cc5a1198a01b403490b71e323c747c590ad0a32425285bc5a1198a01ac034845721123e4485b90b2800703c413782d706b2095c37c800300e542de28e909584de21227edc06d1ebe3d4422b8f569ef7172c6ff4e4b80da3f6c85f8457218930760368e4b20ca30746c7845508ae4362725d0630db133660338e50964b1684662806d00d2019c6fd8e4b19b2378c28c88b88a472c942918f7b21f642dc22a84572236425486c511b8a463dec2ed510b844644261a390ff905a181285bcb250a463dec87d806d1e3a116485b90d4a1f73dec2918b2500da019c72480671ca2019c2298e47216f176c84ac025002e1424613c595084930760368067184e30742298c18a123019c83183c8a0d7073c0fb5065804a005c35886af085111be23783c4a0c703740358067004a317c816c04108bd3dee592902d00ce3dea81ace4d09223712816cb25205a10040368f00a05b00042918b25004a005c81685d102d6158485d842920631abc36c502d82d6431a780c16b1e01148e29188ce9f670d7c8674f1980da01ac8424b2580da3d447af8523164a115478c84571e9a3d5c03382d31f663cc475787a09f6701ac79b826b10992c967af845508ae148c03580691dfe3cdc7a68f571e4603bc0e785610f423cc459287089d4b06b47524f5f80ce3762291c0670b8e148c6ec85c71ebe3eca03ec20100f93ece2918fb31fb7019c71e4fb38a46019c0b58e509f571a9c34d853e9f371acc8864f7b82d638f26d9c6330c6217a430645238a4636cc0b586dd1ef6115c22a8db30a4601ac01190d91f363e7e30584389f37214c82c826b21113dee78e8f5f8ab223c278ec06d21c53c6e8bd83469de301b47a84db380da3d446d9845508ae3c647a68f571d5e11547a6806b1e6e1e84798826b1de13c6601280170d621abc2148c769e17073c7cc4f09806e4692291cf4900d2019c0bb85230ac6141c783c06d1e0342fc77ec4552175) (q (ReplayFast.packedGroup 6 0x372897c4e30065446e88d8aeca25705ec569511b897e27fc1f78df481bb03744ff50fb8d8614e2874c5950bad435e0c08ad30f122ba285bc7410fd1425625f82f52129426e6bd8570a13312fc5765095855a00c44ff50918abe14e25abc5550aae2d5a832c38120c7078408781a0a0b320448bd87bf06821a2c27a4de5879a3792829c4bf0ce9093e12784f49237178448d50398eda0d1a59dc54f0ab22cea7edc4e50d593e9e2668ad322ca13ca607c5e1181e17f27b9cbd917ea2dac5e484350b4643a2616c68f0db1307661687d285270a5418a819713fe009400f8c1d05260b4418a82991d1608f2149c315032e1b4c04680a9093e039436c83d10d2e0eda0cbc4bf0cfd00860cb80208027004c0bb41979f4e11d423c808d052602c42c78c99032e0712149c02301b60ab20cbc197032640e414982e91fb63dca81cc2ad01ca08147f0c31305a13f6e02a82d09f672ba48b7928e981f303c3204fa78b1e066488785829f3f08143064f498812453a010c0210b1e160c2c78f489ef71a5436c4f73855a036c0194f5f8b063d2634a86d10db13cde1c6882a9e3b107c78cc2330c1923a69488bf88247048c4744f078db62aaa780caab1de31b6c5564ee3883e12aa76ac56302e1328e0308ca29d970e741be4e9d8aa6155449e4cd5849e13e2010ccd51d3a0082752c20b05e20ab274ec01d00360ab406f819e8043163c368903100413a5e2a985550a8e2d3a745c67f05ea18ac33c40218042163c255847908513356010858f08ea11e4368808d033a0a6436c8e8b19aa00cc35784ab00b20b4418b86329d174194255402188ea0b14054802099ab0a540cd80e4804302341ef82f319aa078c01080e49c9b1a2c1a04e4b8d7629ca716c5530aaa2a02290c6b90a411b8e07786e28fdb021c3f64e2584e23892100c063040135262c78d489ae31ac46b84225807608923cac0f30f2933de2c88cf68ce3079433847cb83ca1f2a04dc03f013537d62ce8e9c99fb079c67e4cdb81e2336a650c0f9194130262c88c08828301840a0477f81d21dfa3e2c6d10da6069401786cf239a03844ff81e300111c7e36980230d9e036c156802101b2461c906806900ce0bf4145810300da114401286d101ba27fc22f84af212201ac1e082d70e3e118c2e2851503aa002490387c507ad372619383b4822f079408b41f18c3207c26d3c12f1ab923f60f288fc8caf0bc432b4d358da634d26bad09b213211547164cc5998a02dc692c01d003e345615380e3090d001e308800699ef06642c24ce3833233662c186ab0775331606780d1054e00c42434cb9898a327e17a80e4983b0ec41ef486780fe020c43388db179f088c15f4b25979e1fe24dcc75b0bfd249e196837e923708842ff490f85d6098a484c02d003608f2481c20304c109461ad825091f312143f348f78d560e0a45cc04b2565201619383b688770f9c21d4013900a05e2003c013000d09460fe826904a122de26288ab83d6170244ec0550279148626585210a963492427c40b198d14862a584cb0a41212608f840b18ed20de4248d151f4d20862c9850c902b1af435c8bf48ffb0eec161878a8af7102c20489b8822f045c2bd47ed80ce03d43f647a181ea249a3c7c20504751e0626d85828ea3079463c47498bea00ca38bc3bb07ad1c1e30e8d988dcb082c372470386da2aea375c89d04de22e2371c1d510421bb2339c0ef00e519c625e857d0b8113b62fb847b0c8d10ce21984ed1212088448744ed8436087448d443391ee240c11188f88863165c36c43f98ce2038c339424b853a0b2a0f8c69b0d261a84353881905d6097a065c0530165005e3088da68023032c00b83f90165002e03481f10022002c3a484571f21002e008800b00d23da2005c06900ce004417e81f1001613b401c845508661b8c37586d9086601a403382fd0b1e37242cc848f00d601a42188f791cee3d8c24d87a100fe026c0808f8f04963dca375c6eb0ea210c2375c455086601a403382fd0db11b8e22a843300d2019c17e8025002e10c475784248a3316740e444ed80ce00440348de6886701a48328c9e886301a43a484551f110fae2cc8510849b1a54347854280bb133427940118f1e002c59281f1049a0044219805c84971c0c1f58cf682471b6c478405d81fe01ac033805d004a005c28c807f007e393470f8dff095e0fac0e781b101d610c4247842509da158409187810e2e47e4371824b028110c601f807f01fe073c07584310135146628c906500ce37143a886d88867005c0088025086603743c784250a06317c3fe44338022009406e8c5f20ca126c36c44318e0e490c90c84330286031421886ea8ffb004483286d88f9715f40d0471d8a86158a373c1cf01e6095a32fc2370c19146606d80d912e20022008c1f1049a20dc03380111c6e0b5c592851901e6073c00580ff00ba391c1f380450e3a197c21981ef04021b9c0d481b11c5a07f46e288b71c1d1c760338083010238b46fa839d15760f7a219c71d08664b023c0c0ff04ae0d6428a87170f01197e39d873724320d64219c43302850046126800b00ce14640e780110f9636cc15782c91b8a00fc0d8824581d62052008c067049a391c0f88067049a002c33e8e55096e20dc308867b0a32418c07f83e718461b6432f80110a3a148c89c843e802309343c780671ca6) (ReplayFast.packedGroup 6 0x6a40d9916f213235323fccaad03661b7454f90e908ba35342458a89097e2bb4509865f1326025c551821d0ff134960bd831d077534562038b4699c70a0456d4cd98816358a662c22112fd26e62f08223137129b618f86bf0de50a5635b8a6c83670a540d9858f0bae3a2a643c31f067d0a560d9858f052a283e3578d728fe7138469e43a18afe1ab214ac1b30b1e0a548c185d705c706dc4b742958366163c14a8bf90dba175c5f04295852a06cc171858f07422fbc3f98a610446047c2f08a0f15e51fce08f845d14c2088c6b98c9b079a1a3c14086e515b6249c3f983892071319e2a28d6716d50e862c786dd0742321c6338223198926e631d89b90fe533162f0811f10763cdc1a383911349321e2f086dd18ce088c4dc845d0fe62b6c63dc2811935319e2c785d714a50e862eb8bda85c7163c55686dd0bae2a7a0d9c1b307420b8c4a582e317560b8c63386af234e3a2a639c0510175319e171845d052a2a4c5b98a3f1746025c1118b47080e37946634c538bc2088c18f8c2f871a2302171c1b307420b8c4b581b307420b8c617896f0d5e1b746b9858b12bd30be14a81b307420b8c48f8913128e11744b082230816351c4274c0f916a213a5fec31f071a0cfa1d0c59119c50b8e1d082e317f21abc36e91a717c10b8e14a81b307422aa422e82e2964b132c27a47f787f6361a171c11f17062fac64d82e2874306a40d982950742047c3fb86af0cbe121c06880b90c56065c64d8d73121e162c2bc83b907b22c945c38a6116d62bcc5038be70aa6101410d838b19a92c9636e8ae513ee294c5bc8bdf071a092404b8eb6941f0c7c41d834490cf102459c47f790ce117414a81b307421fdc5c38097100e2fba505c22112f1219e14a81b3074211743fb829514c11fde08f86dd0e6a1b8404b880717b6162c3fb480784461fe62058f4e8fef047c64d8ae719b23cdc0bd8bfd0ee11b865be8c9b0bc2088c41d86e08e6b047c52b8a33193617842058a191cc63cda1d0c3a1155a1abc36e91a7153d197e018801f0cbd17f604b8496885b1b7454f43a1852a117455185e114262a2404b840b092e1edc3ad85fc836706cc1d0919f12950e860d982951a2a46fc2168bab050211741d0442d83662a4a1d0cb73147e2c945d141b3852a34548df828108ba06cc8cf896b233e258456d87f30eb6251c219884e836f1b744af41b3852a34548df8d25198a1b9414091a108ba06a409e83a1085a047c0d987350af206dc1e38b8305c7102c52e82e3012e314c3b747359ae6296c4038b8085c729741718aee8e631d141a241b3823e0a0433d845d036615e41e381b715b61fcc3fb876d0e7a1b8420584928dc328cc56382e384460c7c1a241b788ba2df46078a57012e39bc2e68731036d06ce1408d7310ce1a5463d8c67190e30bc56d858300ca12d403f87f902f60ec439a81b318e6173407581d305c61b82433cd7314aa2dec403c097185d10b6554845d08590e8666286e50502468422e8a0b023e0e8436e8a5d1706283c5f043c7865a0f341db43a1823e0a0436e8c0f15b61fcc3fc876d0eb61cd43a18f3710ce0e842c58a5316f2088c42743a1874235cc34a8c7b18ce321c617858300ca12d40bd83b1036631cc0e980eb078e0b8c4034c0f94ae2f6c5be8a0f8b16025c6178d7294172aa4216ca0b15122a8c04b840b085a2b6a505ca0f181e282a592c223012e2c9456d4d15805a00bc68a51bf9a4a46fc018865f87fa0fbc32f51bf890e44cc1098205235f1094306515780a202d214ad157233e0a548d751b786c61e5c41551b5905a0d128d6c7e90fd61d143a091ad068946be18a819705960b342438051006202d40678aed0cf218ac11e51ad8d1613da7a7c84f1bcb350c24b4295a2ae0a5418a8197090e0fec745858b1bc93a2e5cf88498dba2eba14ac295062a065c7454295a2ae467c14a8315032e121c017801f07de04f45fc86dd17c22fac5548b8312d621248d34295852a162c8d386951bcb160c1d88bb6852b455c8cf8315032e121c017801f07de04f414a8aad1bca047c4b74de5890e0fbc140845d17ce2fbc5c38adb08161fcc7a787c10b9213e214ac299052a0a0422e86dd153e2de44af8bdb0816047c56d8c770fe635cc3b685791e6e379457251aba2f63cda8d3c58b1ae5468e205914c981f102c60751a187ea12ec243519f8b22460e0cc8f5ea2df00848b791578042163c6b986af22ad45be3698315059a065c24f86d913fe1a5c01791658776458e1da81e30341455e2c784750da6023436c8315195a1a5434b82cb059a160c1da80af03360f3c07280230479446e1df8bb695674a5c1a0831f1565435e36186289837023487e850b0a1a0fbc094803293430e341c889a08273166420e813885271fcc3ad8d628043008460d8292a12b46140e24c1ba236357c5f242939836455460d82930502117478090950db62cb45ec90d712dd42564b68bd721ae2caa3c4c7890755306e149909515d90a4e60d829322ab2eb436d8baea28f2eb436f8b9e98371b4c1408293228611745f29107220a3c04474868f0d5e16548a386db17b225bc5f784cd023e2b6c3f987c1183613d28a3c96d17f62f5c5f6811f099a2b6c3f987c109ea15142a58539178d2f968a38be50db62f9a8a3c6df0dba2fea8a0c01f047944fe0169184a26b046c1a040dd804a)))) (q (q (ReplayFast.packedGroup 6 0x338e232840b00ba3e9c3e1817b0e5a338c1dd526f8f9a1f82936c40b00ba49a685b86048f7b1ef4933c3271919499629e853f09821702930c40521b1239e18f84cd11cd36763ec8d9d07da18328ffc03123fd497606885c28ee71dcc87c4c8d873e323292cc4bd1a99495e27186aca4ab117420084a2a4a71f342b64c67863e086c6334d2188ca34823dec7bd249716445075249897a121a920c405229d47ee10292008f7b1fe48f092410f7a1b745ec9249099a1b749588b6b0aa610148fd923d09e5492636e8b868f7b49048f0923b17ce2f2c26692b115ca2d6c9158be5063e1aec2ab805d0f7a1bcc2f292458c562f7a920d1fd1d1548fe26684650aa610142798493247b1ca43e1523b873a48da91ccad3170e11945fc5237879a0f7291ac01d00621092917c4651cc548b6140808f057d48ae5bc840516b548a620b860c95971aec35b8acaa44f450c29c4ee38b3a02b47715225973e15645a351e5959e0e2c4f0499787220e344cb4363863e1aec1b14e2d9c5a2a0454e8553152138b68f28e2d0ab229f28f2ca7f0aae2a3274bc0d323c92d6625e85c295d72d6474b8b3b15d547fe01684eb23fd488e90683b4a443008c10a829f01c92d66910921f16b148865c48b9d0aa22cf290fc54b0aae2d225dcc0890052306a5accb590a922ee2575cb8f0a9a2d12426c6bb0d6e2baa06cc0d90b82213290dc3b70772022c90652178112022c1dc521581ee342a909c19518354846524929f148548361998335006548260448087038d480e07180d10635480617482a695ab1ae435d8ad4a3ff1abc36983330bde1ab28fec59b141d47ee5c391f788ca124a486c061121944d6264868b226a14428fac3cd073a249a8f8c21b067d47a61c4833ea3cf130c22451e581be07ac8b051e18d5e26e28efd131046d47760bd8570a3b712d44aa51d987de122a3b9c7730fa1475e0bd83c6a3071aec57750db854e326a45ac6851169037602780b28043008460080dc9d63436c87284551ca5037606e92b09417088c50540dd804230043fc918323ae353425f8aed2306475c24583ef07f600848df918323ae122c00f865f006208fc6a680d1016e03745f78b8705c6298404b82231d61475e8e08020a3a31b142fa86aca39f013c07b80b281bb03740108c010ff1471e37283b4a3771a9c34e91ba985f1664056841d0955306e1dd83b705e60a9a06ed183004230048e0848b0062353407184bf15da0a9c64d801f1f3e0374617859b1836151436e8d6714a62b94111831f071a1aec8e2cd79067d30be8e08f9f1a9a12fc576848b0062038c153802f01c206841e383bb063a1b746b38a5315ca17841118c2e933f0e341c8899ea3831ac42cc8d72a37f166c0988510a377096c31451a781c20682600c5931801467e35483b4a3070084358858d1ae5159e3b6875b068a159c301516f880e2d6a895c057084d4266529821b13ed40e636186ac8acf100408d8510836720ec1a34021836600845d541b3804206cc2b386af1ae63e7c2ca8e8a9b0f361c1534f9f9a9a122c25f8aed0cbd159e010856721d23a2a7a7c2a71e6f0f441da4567804206cc6a6848b01c612fc018802f003e2bb41538baf097e326c54980d115da02dc11f80e11d162e545d18b73147e2b446af85e104460c7c1c686bb0342252c19f80970ed239e475a85670de5276610d89d890d321a46b14e6f899635962048d6510d321a43f44e678b2e06841dd4e63880a3e9a72ec40b209d379612e86289acf2fbc127c6dd17b5008612780211ace357c4b54d878bde3e7a6b3c021256134962ca8d7298cf0e2c19f4c498aa6102427949b98da64432010c24f036626e435780210cbe122c6b990e90b3a0b8a4dcc24f036600844dc90e9137202346a6848b01c603840cb8031005e007c1f7823f189234943698b8717de2984633896e9a4b357c0d08433128e2584483916108160e441ec903c98cf165c205822319fe1b62624cd5f123d26e61718c490b3a1b4c36c87f908ba26e4327867f0472319c5308bef04463422633c3110da61b64046845d0dba2f6c5e589f714a6088c1c88cf119f21f841ec87cd225645824dccc6714c226e45f74c678dba2f6c4dc8a5298931fe46a6848b01c600c400f83ef047e0a9c64d8c4914c22e1c5f7840b0446413a624c6dd17b62f2c4fb8ae514a62de42f0840b099a21ac18f86bb23751fe62168aac80430c540d981970042353239ac05908511b862058c48804345bc0108c5a849f06cc1278d670dc2197c24590e925611b8612781b31ace2aa408f81a917d629745fc86dd17c243a46a6848b17060344017801f07de102c04b80b9027a399a127c1b308ba1fe408f824f1ace1b8487487350cbe27fc0cb82ff14c22f645f38a0716d6133410d855309ea1f0c3de87c703ae1f343a282bb15a60d141408d24900f10245ac473583661b846b390e9049e1fe408f845d17b229845f78be7044617842ff84cd0fc21fa43e687410ad6172427a46e19ace093c3fc81a90366353424580e301c200c4017865f054e068464d83bb0d2e35cc2cf85d9023e2bcc5038bef14c20e2c10d8c66849f1fe408f81b30dba359c37090e914a62f2c26689f716b6086c1c88557049d1b8608f81a908ba353424580e301a200c4017801f0cbe02e411f82a7027a1cd43708097100e397410d89fa9acf) (q (ReplayFast.packedGroup 6 0x168c5224e199c3238ca949c33100654a4617c825e8007018c00146838d0613ca699cd3306a20ca4019526f97c2492e5bc84651795386613a82671c3148e636384e506621ab2912c59b21fa00cc094850ca307460c910d069244941368268b1c9ee73dcc5f3521396d610145d751818d8e4602425c0b1109548460a9837ca38f04bc1a951c58d560dfa61fcc3f0ac5460e5b58baf0aa62f9a834c5570aaa2d6a57cc55715f138ce8348e251c65456e36486aca1ff055c61d410b8216043435650f98d9e1b6286dc59b0391417e2ce84a8a0af16442c0504d95fa2c148268b0c97bb27d41248bdc97831adc5e0504d880a154c86c502fa49640bc14e80b10b3a0b3c30584aaa05f0a742f5864d0c9212fc04686af090a009414e8b8d103a0ee40c880e50d9e0c341668e97837a1b6240ec3cf103939763678430971b029418982cc946b449c2388473225928a651a85570a9628a251aca350aa2289a5a0cb410aae152c5a64b41968215445c64de58a8a176a6bdd0ff067d33de36d8af099c71ae45e34cc78d762bc2629c1990b0d303e2cb85d295df40cc82b863920bd2b5681790490c724102524c3ed089921a62f0863a8fa711945ba40ad815a159c2cb85db0ac2159a056d23b24ce1f4c0569183155229745778223063e0e348e247d38ace165c3698c0f015a48ec6468a4918a621a450c8adf14e6088c3e98409158521a656a84cd198e21a42048a8295ab292c54d8223071a0c7c56a840916a9314e5498ad118a628fa66bc8110d99307691d8af0949306645248c1c998f178491c40ad8ace165c36980ad181f1a5c36c4b1384462982427c40b109d02b658980ac97270a041494b138ace165c67747d3962601723d5c5970bb502b605687ab0fa62fe45ec8ce3170d2b6e59185da8fa7159c05685970332303a3d5c0ad171e2ea45b885e1183a05ec0cc8b930f56119488087d10fa61cb456d828119362b3c9488c8d152130762b38597181f306c1dd81c3038a007466b8c09a4160f8a056c5670b2e29242eb8c090b8a038c25e84c50982128c25389b90d1e456405684290c5e00c486d8de49813064474b4bb987120d325acc0d10b8929260cc83b7079e0f44011cbb90ace066460d915b0046039423a85af19ed213e2048b368f7b101c43547ab899a134c5c745678ace1ef45ed868d8dba159c3de8bee8acf4ac4524884f0ace1a34196831d0f56294c57291c104460e345bc916f15ab331c19f4a498ace2f9a427c7ab109e159c346832d0d2e0c747458a5315ca26e4111838d181e2de23d5c68d064e1fe22b3c56725611de68af83e28acf1b742b346cb8c7635ec2b74567909e45c4427859b0bc21a34196831d0d562d642b38a171486292436084d30ef21f4436592108acf1a3418e8327065a178442786ab16b21eac2cd82230ace1f445ec8bc921f2470445ac465170d1eae2cd8a71152a1b0454c84d30ef21f4494f86cb82f645ca346d2b10d9645c42f0868d0d96413445a87ab14a522d664d83c7050205ec5dd8bcb2382134c5bc8465183a44023d5d1c7044622d42f0868d0d96413456a8bbb17962b9426987aa916b1a345f3475b916a17fa3a4c6c30d5a17ce2f987488d974ac442791c70d1a178472e8c091d162f2c3658a532426133411187ab0eb62b92604ce5d109e1a3460492129cbb178442791c70d1a48847458bcb252626e42668e5d15ca48e635d92aca443178442791c70d1a066460483c716b22b5426492ad15c9484e90f8b9ea09b302482651c78d1a323454f4f75882a1442644c03104751a3636e868c8eb70f3436391c68d1b213c8b892210d1a326c1e386e502f647d43628bc914c22fd494f87d10eb63464503468da4423224909868d155a05ec5e4929f0fa22fe426985e125222bca346c5650f160edc1dd85bb17922ab45fc8a6115e60f4437285a309a61784111831f0d820564814868d1eea1d141ad833ea44348845ec8c09977206643c58c1b07761b946045221909e2f64826c4db16b13226826813b1911413636e884f8f7a213c5f74e5d879a4ad2427c84f14c130260cc83bb042600c41db83d10b22302427085b70b0e48848ad8486909f3a2c9338e5d063a1a5c19687f92562088c57989b9170e213c3f58745067e0e2c5034e5d9d16499c3fc92b1044639745ec904d15e60f1c0bd92b7170e49bc91c52b7879a26e495ac68f238d413672e8bd924ce1fe474587bd063e41340bd8239140e0e2c19f8769256a1f3491c504d9cba2f649588e8b0f7a1e2c60d801d00624ad45c3848b0856413295acd091371397674587bd03321e2c60d801d00624ad45c3842b1cb94ad60cc83bb1836084c37283b707a21e2c5dc915b1372488434a8d8316b14ace17f82baa4df49bc42752af89c632d2149c29318254ab618f838d0de6203c36647ab863e0e343d552a58c9e18f28e3c39d238d4a6644184f6a4a7494c3b45293a5262f82662c2231989331e4168cc6962742dc66348d791ae0cfa249cb130925413620584652099471e19691c7124d4a4e5e58b7919c62e7a909c02d242514660568518a5230c7c3608778a51b05ec0e14cc5998a284a609c5e10c792d662c881991826161c74b8b58a517088c46446138492184a941c15d03854a0625e85bc8fef12fc3fb89fea4ff35ec31d527789ee42dc6b152718446321a53dc40914f5) (ReplayFast.packedGroup 6 0x44357859b02761b6435186a50a22182c1a8401181b601f4008817c837b065c4ff40118462014435780110db206e63528c8c8023021c2ce8011016e033c06680d101ee1de41ef839907ad05f606d807d02fa1abc36c81f50d4a2ee20bec1bf1885036e933807c81b3484c5c3407d8d5e01f44dc80d91d020f8c90a8e9681b3036c315807d0d5e35cc0de83c7137205f41e782630b361644369843101b217ac817860d00a63184212864d07e20eb4356918307121ad41468a61140e2ab45fa8af304360924812418b8962214206cc07d0d5e35cc0de89b901b605f41ec83890b36164436984310ace02ac16583ad01b210943cc91830d6a0a3408ccbaf17ce2fe45b58b87247e2f6206cc07d0d5e26e46b981bd01b605f41ec86d30862159c16583ad053202ac31581bf0b3616440c180870c1a1a9c2f6818b0ac6059408c80d883170f1c1c4817100d200cc0a6844d15d60e8c7b9417d876e0f7c354831501ee342c30640db80fa1abc6b981bd078e06fc2cd85910da610c44dc8183010e0144962914907760ee411b86ab0d520f3c1e880a5205e3e7c315860b02fa05c42b180db004a0ffc220881c81b7036c576417d866a1aa4355806910460564906844107fd01f6357807d0b361b6436886cf0d4206e46148f9f0d5e166c36c86a10c1a014c614828f0d5e166c36c818308be021400486a10c1a10641b0862b0d9e19ec1ec83c9240e0b4c15782cb0e720fa468992fb24f20f040be924703161e4416b8ce1188906e6357807d0b361b648b986a30b3606e4305851082fb166c591407d830601f41c4817d15de165c2ce81bf037a3a041ee83e301ee0c4468580b70c1a007435485eb03e20aac39f92d695df1abc36c8755830601ba0bec07d071201440be859d051d05f6028807d0712060c35786d90d9e1b440be8e8107c608dc01882031abe44b4816417d80a201f41c4817d051f0a3c74080b682fb1abc36c805100fa0e240c180b1046e00c410192fb02fa118457583dd0d4a46040bb81e7239505f635286cf0ac646041ee83e3239640b407081eb19d101f604381a90d5e05f431581f50daa16442cb859d037e06f403e840100a63184212914b006200942f683ed07e22bbc052831505961ce41ef828105e6305c1df8665116e330441183d525d20cdc35686b522d21e0c3df87550fca4072577ce191a1619343cdc0f7256901f631581830c1a1aa42f685ef0bd61ce4155807d07ba0f8c18881f102f21cfe2b1918102de054438b4739862a0b2c1ef82f3055901f62458183055601f41ec82ab0d5219fc97682fb01c20e7438b407d8bba0f7c33e81f1073a01f40b8854508df0e8c68d8a6087472134146c6cd10221efc36e92e084034b9c4268cd680fb0e740b2807d23060a341d18fc51c8a41f480182011e950e8e964904d109a1b341d188110e361b7474584cd17950a367dd8e2f20ce3fbc79e820184d61e6a03ed1832066409c5778f331f5e01f482541f58c56060c043867b03521abc36c86a10e3e103c1b0860d18c200241ec83c906ba481c10081c3051605740e682fd02060a342e381f50e721cfc8f58767031216fc16982af014a0b2c184880d1a2630ca169c6cf236611ba146c6990d4605ac2308aeb231a14fa100cc6100121b3c8e192fb229602c4155846e82fb060c357817d0b2e10c4305840f24160802141c639051905f630592c503061abc31582d3037e06e436c840f078a1b4434c86a3051606a41ce816b2506240c23082fd07822bac0be92650a7a07ac14142d38c564b1410b8183233a08042c8859d05a60c541ef83e9077e3a041ce83d701c207ac0f3817115da15142b186790fce31ac2a186b525ce45a63bb88110d9a2cb45568a0717ea2bcc1909168a5cf45ec3df8755251e40745498a83080a2a223aacb0d16322bf43aa8b0487d30bec57642d380a208dc2f792e684034b14028867b0d5e1b6436786d10822103c1e282d3008a4bf411b82af01620c547cf83c90012117c16a8a4707d20f040e1920723860c2407e82010ec14bf60e192fb806200b436891852386038497ccc5f0011467631586af0d461a9c88786d90b2206f49738e81258a060c8ce52f787f61212973d2c500a208dc05b803101ee19fc973864d1b2946763558051010e0e7497b80b7062a08b41ef92f902e2158c27184e5233a00ca97cc06903ce044c8978158a5ef033c06680f725eb1c5c1ef4e6396d62ebc5c38e6317b13a5e36986af0862159c2f5860d00a208dc74b9148a5e707a40b84b59819a2d621bfc37f02ca0e1a978c153230230dc977c2f704bd4bb617d8678a5d7130422552c9a5922982974c5450a822baa973c0b701a21212972c5eb182e193410292c0820338dc8558455215901f6080807ca5c32f2c5cf922b00b9036689980d900654b7e92485868327064c2c152dd8c2225527b9c5bb1ee54b6e0cb8d4c81b70cd406d920ca5af06fc0bc52d5938a27842a989f49a372bcc5968bf9170e346c5ec52d38d8a4a4c35640dba266036c33c52d187da4ada80eca9300ba2a6a712c21b1f65386615592c1182d381e70c8e071c4a4072965c21b251d2a9e53b8285154d4b265fc828516593f6e3638fdaa583193433382a4944f28ac2aa8a26a57f15842ed52b786520cac0195293865e4a4a95acd950cfd4ab65178a510aa628f2719ca531496))) (q (ReplayFast.packedGroup 6 0x15c28551f389a634a27cec15302e90e8636983a107753c4e26286749a7b17c469e4e7f9e2639fc0d78f9c81db0adc07691f2a65f166c28851c58cc6266a792c6d703853c4e0d88e7e9cf706c40d58e7a9e1f1a748e24f0584060de474cc2f704b9001e25b8006995f0bd41564c398b32144a61acc39195e06c461a4c39835e06ac61c4e839d0606bc0d58e989d073a0c0d88fa09cd33c3c7344e5f9e0a397a736ce6d1e2606b47924f179e1a06b478f4f0f9e4206b47874f059e0a06b478b4e7f9d2a06ac73f532d93f22644111897ca3bf086c10e8aa09003012c8ef409b81d606c404d880103f10d2e1a583e2a63b00ec98e467585f619d2995c70b0ec94ca60158426a64f1b6c4b653259a0a0a928bec5510d720e44366917d23e14c8e25e8d90a64315940d043f387e6109a98fcd050cc14c7613a8072a6371f141455319806e01d2089c75d0b2615840bc85d502e214341ce81e902260562471c01b11c54c5e19183a8a62b07940cf437186f20dc41f053138106020473e48e3805e109a42fc1cf11c6217a4adc593257d240649189010492256a178c20b05e20972988c239013e4c3e192839900aa0d3a986c1f11a221832985c47d15694c2617c8262a60f047c415530582a605da3adc6810eb54b5e95b8033024a0d3a79ec39b064a3cf496b413b827645da981c4bd09093cce3598f32a603065c3328646a5ff199432452fd87aa0f8297dc4e50a7d4ba61ce83e0a5cf0e6441252058bc21c8c39692050bfd39c63688e70a44f44b491352e180b21e4296bc39b25e143be034921b021e00ca258c4b1097243ba3d6c6250f59084e15482a50426191a94fc5eb0c911e062c687808f531efc3d45283a52e323e4418c8ea4f317c45d8526f873a0e0a005c00b11411e8e3d191370285495e2c8819916452ffe2cd8bfea48f01ac0348ecaa47f060494f522b8e3e1b62478c8f10dba233a90ac6a90d360e0a909c3210de54816609821705020b2a8f5cbb1053a467a8cec627252146566ae823ca31b0e6c1a7418b8b42062a82fc0b120bd314e2c88c528fdb07ac3f64ec98b163b22637c58d18dd462636992fa800b01cc002825299e70204679517f9cc6159a8b9c313061a03928b4c7e30c0944fe08f9296a133015c212472fa2fe1cbc94b48218ac2208284bc2d1059e0c341564fe1814a3f8232bc6490cae18a2847c087011a12a283ec089011a161a833c53f25d614f282bc15507053f6e9498fdaa09b0dbc356504b82960e0a07ac0f5016d40762c8901ca08300fc0e88244a067133427b501da0ae161c48b81e501c9400e26d84df23093fbe331866b05593f163be86ab25e13eee0708d4d00113ebe2f7828e9f4f00cc0ca921a9ee7138c1ff4bc18d8e495a40ac81517813d2e11b8f3d84064602799c325196918de33386370cfd3b3e14282ba9d9316b463e4e9780aa08da100c3c904020a42731c6d30861391621a8bc89b3b106c255421f843e4a3a6b7c41909ba144269ec6630c9106fe10281be9a37022404583ba99d344fc1524791811a1e42670c5c10ce233460f583b698671b4461942b38566423c76782b520750ace15982b1056e3b22159ceb3056640ca619d29317310b4e1e4800905a60d825dcc2e905512e662708d6e95df1b6490281c48efb30fc69e463785d20bbc32443a785d20a920bec285074d036602c91890849004600886af01b2165c21881c5039205f44bb8bb681b3004435780d90b361b643be859b02f908068dc863705660f120bec6af0db21a846b988510402183206cc0110d5e05f406c8d730db208043bec31523c60f7a1d1c205055508060e281c925f625dc3be83dc81b70c9c1a740d982fa00441d180db062a0b341ef8e81071208c42ce8591042e0e7455d81c102d618ac305918321b2080406c40dba3060e8c2c8801101b63234097839f065607041ee846f83c6461206dc3a30b3a16440be846f025a08dc961803101b6122c21281190dba2c745cf8a5324de2f849158285212d11be2c8859d074605f400881c1156e46140f183df199a036c7cf83dd071207841ce91950c5611ba55bc02d156d0e8e57783151d020f7c1c49183079a40bc2ce8591023216742c8862b07451f4e5d987d317852bbe8c192670ace17ac2ce859102fa004406d92c3040a015431581c102f60ec41ee83df07120e7433e8cd108ba0e8c731417d80221abc0be8d730db21a8430688518e3e07140e4808925f604244bb805700121e461f780328e7f0fbc0cb848482fb05f41cf91c6851b122c2f683ef0c1905f62ce8591002201f40be83dd07c61e44146873f02321b7454f89f7213249bc1c890408e7f1cfc60b47918b3a16442b385eb01b6183415183b10cfa33440e0865f00ae46ba0bed183002201f42c8859d02fa0a341c4862b10a21cfc3c8485180fa16442ce828d071218ac60b879182320e741d1473f8bd64b04147c01d006246ba146cf9f0cbe17ac06d91af090a00740dfc0e3054905f6315801100fa16442ce85670bd618342008389073a05f41ef867d182e117432f842500ae07040bd9183037d07d64eb8249173106fe1d18baf1f4e2f620bec5670b22167406d82a30bd618348a586d50c56004435783b1075a070402b815d02d646bc6ce865f0f32305c36488b70a81036e2f586490c9a199432f848480fb0c54168401180fa) (q (ReplayFast.packedGroup 6 0x39f60f381589cdb187c9484e6985f61c1c261802b01c93946312800f089538b603380f901c9388e0e882d906b132de3cc8cb6984b309494a440d8c36103270ad0d908aa39426d6ce8b1b371fe408f82e2908f39fc4234d899e5e3cec1588f408a4b14b429286ac9b0b298461bc6dd14a52ece9498c3688571b1c29e41938b22064a147c4d31765083e018820f051e10aa0a2c4c30289189e35786b3040608f20a2d19d0c4e00c40a24d7f839e146c0a34d4f803e112a6a2c0ff0de1350e02c842a9a73013c09e482980a61abc35888289a3f015c09e482987de4d6a0c4c08718320b3a0a1c1d5226e483c38581431052062267fc4551b1d33be0f28575239930162668c050ad533ae08a819e8a3f134c28f47d583021f5224dc49b0ae64c8a66ec4d9207132ee265854b09e9223e142808d010e022c04480971d8a39f42328181111d20de41b8e6c989b166420d908e986b021c04582ce98330064014823c9767119493f856a8933025c24c43c387863c0a5cece8f1f2e06bc78a4b97a5962e3e12a8ece971306bc7484a919d0a39a2546ccbb1bc12a2e046808b0c9929be70a86391c4529a6283842894cb022c0448c4c949b13842c44a0b806200bc19b48998b32106c44c8c2893e300cc0ce921a932f45cc23a9126931f17ac017829d066a2ec43f383bb097e06742424985811602343f3486d88423c623e0c29d04961dfe167877781ee02d2381c5ef045a30a2278cd1303e2192219ec703067a1ddc545838909e11dde381833d0eee0e341c8870f023e27a41c4811b0dae26143bf88fa8eef0e241f18703067a0e243588777171e13c64c284f08eef1c0c08f833d02361b5c3bb87c107161dfc49447c18dae24143bfc1c90efe34223bbc86d0e060cf41c4800702361b5c35786b3130a4d5445e81c91e4a0f741e683d501ee05ec1df82ed1622039494a87850f821ddc68686af177a1b5c3588b4f0ac610242eb85af00ba2eca4c2c11b02a605bc9b28d088eff1abc35987768e071acc3818a950efe24ee36b8cee8e071c0c387c38907c51c0e38186d70bae1dfa381c389000e046c381870f02f214ac0b7470f87120f740f582ed01f2019c34986b31276054c0b1909b1046203425e8dad0c8e366c3878abb1a8a18e4537838f131d24ee1c4811b02e6157c3bfc6b30ff11c3e176811b0dae1a5c35981c30e2e1c3c61a891e8e1f0b1493a47038d662a5a37ed2ab0efd1b2e23b86468d1b1abc319462d8dba29a2278c6b10d6613c48f28a9089e31ac44cb86b10d6629941c7898484cb03c46ab418781e209bc0c382d70df907d64b08221120d04865508991043a2842003c5450dae176c35980070d6238b2003c1f509e2151408d8e9d02e21b5c35786b1023e0484546909b127607247928cab0d9618b43468c99014a02ac003853304ca0fb421542658d5e1acc67f8d8519ba3064164823d03a6353c101826504de347a003c0690a8a1abc34786b30d2a14e43818cff19ba30646bf92c5059208f40778d3907be353c101845705aa203468f80071b111c0e35786b108451a3635786b304723422316c54502e23c9465581e1021e1b5c0e4909b02f201a435786930d1e1a5438183df149a27c450585390d1a457c3878ceb05de435c316468d8d2616dc25e84c5230a191c3464a0b8a66282a526c6d70d1e1a5c34a9173058a0ed48c285b70b0212ec29c4703842e0f643818a0b15760b2a505c6af26ba27c65058a4d043627c2381c3d9042e078434987030ce20b2c326856707ae2b2617d867f17c924ee0fa85450d9624ea546c11b0a8a3a741ce8178915b12646a186048eef0b2411c43658d120cfa003c26f000d07d62a2811b1d3a05c40bc93610eee07d4358884883eb01a409f83890d261a3c35886b30d2a22b45ce8b89151a2e5c0a881530a722b2418f86bb0ed60d9c1b2824303ea0efc86b83df098a457c8a34777a6c21ac4904935d173d1dae3b58776a4134d842a2811b1d3a05c43588533171e1b745c44e9d8a8a3a74365920895171ac435989d3171e0e445454e9d8a8a046c36b81830392176c49dc6b10d6638b408f8e9d12ba155c49d53658d661abc025823d040a08e49b1c183031a0b329b0c5450d952e5e35786b10d662e5c4eb822115192cf622c8d8084a70b5c129493b967a047c49d535f81520b429aecce50b9636929adc49d08554d662ef8a6ca6ab1acc9aa53578dae07ac2ea5355952a1ac45c7811f12a148263588e8a9163257408f8b9c90db046c36b86b10d66482443688b0a1371a5c84d53538d1e1a54034806d0a7d426e68d83a48e1f1b5c38746cb8dae176a1c3c6c5070d18fe36584650c7e1a1c84d46cb88ca1b2a1d5c321050a0eaa9a8c5f10c91184e35f8612a54b029416845dd8bba4a92422c6b110894d3e110838b063e23226c5c6291b160dcc356420d85ee465c12e820d0699362e17b8d8aa69b042c01947db803a1f6a9a5c04f01754d262cc841b0a153f6e7ed8032a68f131425e899a99a30794668534589c24bda7b5c1d5039a07647b5533f80be4cfa9a0c0f126814d0e16582d2a68303cc6ff533f80c201946f1533d83aa07346ee4ff581de3fd221cc20308714cee26c93398d8e054c29f53378d621b442c686d881eb162c2cb81a0808f011c07a5335a5f20fbc004533382ba30aa606c4d918194cc63ae85930ab6) (ReplayFast.packedGroup 6 0x78c61050a1a52600cc2fc8d70a0ef00649945045a08a428413390768c271794309539f897e12129cec94b0aae24fa9cdc02f003e04f29ccd393068d4e5e9758faaa72b0fb4940525383021334929929685ef49fc17b869ca72729e49c8c935023e2c329c7d14b1a3d1f7607487dca71b136463f535d8d52206253ac32126b924ce5848933023e29d2441c4f91106482a9c5c88306894e262d685d698fb14ac47f8c7c9e2b1a7c34b86a50d563c52088c1111cf927064e08586822b04540d24ad98d762b62360c6c115e54d0e09381350065458690b91608573166c15c4e85896a3a1266ec6b119b94cee369934290a31b4c42840ad8bf602b2998c69327113dd62cc8f748403478c1004ff581e23fd298cc0e926314c4e18a82caa503157499d51d1873a4bf28d8c07f262545d626c933083c307848d84ce1897a338286dc13121b5331619c8cc49ccf162c73342d38da60b4a5ccc6d117310d8e1c68362a25b0cbc8e84c9f8c8e19342618c9ea1b315f494050d580aa45d22bac2c921b106ee0f28109037615d247bc57d22591a7634e88f69c2b435470a845708a6391a86ad0e321aa116472453898d361aa4350881284c70bdc1315387a16e45329c2c13718554e0e18a880b00f94e060eb82c0a6ff029407d421584b608525ffc56117fd15b6266916b0ada4a3608d928ca6fb17a4614537b8d62320a9bcc5950bb54dde08f84f8a6d7108c2148053224d17fe2ff882d241519465fa8bfb0ca22fe2784c07f00be03a478440ed84ce03b29adc6c30a7d4d4e1cd92d7026645da80ed01d090203940c9c5b9032519de326864705ea19da968c5990a1529a602b8a68a4ef156c937c5ad0bb148ae55b889ca07317a481c4a0b94160fda905c321068920661c0838305ee20628bcc04702dd45961e6832d18413d2e0a9918b26d64a4c7a551379e7a4b9a897c22306cb1f8c8bd83650bfd25de89c86a7261524ee8af83de90174b3c11c47d784b21932338c4c503d644dc0e2808903921f5c33887792416131417d913703d607143eb867101121de493d819924e519c64bb87d7225e44dc0e2880b22ca24ec33884a6a2cb2d642be8c26901725dc35786b10fae44bc89b82fb03d60714262842322f224ec338927b101606648b28abaa2f307ac17d84c516b215f40cc880b07ae45961ce83e3199a36ca604c6db140d25de89b81c5039225dc36c47d785f607ac89b81c5098a1f5c93d85c303320f5c915806b0d2e0e748c047d7a26e07248b287d70cfa30228b2c2fb03d644dc0e2806b00d2131430d91790d2e45942e2819924de0f5a8bcd137038a07244bb8430a2cb157c9a951378b22165c45b512f83d6203404481c51112164493d4d7b864235ea6a4c5eb22723e5c6a4820500a20b1c89b500f8c3e4c224e6c4bd26b501b603692d09383067c0d281e50b0115ee2bd89c11399341e1fb844894fb102c53e49c19a0e15ec20289c08af715ec6834cd5823e33527ecc4ab0b1e27fc2524fd1873e0d326aac4b50a3a10fa15acfd91d220ad47f1487d84ea21f26a3c40b24ed3166086912e97b716cc2ec48cf853a263c81791648f6f04240d04773a01e3f440d68eec8927013c05a42b98572124c2ae8bc889270ae42cc8b8705722dac3db82b90b1a164c249877290270fdc22647738a8a2f9c5ec8bf508ca168c269877322f1124e3db82b90b1a164c5f38bd90b46124c5f284070c562fba3dbcbf90573164c958858d0b32164c15c86dd24950ae66a3859305724a8a0d9c22103650ae62cc859305721ece36e8b78857314142a286dd057112561408c9b16390ae62c98be518b22f6c3158bdf05721adc2f28a53012e12543db87b310261c84366864107120a1458e89f701b60e4454f42b98b2631645ed88d3119e0ae454f83150c562f7c35b85e51aaa20443669375872227da6aac7590fe21254320808f05020b3215cc2310571351e2c982e298b3101c2f08d471aa90ae615c8c5906a14dce27484e72221364e32682cf097e364a9b8c5b103254db601882a505560bd42764601844218041a353678bf244e2987c02d003608ea93cc29d059d1ad636e86b50d992f4633192789013199c40448c7a56e0d42462c41d07d5230698792e68d6b1a143408bcb26ce2f3435a8a9b13de08841c888c08c0320b430046b58d6a1ae45da86bb15be1adc5e89367118a231c0a9855f26c2096c973936d26df138c222853ea6db0e6c9b4936b80aa012c0ba5369806604948ca53678d6e2f443158090a6c30c941cd9180a6bb0884464535b87de27fa9aac6e5070d4c7608f8c04a503079494052aba29603d293fc69d0d560e02907c31507b547ce3678f131b51124e232849323e50fce60b83f30c8d4826190822307560a145e781af068934ce26c93489857157461542b9883210842848d3284ab0ae412a833ea3cb152c8d151bb82f62ba28cec29d0c9944e623e864ca26f02cc0679151054d436607b8051016e44341204e7f893a476212ec0cf04b915d62ba81a0860f0b5418342e985d239fa84dcd11253618ac98847138e261c0240cc81904bd0c1e15883069a9f44640078d4e9f2f17ac3064f4187da1c1a38cc0670e313cee19791bb23a13c9608b8d8a85070b841414f198c8a19e278acd0505593c0e078931c887b1c943d3843c9d3b44e40a34e858a3a10f273fc2c30635)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6340c1862700ce1864035809b00ca026403086c50c1e0d54073800d1ed2401c74f901519ce146c1f3845300fe12dc742923319e6404c8008fa51b1622e408b400d819215147d586c50c1e0d5407380d1019a031406085c3222a22e4095851b1afe1c943d38141096e00346514141a1ba114c21d412b8c1e3e5473b8f8900fe114c9e281d1039a3e1c7928f62818315142ec80c10a2e12d45a488bb08a6328c7c440c586aa171c2e585c301833e4c87a8ef50a3612dc03f8ca280c3019c02582030c4e097488c80c900ca151404c8fab01a2033480480610b8e172c2e190e480c3012c88c90e72012019c064820304ba019404c8f8b0c4e15147d5835501ce03440668061097212cc87290df0b8a15f442f81031f990186025911900ca02647c59009039e060c772807f00c201ac07391d4813315140258183040609740c69119019e340436286190136034406680c90c4e019c0ad83770296054c9de80330b8a367c74e4065818a0194025820304ba0d540c18ee521c640240b48f5101820262062c0650096060c101825d031a44640678d010d8a032430c809b00d60d540738627025603140b6839b20223bcc7ab8237055e0262062c04b2232033c68080c9040609743138183031a039c1aa86c50c3201ac04d80650256183c0a080c519ce0b520a0cedf1d3e3bdc73583e7039e12dc07f8141121a1bc442f87251d1202142e387a71dda10fc6aa851521b23bd216ac04b2232033c68080670192080c12e86270306063407383550d8a1864035809b00ca04ac03f80c51e46405407f84b70de20774800901306e64ef47ed8b58818b01fc09f81730406012c12e83552232039c06880cd0192060c03382d5096e030406242d5839e018465183590de2145428e873701fe3d6483585c70ac616f42c693c6825701840b48da321e64044779897b021612dc0e7807f06b2243465187371fa614740f790f103521f2c47e83fe8137189c101860b013e08f48ca84391f1e04aa032c2d91f2a019c0259119019e3404064820304ba01ac16a82db02d2465430582d900ca186436280e701a2060c31384b719523da473b8eff00fe06c46c68f8706e6362c9de8fdb21fa158c2e3912301364bdc41c42db9f220b66025820304ba06341b842d585aa030615780c085ab3e2c0c18f0502b6058c7a98ee721a2402c0d8904080d7012c101825d06aa06340c1806b01820abc16a82db1b563c140b190d105b242ba16dc2e705b63bac875900d013205a47aa42e7a15e3fcc76681691e850b560c6806b05aa012c88c80cf1a02019c101825d0c32030495c86c50306189c2a288b91ffa2abc87382e705b6428a6d5cf8d05b63df2557c2030096097488c80cf1a021b143138f05148e0dcc9e0817291731514064832d277a1ab47ed90fd15d610f65ac85d880d701ac060c04b2232080c12e88b90736463a035c067009644640678d010192080c12e860f06aa060c1578f7f00d60304062d0f3202a3bdc0b480991eb5030606280c106aa146c0a387250f4e36ac21f90dd07ca182c9a9823c80d73dfc0259119019e3404101825d26c64ae406086c50c1e0d540c6862705ce0b6c557851b087a114c85290ab148e182c0354aaf85b63dfc025820304ba0abc1aa818d03062abc859804b223203241018067019e340412e93632572186436286271b1643f41b98fdb277a03440c6818302d24654305856322464bdc1e68ffc955f0b6c1738aaf1fe2429c04c81691e7d3dfe84682db031a3dfc16d82e7031a3c14852508d8096080c12e818d06e23e5274ec5d915d50b5616a90b105c2423216ac2d505b64272742c1dd0a3a3a747425001839e076c8004e8780fe0214743490d810224329e0c08d0d5a0fec4bd4ffd8c8e4f027e1c08922064ef43db42459ffa3b640d68fc28087010c0d682448877439c21d90dc9f571b1c29f8fab0d461aac7ed4ad98d722b62762c08300fe021476253c7a1fa14429e2c3e724653f6e5e08fdaa467019425b9232a7874d0c28753bb811a4eec9a953c19d4a0b32580c6db16014efe36d8b84a77b1b4435684e789d2139c01953bb87f63cca9dcc5f10d593e3e95c82cc907320e47c75397827e073c7b581dd1f513d0e04c8f4293cb152c2aa89e4887b12dc21e8146a67b13142e251d5a3aa41aa8f9c10310bd44a68f980089ec314048944f0b913a347c3064e5189422ac25d8d19d097e2ec26edc435152107566ed81cd03aa3d926edcf0b1ec1353e99e8deb039e376a2fcc5f905361922675ce510c4a00c46a780cf04bd32e60458cb8875f078c1d78ceaa69b168c5a852c7a58e1b323ddc6b10f7544969cb91249457155c2aa8a2a84bb097488c497b80ce01249a6497992f21b7c4bd53b7998a264c9dac21d0442284a9d9c54917914136949904c9b5f079c1ee41c19b5e07029d8c1c1039216442374daf9b5e0782095c32522ee1ab428087fe80d70164101823d00d6022c178832522ee32dc09587fe9d87020c03f8ec29d3703bc0748e9aa75f0a7494f53ad822e1d44677850ca29f079425e9187005e317a065c4a70196128a3d4c67d253d116e2a4914f0f52116a9d5c5610a154ea625f8d90a74f341c3145349a6921a9c61453a589b2157428553a383ca47329d0c4d90aba142c9408c0d07da4baa994c4d918561574940934307da142a610c115239a) (ReplayFast.packedGroup 6 0x37c4f2c0cd0635153e4f2854e8137156404d4f959d9e075c3e145b18b1616c27c9c8a5193e20822d8c5b10bad3e461008008825304a49974f8f8d5e1b3c2f592389f1b03ec4044f879df23f540d690169eff344c94886489efb19946c84d3f84be4a4469f4b9f873a0f540a7837c96772cec5cf4f69a2ae0b320bac04d02e93d8e2ae8d329eb717b48924f598b161b627abc031003e08ea7aac01b016d064e27081928427084c3254f5389b616347a5c9c10212161a7a1c4e10b7243fa79fc96114ae025c5be4f35819a4972795c32d079a0f1c64d906326a912de3c58567096d3c9635886d109b61ab2100d02d0401399635888a51689153e4e9854f13ad2d2e1658e6505992cfe5a5854b167d3c8e8ba855b084e4e3278ac10903493c1619683cd20ca0f1a09dc399027532ae3678caa8fe716b43f94eff8662412a77bc6db17d93bd62d78d5e9ddb3b3c3c387e49dd7052c0194ee78996047c9c584f49d9b1dd41b14cd796d60c8e76683228f0b156c9c64323958639e406a832315fa1e144ad92a28f0b4a8c5a3893f16be335c2a2854b16a24de42118b3908161e141df887f176e2a0c518811f22151e1677393170f0a1db49838a8310fe0e7c5ed877903c63ef266bc93f168e1aec77583bf19ae45ec983887f15053bae5a3893f0d76335c8bd87830f7e4c1c98b8a8303023b9c3598b5516a21b448d1910516713b9e0bd81811d922d52191c3231d9b2b0c1c789c6910f0f8c1ee8c9703d6357a191d2a31b1a2b0c35d8afd16be2d1c19189c7110e3a762a287aa910f221c5418221258d221e2cb888716ce178436686e110222ce438d84cd1ce22d52744c4830c8d3a16058859d038939e66648b6a90df1674437499b8cda19bc072488b9116266a73bc2850f1139a616691311ccb014411e4e479a0a0aaa609c3190cfd1f8618f8e608f13119426981810f1215c2390c7e10e42304a0c8c19112f53816190928a9bf340d47234dd39dae430c24890ba9b571a9c35593a69b47078c0e14d8d8b364afa55fc6db157d35fe55f86db1581356607b80b88017002c9e34cb9801632e26a8c00b1f8533ae00593bc89cf002c2734ce780164eea660c00b278532de00593289957002c8504ca98016435264fc00b2685322e005921a98b3002c8264c478016327a619c00b1e95302e005901c8faf002c3eb48c78016231a601c00b26e52f8e00593689767002c62c45f3801617ca3a4c00b0e9124ee005893a9013002c4044b9d801639a25cdc00b196d2d7600592e09693002c5d949978016265a5a2c00b25a527c600589f0955f002c60149f38016488a4bdc00b22e5243600592d691fb002c7d3479180161e42478c00b18652076005881c91ab002c91248bf80164ada45ec00b25251de600587789177002c90648b980163542459c00b19810c3e005830e901b002c40648af8016457a456c00b222122a6005911281cb002c0724033801600ca452c00b21f922863a08cba912302e407b867e9117123431448878d6643e2370c6e119ad21ce35983251a0d21be058905f038e11748ee4865a38a18ba32bc5f10cad218606f80cd06364742060c0c119e1215e05882ce818303043f548538d5e1e9a427c00b2616067460a847d07621f5c325880d0146309a420c29d233e4672288c4211afa144241ec0bb11da01447cb47d5968a213c5ae4259801609623d3c58f0db1105620a92d08f2f0ec48e6471f88aa420a38cc23105a107e62ca8d2e83e709dc13890288247099c60540bd9e6a374c1358f2a80d3408c83682751c39019e0fc80bd03e5009622a9008801723c43d388530246002c1c48e650a8a1c643d388af00ce01a40b7811b0abe22f426584f50f86075c39188a10e3e009474088610f2e221c1c5886f0d6604bc88283e3107a229484c82ff0f7a025c46a82c1042e37e23cbc00b07123a044308e650a8a1c64457806700d205bc08d855f117a132c27a87c70e8a491c1e688910f2e21bc10d920a8f2f002c1c48e8110c239942a28719115e019c034816f0236157c45e84cb09ea1f0c0eb871f0d6604bc412910507c620f410b879711491e9e033806900160e240b7811b1cca157c38c871f02463a0445f88b310ca215c65d8391071e1f0c439888b03ae1acc0978825220a0f8c420821711521e5e17f8725812e0b0238cc5611cc91bc62c590f88c4f163462346198aca12122e5c5ad1ab116f605882d08a3709b4702451784ea3882275c7e10fd6493c3a18745241112de26d8654896723fc8fa8caa87671ab41d99324887f101c1b8443b89a61f521a5c39f026e310c1a5887f22ee322c2ae811107c610e60c6816e87371b6c36e89f28697322c3558137073e45dc8b6850f0e320d2c1d283e311ba05d21a5c1371886322c355850f00b20cac1a5803308320e6a1f3c6470c9a0bd499243c385e63c521cdcc43073e016411d83779d0218ca1b9cfef0c5d0dc604b88ac86970ca464542e78b36144a16dc79706cd0b662af85d884bb09741e142d585aa06bc0d68f2285ab39ac0d58e9e84bb2e740d881ab1cf10506323909682570f541ee411782a605ca062c58b0b2613aa060c7431d9d026e5f18b571735026604b8e6a80d712e425990ec801b33ac006406586963572006c04b22320034067861f1a0101869bb811f27150036101804b04ba44640678d010d8a)) (q (ReplayFast.packedGroup 6 0x35d69cb8d75007a01d437c86ff23f21c2c376814720d63ea428e8fa29aeb35d498c86f90dfe47e438586ed20d63e826bacec11dba18e477047638ec6115486f8d750c72439a3b1cf89200e217c0818fcb1f7218e47e34305a1fa1d4c39d877b23f23832002c0f105ae0c143b1925b24c60012498c1f704a203ac4988dc70c7236ea5adc2c323f50d462b18012857b0d441c482bd16b601261a980491a0f463c88c4b5b86a20e2469882bd86a20e2415e882516b60e240094b5b86a20e2415e8353026618c4319834d0d4a194c41285e90ac60f8c0a0c1f902822792387cdb3082e035448642bd857a1c3a310c62107ee44cc6834623864a1acc43983f722650af61a88389057a18cc11886310bd21acc5f2887f05da4514088831b0692049406680d11962188c4f28e671ae5188e36283830c52057c88a8872802705dc6d78012857b090417f8633046a08bc118860b0c6217a41c486b306721894175862325361b9418d83551aba0c9464d80c9019a03440738395023623844868ceb0ef61d4c5ac91f90e762d6c2e3887f224611c42ec837907fe151426482bd1072383683586ed1f490af65b882bd12892d6e57585631c2a24f45ad8f869c072d741f7822f08511ec613c827704e2406a1cbc27704e2409205fce0d1c2618e47014037817e4094138839721261dec01b87b11cea3ab46aa8eb48ceb2e9433a4e7384ee09c481590190c72408a05fc03b04ee02fa5adcb55269a2d6a696cd2d19e1396637682fc82230d3c088816e9c9f167c1fd84a49c5f09c438fc71f21091c3e38783509c3b38bc72c86391c9d29be5378e1c84a303bc0fb40bf872e1dec38691ef0dfe19cc03987dd017e3a3c73982511d2143f67c48f8b88aa3e2a849c3970e1a1bfc82fc6731d3f1f7474f4deb81d607da6eec05700b20d4a3facddd1bee1fd46f54efda17e3bf471e4d6fa192430c31c90929adb38f422b90be93db1aa41ff43f9939e11944f6435197ca43f473c835127662eba1a8c39f07c621fc1a882ff1ada0fe40fc85e9175e25bc5e48d6f023604cc0a0905e86a345549d983509e273c4c2ec50fd9cf22f942a2863106a217a44b7854510fe0e7c1f182ff1ade046c0998169081e07e45d7814120be2f220a0c777073e37f41188141246a194c65782cea0bf132c27a87c303ae0af43298217170e1c9453042bd89ea1f0c0eb8b8714c24b2404b82bc86a345541a88d6517dd0d462658bc882830e7c6fe823106a20c4c818842507de394491a865302813d2635986291b164a6c355834c974b038c9264acd810e023425246519f8206b476b43f98ca20fe24eecacd13ba09245d24e5b873e417c43f4d6f81b60d4c1d78241108d2d5e20492691e912d0e1cf92e71aba0c94117815f1fb64bbc1c149e587c60f7464b82ed13c9026e5ab809b168531363688e5a8e072abc45e8d708253313420d812880172264626841b0b3235bc255805100161c0c05980d113fe454a434c7e30fe2358c92a886885cf04c41734cb5996a17cc5a248bf989a22646148127026a2aba1a8c351112a08c46fe834d026622fa87ac11f068d412e3588d729e3b1a9c28748c78d0e13da437d16b00ba046c437435184620d4446386a92451231e118889506a2231c3548f1c91c3238482550f38aba136496850f18abe4de20c4c08b031143be06680b49cb71abc72d4e6f8da2396a583cc35061e4a940724af795ee15445834e3b947e319c4f14e279c76390431c8e269717060c46e82d0967f2e2c59f4d6b8836189a5ffc5511cdd22fe20b88be85cf165c0e480ab19322ffc2b08d6b05cd43b626d92df0f0113be2778d62a1d7088464350e3867e1a1436650cb921e4c2433f43f987f2432a7adc5e91eb51b0635c86c0841f080c107509b862a426a86ec6cf03f11e5e0f18796a1b316d416c4f6187e23d82428c6d510a13a1e0408e8687870eb41e1411186ea04427bac4dd1ee903b616b80ec9b27364c3244be397c608f286ac05f234906ce1c881b28287040c0a14c0b89c2302a43ec03b10f9388e0798e22841f007410749f1a42e27c251bd1b9263d28ae90b90ee944f289c95649f3a42e27ca513ca271456156451b4a1da29a2872868c0af00ae12aa829c6a90d3e1aac1ff90530c51426635687990a024262858c409080e2bfa857d1550a962f1a853d0a716a2152c5a350a78aa2155c5c850a58b2e258c08481c490df100443750a38262166c0e150a1826e1d7284ec1eb192d32761648c9ca0bf05dc82f8e7ca11b2f1c2698bd6a0db1d14633506588ca4c7282fc179020e05da826c6d310893da615c850e96772cec2aa921e9cf7066c73d85850d56334273dc19b0b0d397e7b493129713397c73d8b891f310a5635d829482531a9c0948aae9a53133469443af875e078c825cc79069d41066d783dd03d6150a81acae50aaa2b42814c1eb03ce150249dc0cf019a03441eb893aa03b0c9c3298add0769372606f82a707a2372280bc6870c053d4e7b482ca989f3d4c62750158aba13642cc8415193e30aa809c56126f140360bd808f038933562028cd4a0170c8477350018dba2b927fec32100c13fc636e89f6914344fc08f88a10ee12e2e2a8855717153fbe1cf83d10ef13f6e0b583dc9fab25ec1ef4fd380a201540e44e4d8e8a39327e1c325026e46327dec3d306f93eae36d8a049f4f) (q (ReplayFast.packedGroup 6 0x17442e3858b220a20e41eb8ba5039611c400b8cd7138e18ac2278035126200ec1358e3c80772b5481f90490c222d8201ad33f2362387c035827703e639cc7b690210a3a2d3200bd1b1006a0fb4211933f0bf600ec00b893101d23fec7208dbf05ba194200bc017140503a6498830a80774cfc8d88e1f204a01ac13b803b140501ae7f2907b1d6e418403582e10fe900d61ff842f006900061cf800107c502fe1ad80be80030e7c0009177069e0cac3394001824a000441c815f073e0f7400983cd075d00062488141062a0d2408d831115ba426c33e82ff042e0e7c3c5800102be0f74009837b01d212348168873098207542ec8aeb16ce387484482711add03a60a083150002057c1cf801307ba0dec6d783490f16124402a874d024a046c1888add2136090433e82ff042e12c42e385db0bb2448c2c581d524b21714256810301d237e459b8b35165e2cc42a58e1c82071c340818a6f0f3e3882386cfb5039a3fa2258c31500aa1d341a4909b048219f43598aeb1146118469780790d4e18a431788ad1806393a03cc05522621ab465485ed047500061a48141062a1e2c24880550e9a046c1888add2136090433e82ff042e0e7c0bb80010ac612342e39123205a34bc0ea85d10b16217403c8df9166a289457a893716660a140c08dee80f309c47fd80791ed63f02081c8311fd100061a48141062a1e2c24880550e9a046c1888add2136090433e82ff042e0e7c0bb85630962040c0ea80010e1a1b442c58d2e8e1b171c8d88471095a1c32000c39f000234bc2c58471095a03a6138888501d203bc74a4885a176432496e90be83ab270c4ba89bd1376269c4e28f951975040e2e383c11a5e17442c58471095a387c0ea91b110623f9c7cc8f651fd63fb47488fe3020614740748884896305041cf81770ac6448c2e383dd0cfa0c548168d2f0ba2162c2638623115e0f5442e81cb138e22346fc8b351bfe12c46b7488d80f209c47fd407981de094439d925b00ea01e401e8271217521760ea8fe9106229bc6fc8b34906303bc128873b24b64c6403a803d1d71188e44f8897111a2174418888f113512460a0831500aa1d34092909b0cfa2904246902d1a5e188c3b1849110730e7c1ee8177151a158a3b1ce7d254d12460a0867d21360c5402a874d148212348168d2f0c460904217811b06222b741cf8339006b3b1425281770ac6171c2e8858b006a018c2488d4f05ba37e46ff84b11c8236fc328c06b0fe912c6258852186b6379a258cec50e1a2484661806b096206b47eb44918a423b5c7fd84a52176430c6b786510922250a290c4a504e21bbc1ad8839139e272429089ca806b12940ea8a5f0ec629bc6fb8db91bda37e401a4763894a3aec7f4907504a21cec92d87dd1f6a0e3c0d68969129225144ab840508ca4202311c241091a12948168349024a01540a0831506222b741cf86b306720d545cf8c9b11c22d040af83dd06f60fdc3119131018a2bac86290890dde38746fc876316dd2d061aa848d1d8a0e0c362844f02ee12b42b185c714be1c343778ffb1f823e1432886e28e1b018c6a782dd1b8a1fd46ff46ef84e21bbc1c9870d0dfe1f747634a5f94be37dc6dc8ddf1bda03ac8f94a5f83aa3fa4128873b24323ed43768f789483050418a80550e9a0d24092909b048219f41cf83391c2a158c7ed815f151a290452f474d8c161d3252fca5f1df92a363e281e301ea34ba52fc71f0b8e4cfc18a831115ba1e2c8d880d514be353c6e282dd1bfe1fd425688af03d616c45468e5494bf1c7c52f8abf86b643f2520c05502820c541888add2136090433e839f06720d5491b83af23622904317860b0e3e3bf470a80630ac6057c5a185c70d3240c42e8858b14be353c6e282dd1caa37fc3fa84ad151b11c403547f581d6474a16ec2dd05ca38c23bdcd4f0ef61d4c8fc873b1bd61fd252fc71f04e20af437780e901de3a4a520c3150c561b143a6870f1c2924c613482711c1d0c2e135904280e703c4137830b257a01ca339c67307b920961cf80488f3f2d045e18ba90a922d9238fc71f1c3d1d8e9308b8282830504474474d991210a2387c39f1aba0c94988815f07051bd62558d4c8ce739f421c46218d660d24092862086a34a6c8cb83da856b1b6c52f427da29a2902024c27d009105060a0839f0092050413ec39f1a6108a61cf83e2844f0e7c1a98133069a0ca432988250e1d02fe1c986ef0ef637843cf8dee802f089c53780bf03fa2a34713835b07261bbc3bd8e311c5647bc00b42279ade00ee13e839304520d6c15a803b03fa089c37a86fb20bd0ad67bb8f6f0c723dc2114d025007608a43ee86731d2108a637d86ff0dea1c2c1148931056909f63a9870d0e761bfc4988e9e82830e7c13e834d06a604cc32988250c660d441f186a50d5205021a8c39f104a0d4213ec27d0c6608c41cf8be507c621fc17685db0bb20c6c2c58b5884fb18cc1cf856310fe0444092823107c60bb418d80cd0692451413e91cb1a5e399c64b4305957e3bf415ece2f060a0e4a13ec63304620e7c15e856307c6090443f82ed0636182c8918631046a044409280c9155e22b407380d102be0d2408d91450a8a08bc10b86b306aa48dc3628cb1075e0e0c67582430c4a2d6423883ff09923eac1f182ff0ec637e413e874d0f7e13d45b947638b8e1d8c6ba88391671) (ReplayFast.packedGroup 6 0x2fc63580d502060e7c1a680eb80da129206dcbe501aa02fc1cf8001088e22bc6d7835b17ca0e7c18a80d5017e000422388af1b5e1b0c08186b3239e036c02a8349064e08ec104817681b7000422284470d860c5406a83110d66194c1a686ab00da4c9469e8fd8817f0e7c1f180d517ca0e7c00080bf01b60d3c355869f01d62e941ee40eba08222ba05fcbe50206035411383510d360e7c738831500020c6416e80550482243c1888515067218bc117890d082e19f47b984ed08e6361c11a88af07ba3c546d781eb002e46c407580be86a30e7c5f281031ce20354113831500020b74317832786921acc454812500f10b76000865306a60d34355869f05ba0f748208ba50b8108d680e83af1b062072113c001073e089c11a834f069a01541a88543005a10e4177c67d07c508d600086c30d520f8c1ee867d1e91089e0008103073e089c11a834f00aa150c1178632846b0e7c081822700021aac354832b064e18cc11a860b115a3dcc23d82ef00021b0c35985b71b160f822dbc67507c10bbe35486330c163dcc23d929b08720bbc829427184e2211a113c2270c65150e3598349176604943a4444183d60f5a16ec2dd0a8502fe70a815f017d09c66d882711711040e0818be4848f091c77e42dd82be14e2081c39f000208a418a81030d8e4b9c98291370c561c3a081c39f07ba0b74070822900020354188839f192e0ffc06d8103088e110409288ad0c5d040e1cf82290002035416e80e1192e036c18883ff00aa0c9c08181250be616dc33987b704b21ff22f9c22905ba040c106c67d098d040e1cf82290002035416e80e1192e036c18883ff00aa0c9c10684bf024a10e408187170f6e15e4818862e82070c6418a8103228910e636185f30c510b7611480d506320c441cf80e51b5e0b741adc43906a50b761cf83dd05ba08a41888319062a0354072834b00021acc40e81eb03c60d6c9a283f50cae44ec51b42dd84520c4418c80d501ca0d2c1cf800107ba07ac0f182dd06b729342cf8d2e85bb0e7c00083150622035418c80e5268a410434f834d00aa1b0c487869b1b5e356428a8339103a07ac0f18ccd2362049470186e925da1bb400b80eb8e3e3bf415e827106b637fc72982dd1b8a03ac2178ca28ddb271c05fc71f1dfa0af41ad86ef017d1ba6666867d0c9119ce07084c50b6e1edc32387fc80db37740364657a34234f4635413382664222328d0b31c6e116485541cd839a073c145921d05f9188615a8a608a4b176c2ec85b501e914862da85b3115d0c2e1858db08a2f0fe4500420984121492258cc6b094912a68668e4308aa433a248c80d0cfd104e5488db108aa3a0c7358413035a3c3223fcc6b1b32305a238cf4d08aa3d42217c4b51c91104e78f84551e4110366e682671b9d00d60178428800300041cf80351a620d4a000c12f00010ffe973865307ad00d6000812f006900061a5800087f7476400491e32336455a1d7c327183637243db4397a4be0f021c9c6630cad0ca62f7860c861709741358b88860b35b486242e9a5fe1212170c2f1201e4a7a15ecf891f16379a06aca6501a9091e38f826d020109162cc84a882833e5c3c887e68267387c22c90828003209400040379a7a4a7c3174001873e000401b81411fa2310c329832b065204cc74083e30cfa0e9c0ea4103873e0c5433e81d5011608143c788b9020624320a0c39f006a3a041f183dd00aa049433e81d501160814666878f121a3fbc081c47f182d01fe666867e80eb1e3c0ea403780ea4b9c72d80010c66261435986cf00ea3f4434f86ab0d520e7c3298329188604cc1958f970f220f9c3188c170452089c3bb82af00660f9403f85631a5e1744621815f0c62187c307839f067208940a08037020508967d58a06806f00dc1cb8faa8287411c71f826b20f105067fd8e3d01de41d482187090e260892081ce1f04d2383a03ac39f00e901fe246861d182d01d600086cf020618cc11782350c1218c4532890d00fe01d4009407f81b60c9c3598f330d8a35441e340758d660004319863102060c9c11a8a65045e24340a083e50d9e036c310860f0c12182c11885fb067215142b1815f0b8e43741f1887f1a5e17442c580bb246e03a417483b101ce0af44e3830b1c7a0ce430783e5057a036c08d832700021b3c359839305c210341ff845d1afe091c03f803d00ea1bec37f87050826050c1228c051271050e8ed8fbf1da63e0c7fc81ad028501fe7c08ed1217a42e49cb807f24650b861c983e5057a4cfc1fd8305048e0b840c590c685c33a1c1708f811fee3b449cb87f4860b0c145604393a0e641e48ed9070861735fc1c78b6a857b3bf438f830b057a37143bd852107250af638f8abf05790c2e38f8e2f1a9e37fc72981f70e7648c490c85211bce35543768df285c3255485f41f385ea0a920eac6490c96023412c41418d9e1f9c94f83fb081904461248b8882070e7c1f18ccd073e000436786330c621f9c117823119ce2792074c6e91d320f7a039c0731c723844137903a80e741bc28b902680d7015c214403b85ae01ca01ac39f02220f72000c39f0092000200bd2a316d500061cf83e3073e00049738353069a0cac3b18177073e00041a9834d06564b9c35281411a5e1d8c0998319062a02cc3298bb906521ba4188867d01aa243408d86a90d561acc19c85631fb6)))) (q (q (ReplayFast.packedGroup 6 0x27245b682490c2518564ee8613a2360d8a268c5dd103618ac31681db15961b3426888108bbb18b40ed800115250f0e40d862b0c5a076c56586cd10221d640008f9708020d9c1e184d1a2f638ea1e1c919150a126450641db8786155c0ed8ac287870f0c0ed892b099f047c6b090590d990f0e0008a7303b7076c000842d0002076c48f862d0002076c35d881b0c563ebc13083c31f2e0d9c47684370d9a20443df84d113250f0e00081db0d761abc26786cd10221efc1e1898313021014115885c8787000440d81db0c5a3ebc26786bb0d9a20443f88aa90c5609843578613062a01f4989822b0f420a04039855f0e722edc36486d307861ddc2ee867e8c271aec36688110f7e1fd4268ca8914262a0c5529241012e092454b855f1d79133e00084378aae2a0a1b3c3150f8201f498982971562033462e41db83b61aec83486cd102245ec98381b683b7206c31681db0c560d9c7cb8401273a155c2a288e5099a429c9378b5483b7206c315862d03b60d9e35d86cd102245ec983880f0eea241c4b382490dea0d8c88d891283b74e742ab862b260e1dbc3b4872b16ce1dd42a58557063e1aec4e38b63049217943098a6d0c2a0d8c1b38659099e134421b81db0f45206e36d8af10c5a206c8aa490d8b164e2240dc0010db62aac36d896d0d764c1c3a2881b121a1b3248bc58b18ae2f1a486c55719911bde37b86cc91171b6c44548e5823e4a6498348e18492086c04b8ea2915b0004783488d8db6455473c8f010aae2232316c62d12b61b7499b88a30c5601f4989831503060bc41ef89f7115a0a3480092b117be492c1248068915b0bcc7cb829d0f722ac244fc6af1f2e140c87c489ba7021dba37ac6bb1af2319a316c95b113e18b41c8838d0de918b6000889b071e18b2454c38f14c5227e4ad86dd14a6256c951895b0dba2de445688a9113e256c45186dd2002086c633876f0e9e1ca4171862b11c209fc1248bde91c3116424c48ad92b630dc451862b113e256c45486dd115a1b34408917b18ce4002456c6b70d762b82454c95b000210b2451c95b17c9227e4ad8ff091371b744c54895912a0e3c44bc39114e522564c9838d1349209e10d8826911b22344b68af11022047c8d54891823e24aa447d23d0bf92236366888b95e20e34555488580ba256243fca9f071a2b92439c84711fe05ba3eec29d1b251bf637e87dc8f831f04029927890bb01749bb898890731b6c04d48318d8e1ab429f836d0011209630e9117182d13b64cd84ec8e3b059438e482385da124c06782ac8fff48d40dc47fd91ba4ad444047f58172365444847d58cfa13c2174c1a5239a00b406f82a505d11ede4d489a7135a1ed62ab805c8f530e9c3d4478f8db62eb437093be8f171b6c595477fa53e305c15280e31b211dee1c991172389151e36785468aeb0a6c6c945478bd615d2159c547056625e23bbc575229618323b1cc6b1b32192a3a6c55d18611d2648289cf012e25f2390c6eb1c36099c71a47138be2222a387c72119e11c3620b8db286573234097839f18860cac1f183dd27621c260288c9c8e0b1b74527463f830218fa37fc2810df711743f346f58dba2672377c4cd09962532376c6db1611002e6b5800a8dd3290c04b8b748a9f40dc80f826f1c11151e2a789f513ce151c4f04075a61e01d233bc0e1033d19d67228b6a8aeb15d430645839e96121c92480e118f2160a16ec2dd0fa90ba617481c08ce703848e6435186a22fa2329ca3d16e2025c4a445f39d063c5c73545b780662ecc083853c8aeb1e6447245438f3602ca29ac8090c9111ce2398a8a8a4b00cc24187d689db075404582591d1200ca21cc617087111ee262867688e71a9c83e443984b23c921ffc3bb1e6e1eda012cdff004a401a1fbc0df1e9d0fce5b28b3708ca2d4a1d7d37101c90d6e63587b50c8d0d4e2a48948845331ac114834980620d221a8cb1f050a29521a7c6ab13d903562fb936d01a90d3602381c8869317dc0e043278c8a0aaa176c77f05950b7616e82ed174107ce32681f30c8d0bb6202840916f50b76203840916e108d63538a8b114908ae3688f588453112c6cc8c6b01c6084a113c6cf0f750706960864683731e4496083f2824b00bc2c68483138103ae5ec8b8717de49b45d740d588f6193205fc7b3170d01e6240891680932f9c5ec85a3179100061cf8049000101b61fb853e800300040dc800124ce0e7c1f18001073e1acc036835302de15d40e0406d825e0006037806d017e0e7c000855f260901b61cf83e300da035418c8311017e0e7c00083dd0abe05dc5ed882280db01b4075839f07c602fc1cf800100f2157c0bc407980da035405f839f00021acc1a4805510fe0bb418d80cd044e22a42af812502ee176429a8078844f1e3c987855f0a4a1c5a036c39f07c602fc113839f069a0004186887f0c6637f444a855f00da40a41ff4227873e194c4f242098ab6325205fc06f017d040e36a86d10d9e002499a86f481d708c431940bf817e4b9c07582310456040c00086c7064a2304359834b0ffe2b3479e83250d664abc5f140eb800202fc9738f3d017e000446092e717ca18ac04fc09f26c102fe05f822881b73fc450340bf817e040c1cf80d501b631ac1048353069e0904075420981b62f9418a8103017e0d2c8e7820900aa31ac3a684a484132f9418a91cf01b6) (q (ReplayFast.packedGroup 6 0x15d61e68c9b078e4cdc3728383a0c60df20cfc367033e08d618a8630833f067c5f28727033e076c30383671ab201a43578faf0622183412f86a10d521a6c90a92f1102623fc2b181b7106e056c70a92a2833f18c40ed860700021c9c1b38d5900e601a43578faf0622183412f86a90d3617b42ba8b9f1dfe0e0c226819f04561cfc0af816304691cfe2ec85a10e7e20dc0ad8e1516722d1c5aa8b6720ca2a0a39fc93f128e49844a546078c0e2f940ed860700024e3c1b38069063222041ed46078c62076c91a8001271e0d9c18c83111102097c03980690d5e08ac8ec902d07ba1abc115811702de0dd41bd86070eed1cae36d8f0122aa133c4b6472786ce01cc0348c9b1f5e4802382c62b17c919be36982991cc914c62c985d70bb6156c5ac43878db63c0415a8e791f562f1c595832122f90aae549839113c50856197821485531b148d986e505560aa40bf8e470422038c79d83870a6236aa259c6c5065a0f3464d83c71e561b945cc84b3070d18b600886308aef4e842c685dc80f320542bb88170e4e01e436e93748c2b0e4450945dd89b21574363815324c9172e1468008869b05a41a645798b2e429484a457582a6157c7ad45558b16172a1b3c1db07c508d602d80330c46104c42141178abe045a039c0690aaa3e5c0398419130a108445e85eb0d9e35c411a82b38dba4a8c2a88bba846b08d431582b2846b01cc44f80010aaa01a47cb80730c6217ac3678419130a108445e8d71102a15dc40b872710221e0c2bc8011046a19f42788575073a4a7c1408401218a10b41c8836715d227bc0c089068aeb19f494f8f97083210841e682a314563b2a11acf9700e618c40348579084210642f589850d9e1abc2ee857507c608d462c8bb68bbb01a47cb80730c62000400885eb0d9e10644c28421117a35c440a85790e7e193468985dd03b60ba441e82810aaa10041f083bf0aee204440b86150f061c9c28380790fca0d9c49a8391108d18560008811102e1e0c39380790fca0d9c1c890448bbb01a41e683de8af301cc367858d206115de36684ed8dba0dbe9ba87f880f32a0c5528a9721ee2a7a039c5551f2e01a4039807911ba05062a2836f15d501e603c801100e601a42a28f97246a452c318839d25d215dc1e681410bb9126e2a28aeb271e0e747ce4079800201a42aa807900e50dbe1ce930480f315147cb8aeb271e0e7408b40738aaa3e5c4c28069246a452c0ed807317160dbc318849b00f220948a592350bd6261436786af09da158c0a9816f00ae2ecc3c88c3f182e4d1c455861f242113b60bc8177260a3d843f783dc80f33f8403c856302f205dc096814f09d915de7f08f97130a0b446308c1725fa266a24dc069000201cc7cb8b8b03b615549c783db82f2158c0a9816e80e701cc00882b38aaa2f920a0c6af0bd60acc97483db0cc204b40a040738d9e1abc03986d887b71abc2f582b31f2e0f840bc8661009a0502159c6c50d9e0cb41e683c7124e1ab430f857f0c8d01ce159883d1f2e00049c781db246a15542f58069246e167c03988dd074e193494f849b0aee3d0461f817880e717ac31592371f2e452c91a83db0cc2193494f8141093615dc7a0861f009a30fc3be807285673e5c000938f0aaa076c8a592350bd61abc31882b31ae61ffc3d481c1009a1cfc0bc816f18fa158a159c6311f2e48d42aa85eb00d2167c159867d0f52191c2bc83c6856718c403485eb1f2e48d47bf835b03b6452c2aa83db079a1ffc0e0804d093615dc61f861480e701cc15946158f5201cc7f8455592b601a42aa800103b63e5c36786af08620f8c18985eb045626141b787c1271e18c45c586c5104a0f741ea899b0c5233f40b7436f8bd63e5c36786af00fa014c7408bb7235e0da41b787988aab076c2aa86af00d208ac91b8f970bbb17ac31892350efe19b43378d91054a19322aacfaf00d2076c1f192370f51076e1ce8069800201a40ed888a80d301a40ed8cf686cf26ac4d789a721ee26c2034c1db1f5601a40ed83671b1a2f921b3c6db03b60d9c2a280690f56026a1b3c0690c5a155435783670c2a0a347f086bb0d9a203c3ba870508621772382c6a1001218341df888106c6103c92f83d9079118b603481db09a220e430a81db1f2e1b6c35d86cd10221efc2008bd700ba2eb230acc4d00d1064e2f78aaf0156425a03cc1931fc2164403c8c0b12f60a5c16545558aaa17760ed8be48aab1774034855503b60d9c15a8c670dea1da42a287cd181e1b6c2d086148bbb076c1b385dd0c5a20e437a462d8bba076c36d87048bbb076c1b385dd0dea151436d8bad0a96245a30acb85175a2fdc6948bd68bbb076c15a455580d2076c5f284d18d9e1abc21843c38aaa1bd21b3c8ad03b70044034c1db134a076c0348001112d076e034838f00020e344c940698c5a076c56881db0c5a278c40d84d100fa1e8418a83670786076c315862d1f5e09840008b730c561abc5d38bab230609241158b951f3e119403444d186ce076c31685dd103618ac7d7826109a1184e4dd855113a513463fa84d086cf17740ed881b0c5618b47d782611f2e0d9c47684d193c62dcc4a58a3f11c22e9a1e1c81b09a24c4c14085dd078618ac31681db15961b34407877510221fc435786150c261b7439589db13ae1794115864108ca2752395cbb7077e0d8c1248ba68c27) (ReplayFast.packedGroup 6 0xebe4448ef5075d1a168ce8bb109091a0e1ce83cd241d161603486328aab124c3dc8bb68a1b00043fc850d01d2044c7804531a3da1252286c50d0ff1144e576864f2409143628680e8872f0c54989807d26f63a943d0839707911436286806915463c045548a89062a4c4c03e8bb723da0a0417985130e720f5c00e90ee8a271b4c9bd8a9315da102c327829287871ac41e1450d9e021b3c544806915460c54989807d26f62edc12591ed052e1e845498e4b07ae1b8406681e70a8a124c0b84191853a21041dc91eb097e064224ace5d0b2e0f8c1ef824b05960bcc55d83d716464d5a21bc46508bd0f0e3678c828227165c4448bb70bae3f844068aec81d301a407492e70a6210dc2aa8cc5092a28cc89788110dba4efc5bc83c30fd61d1419f83470d0a046c08986cc878733c46498b8316fe1b141e144958a62155407492e7086e1ac42868c370dba12542cd904d21f22c747028be0892b155429880e9198a143461b86dd1fe2257c04b85130fd61d0c3a28bcf251e1252289c7bd2545143607492e70a62256c21b41138b26151428684dd0a26109c02681128aab03a497387f901d24b9c29884371b1a01a407492e70a62264c9da8a89142616142aa87eb0e860afc7808281193629e41428aa90cdf34f431745558f7a2a0a21bc437198a15545b9862d0fd61d14947923b160918b643386048aab10dc66285551d161b742058d7b0c4748ec58e45558aaa10dc662862d225e204431187eb0e8a0cfc3428e9d0d9918b651f840b1af648ec5114555886e15545b98947099e155c59c4555998a1554312876f0e46188e30286230816278a312d28f068e48ec9c946238a9e21aa2aaca3f1226102c08f9108886f264c5498a1315124ed420586dd10d62a7c3f4873d0e82479454b8437092f3a7420586830dc110de5498a890dba2a7c2058a130b0a125c22e887b153610dc936453180d203a49738a57154627ec10d8531073a33ec67c84311acd14c603480e925ce15546b38f3f14ae4b9c55189fb043614c4303c39d1d5114c6476934b0172189c298455592c22a8c234cba30c46133a1e1c6b1238a164c6b983930ef649dc24640e9800203a47f8806908d203a41e1824f186e1b7454f8b7915ca319c5f2934f0ede2f840eb86cf1a7a0a044228bcf012e257a1e1c00101d23fc40748069049e30dc745855516f22b1c1e18a888aab102c36e886b153e2b9483687ea81d30004074806912b6278c4bf89fb13a226944c9840b0aaa01de416807681d3256c000806901d2181c9da862500d2108c337854f209d189650c8a33147e1aec37085571461181e5518ae714ae3a7437a40e9800201a4312862d276a181c408866f0a9e03a42a2855f15b21b32337cac715122dcc59c85570de9153e2058d1481d301a4211862d276a41447ef939d01d23aac2c281b1221503a66ac87a10176153c00e80e88c0f1f8c89786070c0918b64898a191466284c51f811f081606cc34388e48c4b2a8c5738a5717461bd4311c55716bd181e3038a7b1509181e3de8a7c8bab1b7480087f917be33143f04585923e025c54445759e5a4d2c754455592fe27ec938899289ff2584259c4cf1545126e2ab915488d301a43174089811202342c2443d8abe17521c3d2810c4a46021c2c43d15610e0e57b854b15f10d9e0a993391876157c89e42fd82aa2062167c6b7258d013e0278822858b26147cb8f8f055907fe2ae81fe846b13642ae8cc083b717ac3268f7d253d064e2699212830b1b1c2c5855518fa1fca0a0c6eb0e42382a04dc6a70d424d7203ccc9b078e344c1c140738db642ba034c0790a8a01cc0348367013600443d581db062636cc440814123fa108420c8185010e0b1446a802d0325076e03c8545013600443d58069046a20e204dc36700f201cc034800101360c541898db3156222040ed818509350ab621084190e050a0e52491d9098d07fe606928102a64bac7ad84190c19026e03c81db00d201cc2a2809b073a15d4159839d025607fa0edc95b0137000403c83670a8a01a41418aeb02a63d6c36d809b0632076a141c07900d20d9c853839d022d08d61ce813121b6011c0bc41ffa50217748d08c4e83b71834440849a8327064c01982150c6106166d98313110208d4318407980f200440c28be48347166c1ce8131038607240f09178833f3d542bc418592b601e4008836700e601a41aa819f062636cc440923522962f9415786af0b2e10c41158d7306c221440d18e7f078a002422f902d03fe470c0c28cfd051611a417e83850505067e03c801117ca01a40ed923b073a067a0f8c5971a95076e316807986ce01cc03480790bd2076c189860d156222040f88235859e022c2f4860d0d8a1abc43684190cde22f484b8ea51e4a0a348168d0509fe1b620f8c1db00f217a4306836706262ac4167830d00d218ac0398001246a0ab491b83890e55076e03c862b17ca01e403986af00d217a425981db033f18ac03483670002045c1c341779e020e447d5411782a6045c2af87fb02ed01e61b38235033e256c5f2800100d201cc1b3819f12b60e7435783190aea01e430683290d421aa40f8867d25e22e7c99886d9266e3e7c2dd84c70ef20064311911905730ae470a4079873a15d418c8d59110201e4281850902f101e644084012742181c283807910e606da303c0792189))) (q (ReplayFast.packedGroup 6 0x43a4444859d21f218dc34b829719a243c41fd85c5268e18ba1fdd25708810a5e444893b110e0ebc59181e519d214d2052c0a517ca0a5c2a287ab031d0a5e052829717c90a6e0189140852f029414b86db07f6331c1e1878e852f029478341f5a52e4a3494a41f183ea23f20cfc1e51abd044e0f8819f230902960c785fb014a1ac42cd80e909de242418a93371ae60f7c23790a2814b14c414b80a5022610b2052c531062a063c1ef80e90bf606242cb8fd327060294576880d1abd0a5e2fd818f0a62062418a80e907be0a6c2a78aed0cca207414b842c8a9f24ec14e8b8c853724243678189062a165c2188fd30d2a1a4c4f59383260200c42fc829b014a199c3eb83af090914c62fd84ef847203a20c7c001112a063a220c58f1ae61a5442783dc844f198c57641f5854627ca0c7c001031e07d411386dd20024d3c4fb4227885a07d60fa9013044e063c2778e8b0dea11040db44ef885a089e11386eb031e2b449a789e2844f1bac0c784ef044e24aa277c70308830c7c35d85e1260e133c3b787690e4613bc3794227a69e241a0c7c1f508821664113896b23821ac459492b10db208ac0c7818117a9089e220822703e9110629885d508824a140fa8595175625ac6f284ce834f1b3c2ca81a70db21a5c349854e88831c840fa8441230617d237ac92b206a133c56845d58a622aa478381f50ff2110665f859521f22bb434b86930cce153c5db844121d114c6298873f17c914c637a87270e7e4a140fa91c103ea175436e85f10cc634f458e8ff11d420a04298473f83ea404c37a473984461d6a393c6f512b610b2390c6db198e223237ac6f50dc31b8421646f58dd61bd44898a3f032228c237ac1f50b2a44bc40886f50e061aec6f286cc8e072b440c88ac28deb44bc408892b0d764e7436646eb83ea16547258de515261b344088d5315051b868008c370d7644bc40892210d991a0e331862e8a270c54289462d88fa467442086a7109d153e14e8b15176232b440e44ff897a22ba0fac5fb03e9092e20487b483eb000412581f5277d092e0fa84ff049513ae2758cf08497153c12581f5096e085c563831f11922e0a2a7c4b70a9e198c57682388a9f07d427f824b03ea12dc10b8ac7063e39845bf424b951207d644a84b70c5a07d410b86dd2002321c3b7872322de18120fac4b703ea0f0c12583fb8db63eac578934f11d1092e11c83c30b260c5499b937b0d460fec9d541f5896e085c11c854f062a092c56889e3063e4d3c7308bab174e2f440fa462d8dba2a7c25b8217047218b41e18aa919e21c8c40b8f01078612dc18a8e4b266e1b349bd85450d460fec63f462d9c962a4c3708a830aae2a4a312c38d072223ea027c04f212d13de20584f68b0b159488b44ff89fe0e441c68994896f03a42c284b725ce13b22fac6dd05c63a2c43f84ce8b0b03a425b92e702ee03a4034895b0b0a0e444fd8069096e03a41c4895b0b0a0e447408555247615ec48389b7198a429c7fe89e28b0b12dc9738069154612dc97380e9071215547408993152e284c5448a931506479485b87bc8aab045c1f1450d8446025c755418590f631ac0c244dd933e137227fc8a9130513764c6838f14d512de07480011129125e42d839110ed0b1636782c48657499c195412589b60492234c58d21d910561c590ea842b17d410a43e789ba10521d9c6ab096d0e5e36783e6864703247ea42e78d9e214a12cd2870765079e18a8e5e832b0724084846e8323155c2674113852e06547f840e98226064428680e900d23fc40f3824f0442125419088c92561079e034824f032b1b745f292b1269e1a0c572411381d201a412c82e704b203a40ca86db022628120cac1e704b2065428680e902264efc27f878a83cf09640ca819103ce27444f18a0319b21fa43a0849683cf09640ca81910a1a03a40f386db11d24d3c60e41e7a6263a045db83b103cd0966074825906460e5c4db8fab120e01f49bd93370f424c6c0c089ee872f14340748191032a09641918221072e1e2c19088c911d10c8e2c9904a84b306540c8850d01d21554110846906460964125832111922eaa2aac9d1120e278c501811f19b2351c72687ea864711a419182210a9f092c8aa4469928e2dcc5c1811f0bc206ca191c22104962eac9a7868315a1092e19c840b0c0a1fac3a28c870c4a22441a3419581d214340c8806913f606540898ef683cf165c56d419580d2258423486b10b261b6c5f68d73072d064628680e90d9e06540f3824b0322211414bc7b31fe20a5c24a424b83ce2f940f381950a1a03a418a931304960a041919337092a3fc4298c2211f661b740db81811795125636e8b1c86471ecc12c8ff1052f08846bd840b1d15079e0ca850d01d20f0c0f38323052e1e2c29893be852f3974349831526262edc24a9301052e0f54583432383ce0f0c0ca850d06464efc12c85319f5613fe1108d7b08164552191c50d03ce03a41e1819500d20c540fa89d1128e2c145b98221227e20b431641f584b213fc11081f513c6133c2ab91ed064513fe2a78d7a84b30ce44db9393161a0884205910883cf03a412583150b0906560348d6700d23bdc03480e90d9e143419c8315262601f49bd824b052e2e8c29891ed176e1e8427f855507ae15140f381708323092c93c8fe1010e02ac0c8881d17621aa412c8195183d) (q (ReplayFast.packedGroup 6 0x45c8c0869d117a1df402884b083c30e240a986af0d8e18ac04d801103c1069e008815702a61abc363862b013601e46108f8f01aa11fc785820b0ef9055e3158153227a055c915814902dd055e12e85eb034e4bf43ea815684bb1abc363815301360786306841f03c2105c3fe8b49070e4602105c6ab24fe1a74978820b23260ca43f3849d14c209744b742138c5609b400885bb0ac62bac1c48079009209a410985f520b909b600885bb0ac62bac1c48079009209b43158213871201e457585630b760124134832720ba084c91583a30d96427c142939284d316ec024827304ee09a485a8e5721162374986426d8e0617ac174820325ca2e7c845847704da22bc85a42e9a0ba09cc13490b50faa422a0ffcbe509d60e2417484ff0c5607fa174c38917ca13ac0088079009216ec2a782e905c62f649588b8717922cb496483210f110ba61c48be509d6004403c862b09d617ac5038be5002201242dd854f0bea3e5c20c8a6117b225bc59682e904361b8a2fac5eb23164b941018485173e038c06885c9999614d22a7c41b0b32146423187ba864f28f45218911201628820bfc17f0c860c9c70c44eb8182359a25dc8bf00d1110637593a0887f19ec5f2443b8976311a101c2031efd097610d825c87f7446403743a984ba09a45c44387a5de0de400e802d1b690dde2ce8aee82eb25840ba8aa283c3105c20f88bc82eb047c5d1411784060e1a060c001018104562328eee818303040f088f4818307840608aac81d746b430240c1818207841c480eb1d02256c1f18a0722aa088473c811716ae2f22075c0c103c20e2458980eb0bf608e491d85c706aa06a41f1859707ba04ac6c682ff077e0ea42eb83190ef220342d784c1097a15e40898835030645641fd836108620a5c317802f0c5246141bc844081d7155491d811502ea1b141c98b132476256c07582138f3e084a075ccf10fd603ac1bb843b0bea2c2a21dc5e10bfe13ac389437792a217dc4a44213964e25a45e1900b175105d62fd862e82630c8421d4115962648ec5968a0714c225bc4ad9155023e482c3b7872310d6102473c40eb8e8e1d143a1893d145e2d949048afa81831fe45f281e10bf60e2408a91ed02563a0491d8311063222bc11c813116260bfc5f38a610bf62cb406092b11012084c24084bd08ee03ac2e4905a82633a04098411597ca07841c48e81022a48ec528895d13ea2c4c58d81751d16047c905876f0e46201c43541758bf605d4528895d163613ac95885fb0e0618ba08acb1305c60454424811f24762cb490585ff0ee21a1c3a08c4916d5045691d8a61162617ec11c869302ea2cb435882e30bf62dac08a84db06ee10fc5c343778d9e11f41bb930b238a1aa434d88ff1031045636786b105c62f6402485bb03023ec43178727022a153a393d103200501e61e680790d8a3c12390c11f13c11c4e51e811f12211c0e36283928deb02a407d46eb89b244b465b46e383023ec20abc3d502ae0df228dc6e30f62146c70046e384e609a413b8e168753165c7808a61165a088c19086e32416046c4b181c3011e05ec160878707511b8e3b7876903ae493c160900d25291b2e2dd86ca8dc30cc482b447188e23762365c0491eb91a660728809032e084a349ca6117f225bc55684eb165918562048a848c2719b438945f98b1616bc2eb44eb844613aa2fbc4cb0a9235922facb57162117562fb912489db03940cb80ca86ef3054750913926163cd40f28cb883e319d45fa41e180020e241bb84ed12b615540f08a93152e264c54193b516ad07861c88cc5138e278c5ab89e8834718544bf4131a4764cdc0d1859b0262070c86d812d1eea060c0b781e1079a07c42b3454f8d8a4ee22a5c6130a96155c4de4393a38a12341c943af8b2e15e45778695075d02ae35890db0262428c05582c9058e46548c491d11936400c896438182a64c1440f817286ff1b1445e837f0702096c7754519830612aa27fcc0d250213042ae88ab242200349824387a522344433f43778bf60e241bb417582a61574940862f070e111419788bd046a327c0ba447ba6a2193433692f6888332cc6038ccf0dc63242015c019005610a484740df81be038433c414f829e05ba1fdc42900d614621cfc47b0c8d0cae8988032825f063c052812f065507e605881f910a2448a097c5fb031e0294097839f238e04b464c887887cf0f9c46a40a5912a0292056d1c907b90296056818f1b1a02b40c786b1014a167487c83fb015a02940c787bb266e443c004813121b639fc1f543fb814a02b48e0818f014a167405681311b460f5c64b8ac885e70a6c65440ad831e029417980ad17ca02c42ce81c5062a2edc55d8c5a85e702b437042978d3230b2096c12d0a31069e2e0927b0d9502b60c780a5015a02c40d38d5f146a167405881c50afa449a0d3c59d016245640e290a51932443c44481a705e6079414b9185132e0f7a179cc15181e11bc7ed40ad831e3a7405682f3015a3c1a179c4ff102244bc15a429783d60f5c17982fb0c9102b60c780a50bf64de4874854508820fec27f88110fc645ec8978297015a3314678928f143d13fe36686bb0e722862220c0b1176e19c457643fb831e02949bc85451c961b3440887e321d222242ce85fb052e02b4554888710d2358c591864f0802079433f84ff10690a5e9bc910f22b2) (ReplayFast.packedGroup 6 0x27144828ddb13cd05fe1858929122224744a8893d12ca086c21a8249204105de0bb860d11ba19fa0bbc18d0cfd05be2b18dcb0b7503b60fe80ed04ce094a0b1c51b1c0d04e651c89d9151d02ae09786c5027204bc6d381630bf6003c05580e880b30164029909682c704bc007853082734cdc8ac816f0272058c2cd85fb1a6e04bc007817707ce1eec0bf80091096464411d840f05a60dac816417fa37e39fc86d41778d6200c4896825b02ee27fc8a186690c5105de007859b0012212c25391b9030608548de840e82df058c2cd86b10bf61a8c3558c2f1a6e04bc452825b02de1fdc0fd416f985e166c69b88a50d461ac4425917f055208547cd823882c71b3c422414b82fe1dfa08bc6af2209043630e8cd2806b006c01a40c187ee068460d40af914a143a04dc89900d1019e993896e801f0004007849711e9010e06986170bb9003e000800f0136058c357822b07120f741ea83e306260c3491d85c706aa010c0d483af086239740e7818305920d741468bf100ce40b4145873b06f2486472c40438712003c0b1809b07ba0f54357822b2476473406080af0bd21b141f18313022e3a044ad8555055e07fc0828db30466063416482c30416010c0a583790066110c3148f1302be05dc10940438bd21abc0b7939b1e1604345a2931b06ba104414892bb0085082e336929e83ff1b14305923511ba2ac49c7909702de0de430940af87c60c4c91d8595015e0fec81840c19d0218c204dc0c1013507861df8008839f02c41bb41c185aa3e9416a8d1d1e21068e2f9883708a62a420bccd1304be4c340678f5282c7003c1c48e8117c902be00e8233083e02bc7cb9096829f1b1c45e82fd0065045e1ee83e307aa25ea082c5ef045a183204dc09b17dd01e636386e080b716f403440418b2615847c988a50832142a007c07907121554082800f02c601a403c811700220e244ad922b0c56462c22681a302ae0aac02d845d23da06346888179029e010445790310ba2083202dc1c107222a5c544805b123d07064f4890700b627420b1c38900f2041408b862b0022082a0a3c59502631abc87c411782ee003a082c00f0182026a02dd241080a223a007c1c10d5e01e41c4800f07c60f74095923707a6357c02d8011240639bc2e2405b8b5a16cc2bc80f701c9003e03c83890aaa01e40e0800f0bd21abc1c4862b12b604c48f681e100b61b546d983dd23162adc0c6922b018a1fbc0b7405b80f2070400783890c56256c09891ed03c2480c43092370b8e0d542ed85d70a8a17140b1805b24564e6c0af8f970892160c5b582f7004a0af4503831b039e039c0fb885f0e76041490c8753028e0e545309155022e25ba0b1cca11c5a058c7de405b8c5621842e281ff246e05bc47f805b23161124109ce79082625ba02dc6d1246e17a436286af00b63e5c15483dd042a0dd467541e18c560e2491b938f11ba05e42a28401140e3c045309155165a25bc10d8ffc82630e2403c81c1001e18ac4ad91ed026236cc1209122826318ac901859510c217a43578417083e11240f0911d026107863628d1f239e3bfc0858c4b224d04c6362817902de0dfc1bc86d918ea18a2007c07907121554318838900f207048f682130622256c1078b9f115e48dc007922b271e4e6c2fc83dd0c1a3e5c22683bf0cfa48547cf815b02be131c70a85a1169e24f45408afb02622d4a007c631071201e40e0825d23da084c188895b041e2e7c45780b9246e09a42c591cd04da052488c8881001e007c7cb844d0cfa3e7c0f08271075225444a48549127909c641b8949127a49844a2426da46e0c444ad820f173e162c1ee86d5115e1abc0bc816f0ba2052c1bd8375102609b47cf820c84db1abc2fa8546841f4c34107825e84d3175c65285db071247b44ad80b9246e22bc25e84c50b5e003c8e68268801f05240b18881001e4854306426986221abc1348faf04be40b436c4269982e0e243058d0103c209c449e89451c5e37e20f0c97d120a27f450081e107f225045c441b98bd63ebc8d7860d005e06e2109c1c10c6201e41c4820b8b2a43a4109927504ba032c10580dd097a053c457425d871218c406680d10ef1084e87486af2246449c20b84bd18be4412105c59525fa4ba41e984ec83ff35641f141e1920a025c4e741c180f20e242aa862f0d8a03041c48aa114aa27e410d9237163e18cc1c98be906a20f8c1ee82ff077e3bb20d3c55b1a65046654c891d14222a1c53b8aa9154e18fa08bc21b1dcd01e603c81170dba04620abc9c707222a0a08cc9bf072229fa08bcb6b00f301e41b786dd00f1026e4fd8391154501e63fc8be509d618ac5f284eb0022281c03c8119022e0e2427086c70d5e1b440a991650136206491c831d1e16055c7238a61043625bc9648baf023e0d14794876f1002075c6e882790575055e36386d109c2054c40c832f0136459411483971efe3d0c2418481242222bc47883d30d3201ec1ed411989d62f943158a0717ca13ac08c8aeb00221abc03c8a610436055c2c78d7312de2f245d7900b1659055e5e48b8717ea2ebc202867508b5046699b8078822f1b44358858d088101e63fc8389140e2f94275801100f207fc1098117023217ac31585f502ae3ebc7cb93230381055e2fa82291f5e3f1208bca0717ca13ac0ff821300220e240a9862b02ae069c0f0918b0c16))))) (q (q (q (ReplayFast.packedGroup 6 0x467441e80fb019a0f7c3bc879702ce01ec961806902ff07044b7414ba47601fe2f5814b0c1a05fc03f929e82ff18ac0c485eb0d9e1abc33e817f08fe08a45e083df06d23a020bfc5eb029619f433280110c5606240c28f8f0d8e183410180010d9e1abc0ce93450d5a05fc1b483e2833b17ac306898525ca3dcc0fe4189921a17ac31b90d903110666972918b090906262f5814b0c1a18ac1018001130a0f5c0888c1725ca19941918808829708242f5860b121a18dc0ed862b06b626147d7814b05b216d42d9830f01ca0b4402991af07e20d9c1eb8bb6830f07ac8b0413997ea279c21a89c481131abc81c40238112008c368858f1a5e283c11c40f78c1618ac25580510a85008e2c78a0f0045028e9db89fb14ae086c55140238b1e008c05180f70da234bc010847911ee04846b940f78b1e129c0118089014604e406580f70cfe04f430f92750da21b646848d571a82308c69382b124d5028e2c7847d08e625dc9b3864d0c9606740cd86a710121604051825c827b129c3cd80ca827306648bf81218d2e0eea011c6d10f76163c697818908fa022414c86d90d2e306c00e802d053e3d7c6688023027a022c23a86e508f219ec1bf83c7115e0f8c9bc83890a8a05b40c3843304be0484259813886ff1a5c66883b71166304c34b8c1b003a00b409e86e50cf619f421484ab24ea0f1c0c3825f0242093a14cc6d10afa1b643598020831306242c78d728313309c34a8c53156a02241d8858f019603dc1ef40898b1e022414c8e7b062a062416882cb015232e433f41898532163c36886d9206239c40448189058e309a0c4c3150d2e062416683b50152124214cc0890b1e1b442be847506fe1b6434b831519a20edc1dd88b301520a621bfc08908f211d42be808d005a006c19a89f119a20eec459830f01520b442c786d1206239c448440898b1e02241bf858f0da23dec2c0437f8c5a39c40104299859a0b44255829916b90dee2bf865486f30efc95043778bd646741168233131e120c0194375873a15521b7c951086a24f21b5c4cd10dd071e2ce80b1038e215a1afc5950b2e12da1abca9d13ea0e2c57143518bb62f92194c4c525d90c9e3ca8e230ebd0c6e07f851d0b56148a189c2b70df90bce60c82f2861b2e3c94740a5801e029426e41c7838e0a048dd4201801208048cb8a47001e103a182c6d5060a0c3430582c709550c36350860d171601ba182c6a1060a183416588dd00dd0c1636a860b0eaa12aa0e6c1cd06b90bf617e860b1be90bf617e859d0d5e02c464c8e85021204b4557860d10a21b6217ec08d10950be689f87690f9a493c56986ff15d10bde0c18436833b067429242e98606319c10d889a85b7180c16ac741118d0b4e14086fb0ae10b0e2cb807d1fa64e0a15dd2591abd0aae35f8af28553187c17c8d00852324a408f8ace85170e44533427987160e3c54a427793ce0e344c34273901a021c33842718aca16ea136c7131421097e12f932c84d33f4c11b425f84be477c5898a1084cf3e9c1ef425f93f2477c52a4121831e2c4c090418799ea301c67681871e61097661391272279096e00f806f02071b4c0c1911901a2466408142558e1a01a2129c5eb205e0a747cb87dd22721f02120c31f04920b6c633423b9022085c69d421584362e5a108cdb71b7a099c6dc415782ae07fe0348b6a82af055c008862b0d5e005c6b982110b1607fc0a183c72195084630580110c561abc1168179045607fc6e1811082af085c0088b6b02ae2ce449f82110ede075c5db8a31012e4a84160421195064a3c57e417f976e050e088865f09164c0c242839d01a217ac04680e10a6a038c00886cf001e1abc787837d20c6370c66582a5264a01a47cb8faf0d8e22046008a070092050a088c0110c5631ac046820b02fe085c305860904222edc8c58c730916121407180d101c2052429a82812586332c02a83b7063a044410a8a311dfa1c7c254835712e60e44504421598d608540ab893f04760bfc0cb423b9672025c12a8a82842b225477e4111909a0044088823b042a12a211dc1c1127d08561c4871f1c2a104c2a281650d9a0af4408835f22f623ec8f8891482230444209891282232854516890b022225d2109c67d05864a7a108c21101a212145db865e842305fc304860b042e082c008862b18d602340a491570422462c245848501c6038425f853505024b0c6658055076e0c741ee83890cfe0bfc10981c10e3e24a44b282491209084e5178a81166e24f404b8254842300447cf81e7062a191433f417f80220a347cb8d9101a22ac403e828d1f2e00446c880d11102076c2f586cf00d2082c31586af0426052c1088faf07de4c8c635817f0a02426428385090d9214ec9998a07155a2dac11d8af282ff36440688ab118d6085426c817e842b208410a423b87160c1210ac21506160b8a10ac1c11209084e1468f97002236440688ab111020fbc99186cf041618ac6358c8b00ae10841db86ab0d3e01a431590310b3e42440bf420b802218ac63586af0f8a418c0ff828d0bd63e5c6c8932307de076c07180e10416068432a914b04b21b24757854083ff18240ff820b005e06840d280cd22ae08343e58020841b4ebc14e867d0599082e24584850d0a19ca0ffd18b156e469c24241fd846608b401941fb91760ef20e7c58b0afa175a0bfc17f13fa) (q (ReplayFast.packedGroup 6 0x48d49488140818701c433e80f700a64b6c86f4071823218ac00980f700a6175c33f817700e2050c84280c3021e4392061c0ef01864022077c2e5119643845ad828c818703bc02f85c721be0a342458d4d16b61c2401780e11dca3b0c07a92a9035a3f32038c0f91c92014c07b803d0a2e0fcc08c862b0cfe05dc07c801300e23ac4843860b04d64152038c0f70c56014c01e90e717ea171c087851707e601c4061865b17f1030e02f80850cf64a7406187150e2216a445a865c81e303c46fd80f31c6903c607880ef1fe5043e35781d303b2077c0ee8fa31ffe3d9c087846f1cc6418a01ec14b0286017c07b80690c16004c33d8d5f21ca06640c5867f1fea0aa401e90d3215241fc802808504de0b5c0e98f0923523b6c1578c72807b3fd40c5803d210a42b486f900904de0b5c04281d321a9066607b80690c56014c33e8b5b1a22066446590848333402400990e503a640240a1805f0b8e052c07b80690e12014c5ad8ec5002605fc74d83590e6e09420bfc18b21c9052e07b806900a64b6c2458031003e061a0a1c0f91c9104660098c0081f3014c31580f90292063495a40f9802617640b680f911ba0f8a07cc0130bb205a40b680f712b63ebc6af806900a6060c30686a900fa0f8c07c81190036446208cc0c1034a05fa009c0130232076c009933d15d904f6305834f03f904660f58bb68027076c09e819d023236a40f5867f07b243240078013213904660a1862b17ea04f402980f703b600443fa819d00021abc1ee838902320f7c6b9831122c207940d0814b005a480208cc5a1274604640e785e503322c4458b828f160506760ed8053267a18ac06f4143800218ac07b806903b606740298b59002202e40a48143037219fc06f933c83b70674290862b00a60f7c194867e839f2e045e98b2712d2296c04b81811d19067602980f724b20044064808b03ce021c00c8029000208dc03488c3114e237c42a8871107e209c431413d827a193c33f8019005203dc47a8069030f0004714417785d6083a09ec19d0a42014c3278001033a073c55686af03b610c418a831101ee04f400981e5030d004e3578d730b260c5418880f700a6004c0a591612556361a009c62b06320c5418880530d5e1b641ec85930ba20f3436491ff054e004c88c817700361aa4733413d827a2cb20edc64f01ee014c92c86d3001207ac4578011165a000457685b3027a2ab20e7c0f700a6496403481cf0e12063410041cf862a18ac0dcc0f700d20004357843106320c440c687090c1640c42c985d124564bcc034918b25d6174470a859324562adc07281a10b6624fc8538836833b193c33f4199940e2f644b78a6125920604712413d86422e1c5fc8bc917b225bc73b8a6081ef0044874859500a61abc07b862b04561b6435083050c1a273409e4157852229c207bc59500a61abc36c830501ed052e1da83b9066a03d20a1c6d11f3e080209cc6b9258d04461829030818b0a3426382832662183203dc6bd1791015e2f6860c80a7051c0888053018a012c028814b130a050c07d88090b620662029c07b018a18ac2f59301089e0444034801d1efe2fd4306804d0022067433f805300ae261407d813925b2202209cc30b02722a420a5c0c5022208cc2f5860d0263014c1684111818a01ec36786af022244640988f5916b104c62ec816d07c5044600081310222031431585eb002220f40a581570c9a344c9618069138a2cdc5178a81127a025c10d82111d4609bc753414b82620314008883d0cfe044431585eb260226141e181851e16052c07d85d71012162c0f181db00d23ebc4e2893d1efe0c2a0a5c0fb101904c608886af0d9e10c403d8b5103fe085c118814b176e320c74083bf071204c40dc893f15fa2d1c4508a82837324f457d8a8124a22d4a098c0c50d5e1b3c64181ff0462085c218807b16a217ac98088cf03120c742e285d90a8a2d1c49f8ee71505044606285eb0262165c2c981110c1a06e412982d11ca20f7c8f69198837319fc4c2883d037203ec0c488088223031408881310cfe01ec2e8858b0b2e18ac2f59301089e26143058101004a3ac49a081d3039e20f407d81991011076e8c592c311f106662f59301000206240cc41cf818a18ac03d85eb2602113c305810104061c7c16b867b0b8e0abc0fb932b06110676482836f0281050e062867e8223176c062867f0b26162c2cb80c50c5601ec2f59301089e261470a93a90bb20e142128b590b8a07940f4880d022205c49c78e1482231c644028348818b0004088807b0bd61b3c35783150cbe18ac33e84f1033a4a7c00e801b074e48ec6b986f1018a050c1d6915a833b044400083150cbe17ac36786af033a320c8d7419d8cfa4a7c10992c280ff060417c407b80f601fc088c67d182d01fe03f81cf1d9101fe03d800100fe16cc16c407f8bd612146c8865f0426183203dc6af00fe398c00085eb260201ec088814b090a007c32f80b50419052e35786f0822318ac03d8c6b0bd64c040a586af00fe398c00080cf019a19fc8658645121a04442428d9104160efc38b802f0cbe18343c28e81063a2274106821707121e842af81711c2a04fc0ce8bf515022b0415588d6833b213456188d7150506261e883de80f7305c4c2807b21b220220c2c01b005e2adc8d7407b8d5e26142f5800100fe398c980887b0c9a) (ReplayFast.packedGroup 6 0x1b6c47541398dba2342092c12f11b503267eb8fb70c223f3a055cebf1df61844774408d811a027e007812e811b027c097808d027602ac06487f8811b02340db40ab813e1b745f280ab17bd03261118e610dba0c7c19086230339027e097923b013e2cec064812f001e1b743fc8b1d1776088c09c40c9825e02346d381b6813f0abc2fd812f01924b9c460809e819304bc007842d044644bc40891830115023600086dd13ee06a40c7808d17c2348c3f587450bc2003c15785fb153e08e496581b3096e2c7408f91c11d15023636e89f7043a06a40c7800f00a62c740468bdf1a321fac3a2928f00022a7a046c6dd00a62c744fb821d17ca06a40c7800f055e17ec69e828100022a7c11c8d7b1f6612dc200818122a22f2a045c00f0d9a438c340883a810f04bc127407983b22a7a036c3ed2255013e73482ca80874b341684027804e00fc02192810aba30347e184c1009e111403686d125f222ac9bc8f2280db4a0422286c709b21ac48988c1912122e6c11a404f981a4a0426086b12742112c36a8de8804f013c013855d22e2054c02186c709b21ac4618850b026a1b5461a82ed00da341464f404f804e4a042ae8153007e1f6c471907707da327c019804d02e1009e2ae815309b243cc3ef841d186a00fc02186c709b2141c29f842b07da13049758427004e1b4497c93791155009e26c86b1004e32d201fc043007e35c40a9855d1eb500fe2ae86d50d4221b418286d1008600fc00784d90d62142c8ec8009009e0164418836d088e10ac2ed88aa80b3341c207404f8daa4e82021c6a90086013c43680590f0a0cbc8b892810aba01e43158179173e15da03cc631088a22f4064839d0701013e8b8804e80b3010c1978058809f010c198832f065a0c94352803f0d8e136435890f30e9a0bcc02740598b32423c80a404386ea0164197833100864e540194059865e0cb402c803f807e0cbc198814f00f2023401983f5250101e603c86b1010e142487c4087829e00fc19783310d52193404580330c8e3f0c03c832d0d9e1b1c26c86b10f0a3dcc222815322e2303409288b7010e055469f8eca82ab1b1c1794087807e1aa4326808b029e0cbc19880330d8e01e41969171024a30347b984450f0a3f0c1cf913d010e01f20a7c13500f34cdc940803f0d52136403c88c5222e191c00f8706811319249cf864c80f300fc197833100f230d401993950e9901e601f86a915161d3401f832f06623f0c36782ad047900fe3678d7102a6157401f4027873a02240aa8079005e006c01680270d8e4bec2db84c10f590226198802d004e00bc272801b001e29a40b486af081e02240a742318d822f22114c207040a458c8a441d183a2257a109c249210d01de03b9270826304c421442118d7e0902107c22108160d0c3b787710e460b6a106c70715d9082e168804b101508262a48b2483ff121c4e041f786061c92062c249018907c6337863283d3429c4ad82b28183367c28786ab09be346c0fe80c10766081479b41db873a3a020ecd297163907462d18958817b02f4206827504de3c9a0e7c275062506e68088dff08b2401a0cec12f15c5066676f8ef308b237120c3c00f05162b5a043c0871a7240542494029863e46da00cc029003208da0bfc5df082a088441d417784420d1c30082d50ee1049e9a48068824b04d40938125117a10e2078c98501e100fe2f885d4807300e401f407b8d6e01ea0a5c39d22c9050e34887c50daa462413482c915de078c368911f047a04443678fba80db138c036414182ce34c2002c26f00090466064893a821f332400992a281f3004c00b40f797ba2b8a02dc05b17cd03d63058e5100f9016e31580f510fe2a7c5db83bf00b6085c008892312020c7c3b5836280b703d418a805b12bd03d654f8bdf10fe2edc1df8ae501ea3a2c0799307137e1da41248ecc81eb0c7c25d82170ed60d8c12489f681e70644745409592061224989409388ca06043978c25252e07443b787690ee21cb43e6924f0e6644042b78ae9036a1a1c26a84d7050e0a2404a80930c7612e423540e38bd64b9432f848501c6034407085c881e30ddc12940ef8716092483a40c5871641d4487826307c101163748950807f00fc0228dc0810b0f7c1ee82ff071209ea038cc2900d1014e91d812e807b0bc48cb82ca80271abc1158053023200f40088013000202140078070810b014c08c803d0022004c0008aa9134201c64b58aa9175606445b3401381ee00f408c862b002600040428071018601a410b80c515062a9454d8a9315121adc20286f6818b133c5b98ba7172a1adc2f284650d9a20448bd87f117fa190463d8ad080e3000400980f7007a01a410b81190c56021403880c3801e2252038c07115122a0c53c8a9b152606049174071899e2e9c1678b0c8027004c0384085823200444a5801101ee00f408c80850f861ca44a380c323ee2562042c085128e030e202893e810b4e74442403d807a18ac00982d903e101c62a285d8807b004c01e80850bb203dc315807100a6157c226844f0062007c0c380c4810b19fc038c01305b2043201ec01301ee014c01e84ad1a9a05fa01ec62b007a2fd408c80f9002603dc02980710cfa03c42ec80c3010a0fcc28b80ef020203cc75882470e3e043c0b2816b04de0b5c1248de31a8a375a079c62b05523ebc94840ef8c16))) (q (ReplayFast.packedGroup 6 0x39e007862481bf163426d918b156e071c33b8468818f1b7403c40b583360eda057c1d112a502760ee82568043008c6708020812b0c5c9af4093917e158a021d28f2731005e18a91ed002d00be7a98caf003a02d4021401795da18ac00b80930d5e0bd4740802f0c16025487c903101be25c413b4095805e182c03e80110c5603d4250879b176e1f048cc402f9d020c5400b862b005e0bd40088093197e004c3578105012a05b40b3818300fa031c25282330db202bc2cf40959d0203e418a80170c5600bc17a8d130022004c00080930cf61abc157809519a61c1c2618bb704b617b433c87970c1a0a7416383d71416072c2968133037219449a082d706121d843b292430e1606640f78773035a02747e44095862a19ec157871f1c2a0404031816526820b5c5db82bd0f2e22dc9cb8eb103160a2a02dc18300f900be17a81971e31005e009800100b6024c18a82af26260b340c1862b012a0044305802f22ae039c89e879b0fce195c00b867b02021c7c0128eb105ae018c0e9828b0b4a0242017c62b062a0b343578305195a1b6433f849f0fce037c0178b9d176d03c68008af2805f024c18a86af059a0c1433f862b0db2127c3f380df002200bc0d09313197e2edc09e82fb0e2d00be18a86af059a0c1433f8013012618ac36c849f0fce037c989860b0c12004404a8183005e03f41068bb705f60f5c9768335095a0eec83186550d5a1b2428a8017057a040438f802505ae0a32049cc4d0d5e1b445db83e90f4e0c5465f809326260b3474081e7046608b4304862b019a1e6c27380f10fce0f5c2418c5881273a041ce8bb715da0004626933700260a44315807d04fa060c35384e109d2183473e809285232bb465f8233045a139c315827d976e2aec35786d107d21e9c18a827d0b12065c32292ec84fb0ca40f580f107ad09560a488810c1908fe20c805683eb38540b58efc83c310b4963849480e748ec0f48072811745ec94b811b0b3a1e0c08b8963093a07840fa407384aa17a4039800f001a20448bd8291251e085c3068401047e0bf4315808b0f7e0a6436d827d14750a6610d8faa852301cc11f825505fa18ac04585e9001a20443df8291042e1834200829f04360a641cd429f943a286a14cc5e90522085c306840100e6022c357800d10221efc10d822b0f6d0a46315808b0dda0034408917b001e01cc3df823f04aa0bf4315833f0d161abc27984011b6612542ce800d102245ec007834702360ce4134425580e60034408917b001e09540348217251e18ac580425580e6003c006881122f601a410b928f047e022c3df80110db62c24587924116d108fe04580730672003440887bf22f6003c11f8069042e4a3c1c18255067e0d1c34582910db624cc0098e8a8523133c27984051259095657f84cf125d08fe0458073047e0954575854b04360444514425580e6022c11f862b04aa0a4436d89df043628ec088c59502210a4631582550116451a12ac5e9047e085c306841f080218ac12a8073001a20443df800f099e17a435784f3229a132437788330da22d1211fc08b00e60ce4007800d102245ec947862b068e1b6c499408b80e618ac2f48071001e0034408917b042e4a3c3c54073800210b400080131e0d00360068be5001a1b6c007895b06ea338c03986cc801b076c148808b0abe022c1488013073a4de498287ab096e003402593612302081c11f429181161b7446981db14a602346b382910a8a460c1ce80011866049a148c6dd001e076c529808d1ace1b3435b924481171b74007808b17761ae415986cc8117076c007829103d21b3435c8a450116000454b408b8446022a148c013177e1ae4366855116bd09a621881c3231209a2049cd1f1da902060408092851f0204193428d81021b9a001c0810005095e0408256802b020400a428b810231120f8d29f03e10a2631780130c610a1e24890e8841f102c1108241041e1a243458603216e13da141d24f0f9a06041698ae884f72b8c56b854d158109e61208a0684ef1b3c18285ca84a3101c30a4241800209441204263825e2b9a12ec12f1ded094e009842c848300040078a73018609020fbc21b03ed09461c7838b15590906007838b15e502b60a880ac8417060c1054085877e0212048cb55048227bc5ec82510d6a20448bd8091179a000454d8221251e014c58c409197b2090412886b5102245ec0488253042e00045fe8a9a84a702444f78bd90482094435a881122f600040348a9b18ce292c17e825c812309445ec824100022a6c1298069012209764ac84cf117e2e52048cbd900220242129c00115362b7c5ec824104a21ad4408917b042e4a3c91d8b1884a32f644f7800f071e2b7a127c06902533b8c094807084832f642ab85590aa22e545e58bb521421d743c291711536030c08d84010482063c88580271495091e32284a484832f340098090843b0fd41fe862883ff02944d141d98e4226420e3d18b156e07fa0d9cc8f068d067e18c83e0833b003c54389cf07162b120c3c18704f209da0c3c00f030e26620bcc597038a067c2bc41558162258a0a7cd1917ea34f43318281256619fa09cc11b038d0496543891d012e2842041c011123d02060a7800111e602040418125001e21d442c86dd11a2004c46d82211f66014c4494125824a004c09c88f2824b0494479414f91e6) (q (ReplayFast.packedGroup 6 0x182c8c585eb130a18ac00986270112038c96182a1009638542ae8d730d9216ec27d8eb104b2070405740258046030431580c3000217ac038918b08fe182c10b884d0022004c043810f0b32352428c90f30d92032c61c83eb0a8a1324366881122f61f3c01292c5048a117407686dd153e2ff449140ed812215c40bd8412804b004c2dd80910fce11747588471004a02bc0d585708197000c55b918b130a1b3c65484fd1c29030601180c30022044c0608599001603746ce40c18046030c0088013010e000408780690032462c30580ed012203042a2855903d22a7c61882350236081410383ff163a2de4466895f01022f82060c023018601a40608b5b228a0f7a060c00300460004043801301860044315884d00d2085c07681e11ae6182c55b918b0226052406583b9079e0302065c10f0342038422582b88183000404380230026030c008862b109a01a410b80ed03c23e7c305918b0032044c0a4860907721f641e8881d1afa032c060867d021e03ec77e84c70aba05ba07dc55d0899032e0018023018600440008069156e03b4089814918e618ac4818f9f1f22182c8c5801901f6032c3558207066e32a47b48d728227008c3158319256903ee34f80ca81db000c2c68d7301bd032e0d092f48187005c01140878002030a011c121010e04bc0878023032a243459f4023810e00040978119022603b413186bb071a09740118d79071a05d45594087810e044c8788113023204bc090800101f62cfc0ba8595012204bc87485a116b2032c22e8c05174504860899013010d046600181130b3a04b407d800104721b6408180a306c1044e07d8001014903ee09780fb1acd043600185971cba017c0aa910d01623a148689189047a425a07dc0fb025e3bdc0018e5d17d6165c4448315045610c47318bb70122046407e8ba5050e353417b8b7c81f7000c076812f021e04345738beb071a3bdc18a822b0122044c25b8b7d25b6085c23280fb26f6002422f919b0291044e001822b0122258402f910516421f140c0931b197a05b49bc410d800603b4097810f078643e42ca835f042e03ee573896117462df41c6855719a903b6000812f15450366203810e814f0f8c1ef83992332357c0f5811280d7000c4dc405f80063492026c9851f1e17ac26c85990a2232aa020d1d10bd60e740cf86370d3100d6119822d26f634d4020402b8816405c27b4007802e0362001c003038e19fc34640038006071c015800703060b42015d3650005001e0018183000600ac0b3816102da043c01a86d70d620724026805f00d6333c61e8d0d03620d4c003406b806a1abc359825e80bf071c6318c6d056e39aa026c10f00061abc34786b10d661a5452a8a3d04da10246428c770a9201343ce853f148500d601a810f00be00ac00181c70d5e05b46ad862f03064d94307861f18aa34340768d2a80bf154400340358056000c36b86b1021e05b40b38c850bb60652015c1c707c5000e346810f0006308c0158003021e308c22b8d8e8057071c33f8f411679000e611800302421a340e3867f1b42149c0864003821e000c67f86af0d62108c6c04003821e000c67f8d808007363c35786b10dae00ac34681c7000619fc01a936b1b2e00c41f284af00d6017c684406b8d5e1acc14d405f99ca071c6ab8265091e017c090868d0cf609d4781828f0df21c046bb874b0ece203417d846d060e1bd431a82a71a8100d667281c71aae048435786b107de20a4035873518a203ec6408d09101a06c443e8d7680071ac43578da1091e04840e385630a56355c65380031b2e0fbc414873518a2073c6844003838e355c346867f0a2a1abc35880350dae00ac22e84af094e066c30f80a71a4e072c00140a78242131434686d70d2a19ac2e080e50046029c4e04121824204fc653851503a236840b2815f1ad20cf4640413f83a21b5c3588da10bae158a090c13f0d1a071c33f86af02420934091c61d0c5d04860e8868d038e19fc32786af0d66048c10b823912120a6c8f38145030e36946c789e903a61a0c3578bbd0d662a540e386d70d2e1a545e18a751a5a1c3c588845d0502048479b8581059a068405887d283a71acc0c386af177e193c0e986b1096a07743598b91152e1b7418d820e83a71ac43598a9716ee04bc0068b91099e254c0e386951022205c3df87cf240a2f1460a836b012105160e3868d0cfe1acc35781230536479c6d2851d1b1d048e34681c70cfe1abc35981d303ce048c30f8d13028a0b2c0518d0f0a3a340a0f3c6af0c5e071c33f86af0cc6043c4fd86b103ce27842fb8a0083cf1ac44f18bff1405074e34681c70cfe066c30f812313d1074636b868f0d621a542a285d303a204fc29e8aea83a31b5c2a285d30d62329c0e88c81000e145457541d1838e05741f1412383a2048c603826f19d9048e13a812283a3071c6088cf504d6345a0e3c6af0d6618cc18a8239014634220dcc409021d066e357862e818b183c062419980e60a22087cb6b1992043c5af8b6b025e043c5b5819903b628c20ccc00d102200040078b5f225e2a0a087c10f16d506562ab8e8a827b140c2b141338d761adc5658295124a064455e41318dba204454f8d3b1639029605284ee820b0b2407440fd832a071207cca9f251e2c7207ac7350261031e08d80c681cf2cec216849501ce4b1c35c86dd129d) (ReplayFast.packedGroup 6 0x3440887cf0f7e165c029937921d215142d0856d001a20448bd80870042295c5d192cb02762a8a0a1c1030da20552097c127020700846b340538dba014a04fc1a70331014e01089f713f6004c7d54021813e04bc01080e900a6003440887e3042e036430240758c4e0242029c053020601d40a1818f80de21120a1c02102060d2c5828021151200840c784b704760032081c103025d04e60828be48207043c006881122f6008400080e9042e014c8b48251251e42c2010c075025e050c19c810f0346040c369832d0272064c0a48021109600ea0c9c1030da6064a09cd1c10207040c2c786d101d9040e0d18143025e003440887cf0f0645ec4078355091e01d404881a9027206ac08184d30bc2178c4b5818122ba2ba494a85710b4e077c16f83cb08da1ebc3c641ab835206ac0a1812f001a20448bd8075004e4a3c11089e8835704bc006881122f6050c0d4928f04421efc08780910496278a0d4c143025e003440881ab02363c6c11080750352009c4d581b10356046c09781a90286003440887e31ac610042f08f1b036e4b4436e8561163906c60a1812f001a20440d5811b1e3608840d189b2835704bc00688110286068c3f181b1044206ac0a181b1044206a40d183eb136617840a18221025e01d401389ab036f1a8c2648143067204bc006881122f6203c35c86f306761b740a48078836304bc006881103461f8c6788b28835710046b189b2835304bc00688110f7e043c048824b1619068e097800d1022050c0d1821706c9068e36780750bf6068c03e80ed093e21920d1c6cf032705245f241438002050c36781490859050e097800d102e01d455485131e0d023648f8a79247e2a5a03ac12f001a20448bd800f0bf602340298a2300ea028c9478a1280eb050c0c9808d14ba04bc00688110fc617ec97388c1042e01d43318c9314b10236000808d025e064c007800d102244bc0a187570fc617ec11c80a309de2aa41af8c930c0a2a9420084ab245a34f20c9c12f001a20443f185fb19e2085c97380a28287050c15a41798b0202420a1c12f001e0034408912f011a1efc3f186db15564b9c6ae8a05042e046c6918bf721ba2e141a5802b175904363c0809082071ae40c940fd8076043a058c405021d01be03780b103061b5436786d3212e46240e240b18daa1a9464680b10592050c0e240b18daa1b4436786d3020a06a48f683df174a465c07e88ab01620b1c6a6810306ba07341e483c108c6117c903927d00c6337c97141038daa47b47e98102820b165c6c68179021a068c2bd82dd0482008c1ce91ed0256041408941a382f2363408684230002068c31941798b2e40c462680fb0eaa05e20d1c1550586060c20841a1824e0e24007888683371dc43a08209021d06562a4810e821b07e40864185802e2f920bdc00d011505be111834682734a3c94b82170271000e0018268809f000c027416780061baa0b0c0030455057e0018e6e82ab000c218414d800632a20a4c0032209051600190f8827f000c1d04133800628da096c003100104a6001910c824f000c731412180062f0208cc0031731044e0018aee8217000c08540fb800635ca079c003226103b600186d881cf000c35640e3955a0c8459640cb800610c402e40c3883643cc0879153091a07d2060c003029a14dc19540b5804a228a045c02300d202d40948023016a00940438001021e01a436d8f0117ca45548f09159198e155c595860d0d9a022c40840b5804601a40128087000202d4093889926fa151408d884d0d9a20448bd86db1e0220ac57840b5804a021c00080af821e017624d872a804b021c0008023021e004c012801100771fe407981b68073163c0484007804618ac00080071f2e00940088217021e004c0ca808702661b34408917b0dba2a7c5fe80f31245001e0878023002600940ca80870c56004400081330d9a20443df84010072008c17380068073024402e8e8a800f008c012800100d2001c001802300d2261401280110026000400b80390b3e35cc0714039804618ac0348001004a005c8c5847f002600e42b1803b0006008c31580250d92004c2b180690002005c8c5847f002231cc9158217130a1b3c08786671c2a012c88c88012586033435587e706f6068c38b81fb01cd00ee08781f12586012c70a40398006008c31580690002009400b918b08fe004463986cf0026021c08784e10072200401d85390e3a3bf201dc003130a16e401d8c170ae643e201dc67d1f1900e628a80230c5601a40008025002e462c23f801118e648ac170810f00764b0c02580af0a5e14a405a867d007102d60118001010e043c034801700764b0c025862b231611fc77e8023182e1204034801700761a7c2f586370cfe332c18c88b907b202d2057d2c3009618ac8c5847f01073854087403b8006008c3f3810f002600940ca80870022000431581330d9a20448bd80690bd6005c8c5847f18e606149158217015e385401d81610a8215cc3e58d730346010c04140af80464a7c33e85150c5601a40008025002e462c23f801118e648ac170810f0a5e14a401c816d0077008c177929e807319ec38f810108e20af47588cdb05ae00e407f809d007610ba012c0230002043c06180110c5603042f580712316182c23f8025015e35f474b92c3040e02247928c6f0aba1b22057c00318e6)))) (q (q (ReplayFast.packedGroup 6 0xc400f829b16964e0c04a8e510cfe03ec1b940058042043c00b8147000a10240178e8a8043000400b802100b5001601785630a2a043c00b8147197e0c54157841101da163c0488063093e02a433f864f0c5e183c33591c50c3a187c33480e5006a040438f8189173e0544634800505ae0f7c9a09289057a119c6798df080c71044076858f00020c5400b82cd00fa0a6c33f84a5048e06f2024c67f0246020a017c1db266e00bc2c9937b028a03ec01a8bb704b6024418a867b055e478c5d2803d030627fc1e483c108be0b5c0318467240e0734145402fa66e02440c78315002e2edc33f82fb116e18bc331861d0cd200bc07d80ed2512096c8f18c5f029d00be45b80010b32082c02480cd07a200ba024c599021e055c0248eb10a061424471815902e1055e26c855d21f5053e0c185be8007000c458414780062fba071c00301c5050e00192d4824b000c0924141800609e209fc003029d04ee001819c8263000c329412f8006055a090c00303b10476001827a8233000c11840f7800603da022c0030089040e001835681fb000c13640f980062fd2074c0030e91037e00182dc8093000c02440d580064b22065c0032241031e00188ee816b000c48240af80062b3a053c003140d02960018854813f000c51e409b80062fea046c003170d022e0018b2c8113000c5e4408780062f9a042c003175d01e60018b0280e7000c510407180062ae2034c003142d019600189b480bb000c4b740538006273a026c0031421010e00189a2807f000c494403b8006278201ac00317f100960018af2802b000c530400d80062ab2003c5950289000e0068007000613440088be4800f00340038015002e18c2010c183031a012c96740078042000401280071545009600086db000e094c555402380261fe2003c0250002001c11c817b102245ec01140258002001c11c80e9096d003600a862e800f00543188013004a014c01a821b00060004043800702620032012d23b004a005491d8053006a086c36d808715e22fcc5fe831f04921dbc3b583630e9e021201ac2b5006a12dc10b800100760094043800d247620448bd80428077004c01a84b7042e000404380b5001a48ec0984035800617ac04382b500260094006923b102203548bd87cf006a01c42cc841b009a4b946a491351c6611742b58090806b0ad4000810f0026021c01d40238002021c0108aa302ea028c1a34015806a008c01a802100060054196832f1dee089c69e8663074e19fa00ac0350c66005401f80030d8a48ec1c9401580061b3c02e8149002a00fc01a802100d22cfa00ac001000617c4362806500d20052032c6cf01ce2ec48ce806525ed01a602e83c300050056001803f0be21b1436780e70992003400a881080cb467414e813e802b00d401087bf22f6183c001863500a6021c46c8ba316fa2c845df8aa309ea13cc190821f0d72047494784030e3608642f38014807f00fc02ec035020500fe001803f0be21b14367910701cd00fe01a80211ace000c2f881190d9e048436280e7007e1a1423d8105006a000c01084b7199a3bdc8e2819725ed00fe00080a5006b000c2f886cf130a000401a80731f1e1c1402e806900ca33740908119100607f404488252586012c01f4065806a01cc0018705130a000431586ab00ca22f4222855f2671019608780030d9e021c8ba80ca80bb000c0a38704807f157c04140358c562f9408780b50006000431586cf010e032a001c08700ba029c01f80790002093c10b8003001a20448bd8065006901e602e923b0006029c0c2808b007e01e402e800d102245ec00180a7010e0234063809a811b00fc053812f01bd01e6032808b00060174006881122f6029c043807900d2085c01a40798006024402e800d10221f3c8bd803f014e021c00588bf1ec6046c10b8079068e0232045c34b007d019691d805d800600945f2403f80062f9400080a70006021c00880fc806b1b7407c4003800200d4053805d1dc601941ba810f006a029c02e809f007e1654009808b221e0554001814123164b0c486855f087a0a5c1e28461244e44a42ab845f0c722eaa032c05d007e00d42ca81e900ca022c0aa80fb0006050411b888708c2462459140658332029a02ec035014e027c032403f806a04440534035806a162c05386d1206100d6053806900ba00fc01a810500cb00040538013010e02ba01fc0a70002024403482170026003440887f1007e01cc9df806515562aa46908aa480cb024400688110f9e45ec043928f0db62fdc8468b2b23ae440201fc0a700d2017410b80a7007e0034408917b0002004c04381050db63c048aa90f512d90176053801300ba0194310405d80ba165c05380691fa60aec09d80fb01da00241009199016d04ee2cb834d0f55019602980a7002601a4006881122f61d5c10b80870db623a491d8b2b25963b3c55582ff00c901760538069042e004c02e800d10221b6c9df82b511d21d5c4b68097057e0a041428c9b165501760538013010e043c00080b500b9027e04f80b4825f136c620841b0b1a021c28c80c281d3404c08140a7814e00844b0812f17460084087800101d22a8a097c95b020503a60438190814f00840978b210286008c0978103010e0084082813b01d213bc7ab83990696029c2458d4316fa1c246e9413b820604140a180910046) (q (ReplayFast.packedGroup 6 0x1dbc0eb8079006a3024415876f0e4619ec174891b01d6045c0a340798cf62f94003806f811a07dc6044003809a005c00486df0005006e00d8084809b00043698017009a247c5498f010ff2004c0048149007e2a240c590330f861c8c0eb87290bfa11940c4803480af18ac0a380a30372181201fc1230141005e02b8017007e0d2c11c405b9b0a02fc02d82e301b20dc201fc017028e00fc2cc938521e630ac200811b12b61fe402d80fb0c0a038c8da40698ff200c4464405b8ff22f941118059800a361201fc017028e45c401f87850e9a04dc09a805701760b8c6c287f9017e03642864057802e00bc319403f800210048b88017028e256c171803f1b0a1fe405f822306e100fe0178be4804f01a401f401780ae016c000802700ae1d7431590cb002e01643058d8501e2036c07c82490ff2086c81240598e9a015e02c80570c164e9202cc06f00b2157402b84d9047e18ac14b906680df157402b835080b3015c07d807880af009c284805900de183402b86a90bde01f41d28c9e80fb346c11a406f8b3604ec03e80f300de01642cd815d00aa041c28285090b3204ec36a84d9002e056c318815101064c842c284450a66030408f8241014901f602c807982ba009c0564059804e14147ad80790a1218342cc813b0b261b5426c86310d864d6c03e853d021605342c284470376034c02c40798a12183409d859b002e01e403780f3805a0ccc8a482051e6e4c8203cc5090c1a166c2cc8017042e04ec2c9811b00de08bc3fc8d85017e0b8c02180970ee21ccc0da8181011501be09b8e9680870d1c1a28241063e010a02dc75d17c901660b8813b00dd009e606928109820e741ba8027274a04ec0958170804f157402d8375181a4a04260917102964eb41ce81531ec6108420c8173004e4924284805901a601ba013c05b00021b1c01384d90d9e0b14079823680db42ec71e810f217d016e00080270472016c036813b0b361b1c26c814b19de058447f853d0212140c3a6405b80da1664013859b00b623b49a5874c80b701b42cd859305c601b42c98079028e016c11187f880f3009c6c2405b80da1664013813b00b60f1c00780790c0d016e0078181073a3eb202cc00f00b2016a036c14b1856009c9d2855d2502100403693790ff236140a3800f044635ec0454105875600d2040c0090102038206bc165002201ae0b28127028e053c06b806b020a48ec2b3904d024204bc0c88025063e060c22e91c501f205fc06d4183905e1f4406d876d00e1035e09392670ff101ae08281270ace48ec3178be50d8617c40358d3d238a198c09082f1043a186406b90d682cb049c5f2403380660a8c0ea864d02b312fc30c414f824e04146c2412f824e3a2a090c6d3029e03b2082c105000a2f9208fc19321850386080812301d9035e07080d101ae10ea034c069012e2b1a07ec031068103ae3108097011901e6039809700f102de0dc80ea80bb37540878f468037003408f805c8013256c00480b7023e006c8aa40b78002006c78040098012006c03340a182ae10f200dc95b0012000403b8241002600140a380a301fa08e400d93790846037c302903d0fd21fac1ce873d0e8a04bc643891f09322a2203bc1210169006e1208001000a004c11c80a32086157c2a280090002256c00280fd0026051c1ce812f003606e4042401b80ee18145499387152d00262cb85d7023600242cb81c312c604142cb818301da1b3c943914f22520f1422f86390069002608d89631abe00241f183df1112006c050880d22cd006e093811b12c604142cb81c31abe00241f183df0036052405b839d2331006e0f28013230e4a1c8a7930f26761fb433f40098b2e070c0f28889115e12f40ac86d3230e002400d83d9174a003c02c41598b2e070c0f28889115e056418c810512c6052405b801b024e05920c9d0c70ad23f02030c147044201840514191810e168c04441798026036a048c15f007207cc0488179005a4c520c7c0b11d15062e544801301b2051a0c4c147009a264c051813e821f1154087418588b2043a0bdc435021d05d62a9810e82e315942e041678aca122a0b2c565230905862b281a48123161c048415f88fa02420acc5af0121055e2d68090829f1644048413b8b1a0242091c58b0121040e270809082031b4404840ff801e07fa07ac24114e9039600781028153090410840a78482085204ec24104fd02562cc8d9c80fb1b0c9b74071848247c2037c5c30f261702031c1e304cd01860028f0080b7059c9d0404f951204ec415404980ba460c030403d9a164ec2018c321063e01c2010d1ad2066180c3e386890e61007e053808d001a083c0424005862a32fc002801f02922edc8f180a9050d007e5db8017005e037c002810502c2000418a867f05f6008406683e3003e4c4c1668051047a24241149272803f0c5433f864f002e007c0a34021862a19fc3278017005e037c0028105028e3d4c00fc28105261a0c01a4005862a00141f191ed07be00f400b802f00de04a4211815f0042043c33f937f009209cc317856302d60594331861d0a2a11c415e92db02021c7c75880ff26820b5c0c5809c800b00840178001002e051c18a800501be108c20880ed0b3e19fc024864f0c5e158c331861b09c200d45c9804e800b008418a8017003e0014024401f805e000418a801701ea) (ReplayFast.packedGroup 6 0x3e5c0b387f50011002e00080050c5e000c00980f9002e085c8c58019156e182c304844d00ea002c367800d238248ec07d80330d92012c04187f90006005c0c8807b0a8a13ec073831d02820cfc3b487c9011205ec28f400d8016000c00b862f000a004c305807504e20644000918b089a182455b821700220584972845d00361664620851909921aac2b587d10eda003400a86490cce025402880b3003e003c1ce806c803f033438b803123d2067a00ac62f000a18241018003002e00048c5844d0c16006410b801101f24b141028247074e198405580c900820054018804300e206bc05a401d8006005c0c8856b0fa21db4018807101b5006e0ac8619037e00da005c0030c5e0014009860b00ea00048c580110016059c6398009806a000c00b8271032200ec08a80be800f03ec079813a800b228c001c001000a3bc40014005800a10fc0014005800e000c06580050cf60524046915500ce302404582412476009407084cd01622392003c0070482302400140078006001419c867b000e02145f280670036188489f876f03ae01bc2ca8057011210f42d0925302ad001e001867b22aa001419c80030cf62f94033913f044a1dbc3918009000e044401a814700c233c2004c0030cf62f9400283390036031c033808d003e051c070808100fe00d2002c0030cf604e4001867b17ca302431080090b2e090410d8303068e1dbc0eb82c1011e0714031811280070074015800301ae008c1ce8031013600146c280db043601c43b787690e46075c9278029006a004409f81468053035c018808b014e0de40be40038056008c000809b000a000c08d839d02d648ac00e8d851d1600a406d934b017e00ec10d8e8f1d66083c2e781471f5e18ac13080f71d450076000802b0ff1000e000802b1b5a000c00e80298002026c0028023071200ac3fc8029007203ec07e87710e821da4927803105c63a2c6c280db043600f427a84f91dce1a1c20081b9028e01e43158035005a03e432c808b0cb6029c1d58025060233cc054403d8056460a014c09b000200ac3fc8e8b000a03c4050807c803b0e740114003800600f4000809b000a00ac01183890ff200ec00e8e6b008e356463983df077e0f3408c80f10052090c05e80da800700040158dad01360014001801d8056026c0028d851d1602fc01d8e6b11da356405d80b918e6007406782a50162362201ec02b000236b201dcd8505c6025c05f402b8056026c0098001000a08e40518009007631940aa403b8056008c0b587aa8057026c0098001000a008c11c80a3001200ac798816b26f100ae04d80130002001401182390146051c004838901be108c797934b1d5604c4092817701d1008e000809b000a00ac0118238805b00d43b7872d01aa18f2011c02d01360014011800300be004c91d80f1018a18ac07c402d8056000404d8005005a48ac0098023042e01343b48d851d16036c6cd82e3048200ec972803d163a01740af883d013202fa01ec09b00260004002802d004600ac10b804d01b648ac7458d9b048200ec31585eb040603e40778c7105c636143b4918b009e022404580250d8e01740a9837d0d3a04cc09680490ec6200c01f403b8746035479c402d8056000404d8005002208e2011c09b0002008c04d80010056001411c402b800200ec3fc803b0056026c002802d04363612016c02b048233ec01e8129013600f401d802b048200040028e8b05c6366c796802d1d52014c7ee81ad1f5a1d4482385cd010d014e00180fb007206441389046805b49d406e91cf1a72304c0b1802d1cd900f601d802b0482000404d8005007a361474580bf05c6366c04b8574807b026c008809b007602fc74580d7005609040028147041e102c08d83e307ba40f418c81ed007900ee01d802b00a6000400640538002026c00980610026051c00480b6807700ac000809b002601841208009000a051c549809f02de1dbc391803b1a4600d201dc013028e001404f8009048205bc3b7872303ae04fa015c09b005605e406d809b000a0004051814700be000c032803b132600240dc88828057017c01d8001013600142a2805301b6002401540538026050a015c993000601941908147014600ac029937901b5017e00089930136001401d89e901b6004c00480a300d6065402f406b802600144bf859707c601ac0d0814505fe0194186803480bf132c4c980b509ea3b9c3e3831f0e8a03fc1a3405da49e13340c082830209015e004819b252d01262f58048809f06cc941807304360192026c04d001e090403b8042809b4a3c9c883468093040c048403f80ba3d12010c0050c61000e06b804900be000c0248013028e052c0268339002e002401f8021158e2dcc02784cd0ede1da4391935900ae03e2010c0090026051c00b8021013e083c4bf40218012051c00b8223013a0c7c057840b004102760a382230012005c042802b88160d148d687710e8200aa024c0171d1602740268017029603c418f8d8501b602fc10d818f0091027602680170da6052c00180f101da00e404e807d109202860ba814111cd01f619c895f1d160394266882b11ce23943b7874f00f9027619c801a80fb06e45138175028606140a3821b013a18ac07b40038006026a03cc03902be128a001d23b009a1b4c001801500f2090460440798cf600940338be51056))) (q (ReplayFast.packedGroup 4 0x2431580a3028e470406d824100d100260008009000600bc00580d70b3605140518035028e016467887eb0e86035415f808f21b5002e00481470002000c017805a801318ac00240078006005c0444005804218bc0008003002e001400980090016462c22680db0482001c283816b02d201b2003c0010c5e00140098003001600640048011001a3a5c003820500aa2adc5578017231611340078255031a033c06680d11e6a19fc63c8679021a006c3d2400f8c16020a006c00b000218bc0018017231611342cc841b0a32020c31780030836002c00080190012166428c8ab7002e462c22680f909fa00340bd8451029a1b2400780c2801b00040018017030e030a005c62f000a004c00180170016024c9a4400b800a18bc0018011002e08fc2268009002603e49a5808902f600046c280db0ff2086c01d8eac8013000c0048101027603b2004c00b0c5e000c004800d1e3a1832006c0090006005c3178005002609c40c8800b047e113444c801101f223b406d8241001a0e7407c8003002e432c00a8ef91d7e092408e40158006005c022802702f6084a004c003002e18bc002801304e20644005823f089a226400880f9001223b409e80db048200340b6846301d90036001801721823b640bd80448013000c31780050026002c11f88990022) (q (ReplayFast.packedGroup 1 0x18ac8e080070d8a0e4c01a814701b61fe407a808a800f01640028003001200048e0800b006a471422e815f000e134c00e87f88017000c0178001000a) (ReplayFast.packedGroup 0 0x6256c5f280050002000c00b802f0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39298 : (runProg 6 (evenMask 217) (s39298,get4 s39298 0) p39298).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3077 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h40 h63 h64 h76 h80 h84 h94 h96 h100 h104 h116 h118 h124 h127
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u32 := (R u96 Z1606 96)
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
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s39298 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3824,(R (R (R Z7456 u40 40) u80 80) u104 104),(R u1 Z4 1)⟩,⟨(R u1 Z823 1),(R (R Z5188 u84 84) u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1712,Z5964,Z1712,Z1712⟩,⟨(R (R Z2584 u52 52) u58 58),Z6793,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4340,Z7606,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1023,(R (R Z5361 u100 100) u124 124),Z1023,Z1023⟩,⟨Z1911,(R (R Z6150 u40 40) u104 104),Z1911,Z1911⟩,⟨(R u57 Z2939 57),Z6923,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4914 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1194,Z5539,Z1194,Z1194⟩,⟨Z2171,Z6372,Z2171,Z2171⟩,⟨Z3357,(R Z7053 u80 80),Z3357,Z3357⟩⟩,⟨⟨Z609,(R (R Z5076 u84 84) u100 100),Z609,Z609⟩,⟨Z1390,(R Z5748 u124 124),Z1390,Z1390⟩,⟨Z2342,(R (R Z6610 u40 40) u104 104),Z2342,Z2342⟩,⟨Z3589,Z7249,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3875,Z7494,(R u65 Z25 65)⟩,⟨Z879,(R Z5233 u124 124),Z879,Z879⟩,⟨Z1758,Z6008,Z1758,Z1758⟩,⟨(R u116 Z2647 116),Z6814,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨Z284,(R (R (R Z4510 u63 63) u100 100) u127 127),Z7693,Z284⟩,⟨Z1064,(R Z5406 u124 124),Z1064,Z1064⟩,⟨Z1968,Z6204,Z1968,Z1968⟩,⟨(R u121 Z2958 121),(R Z6942 u80 80),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z460,Z4955,Z460,Z460⟩,⟨(R u57 Z1242 57),(R (R Z5576 u63 63) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2213,Z6420,Z2213,Z2213⟩,⟨Z3427,(R Z7075 u80 80),Z3427,Z3427⟩⟩,⟨⟨Z647,(R Z5098 u84 84),Z647,Z647⟩,⟨Z1447,(R Z5777 u124 124),Z1447,Z1447⟩,⟨Z2401,(R (R Z6674 u40 40) u104 104),Z2401,Z2401⟩,⟨Z3645,(R Z7299 u80 80),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4118 u63 63) u127 127),Z7525,(R u1 Z41 1)⟩,⟨(R Z916 u84 84),Z5282,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1802,Z6052,Z1802,Z1802⟩,⟨(R (R Z2744 u54 54) u61 61),Z6847,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z314 7),Z4636,Z7751,(R u7 Z314 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5452 u100 100) u124 124),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u71 Z2021 71),Z6264,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3034 57),Z6974,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z514 u12 12),Z5007,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5668 u100 100),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2240,(R (R Z6474 u40 40) u104 104),Z2240,Z2240⟩,⟨Z3489,Z7120,Z3489,Z3489⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R (R Z5132 u84 84) u100 100),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1564,(R (R Z5810 u63 63) u127 127),Z1564,Z1564⟩,⟨(R Z2451 u127 127),Z6723,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3710,(R (R Z7357 u40 40) u104 104),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4246 u124 124),Z7568,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z967 u84 84),(R (R (R Z5312 u63 63) u124 124) u127 127),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1876,(R Z6112 u80 80),Z1876,Z1876⟩,⟨(R Z2851 u63 63),Z6889,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4717 u63 63) u127 127),Z7822,(R u71 Z331 71)⟩,⟨(R u7 Z1145 7),Z5489,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2121 121),(R Z6324 u80 80),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u64 (R (R Z3289 u32 32) u63 63) 64),Z7015,(R u64 (R (R Z3289 u32 32) u63 63) 64),(R u64 (R (R Z3289 u32 32) u63 63) 64)⟩⟩,⟨⟨(R u76 Z580 76),(R (R Z5046 u63 63) u127 127),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1359,(R Z5698 u100 100),Z1359,Z1359⟩,⟨(R u76 Z2281 76),Z6532,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3546,Z7175,Z3546,Z3546⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5155 u84 84) u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R Z5849 u63 63) u127 127),(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R u96 (R Z1657 u80 80) 96) u128 128)⟩,⟨(R u57 Z2512 57),Z6752,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3775,(R (R (R Z7406 u40 40) u80 80) u104 104),Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3837,(R (R (R Z7469 u40 40) u80 80) u104 104),(R u1 Z11 1)⟩,⟨(R u65 Z847 65),Z5193,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1726,Z5976,Z1726,Z1726⟩,⟨(R u116 Z2590 116),Z6798,(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4364 u124 124),(R (R Z7623 u40 40) u104 104),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1041,(R (R Z5372 u63 63) u127 127),Z1041,Z1041⟩,⟨Z1921,Z6160,Z1921,Z1921⟩,⟨(R u57 Z2946 57),(R (R Z6927 u40 40) u104 104),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4921,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1206 u32 32),Z5548,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2180,(R (R Z6382 u40 40) u104 104),Z2180,Z2180⟩,⟨Z3376,Z7058,Z3376,Z3376⟩⟩,⟨⟨Z621,(R Z5080 u84 84),Z621,Z621⟩,⟨Z1394,Z5754,Z1394,Z1394⟩,⟨Z2347,Z6626,Z2347,Z2347⟩,⟨Z3595,(R (R Z7267 u40 40) u104 104),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4056,Z7498,(R u65 Z29 65)⟩,⟨Z890,(R Z5249 u100 100),Z890,Z890⟩,⟨(R Z1762 u100 100),Z6016,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2665,Z6820,Z2665,Z2665⟩⟩,⟨⟨Z289,(R (R Z4550 u63 63) u127 127),Z7705,Z289⟩,⟨Z1073,(R (R Z5414 u63 63) u127 127),Z1073,Z1073⟩,⟨(R Z1975 u118 118),(R (R Z6216 u40 40) u104 104),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z2962 121),Z6949,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z473,(R Z4964 u124 124),Z473,Z473⟩,⟨(R u121 Z1270 121),(R (R Z5583 u63 63) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2221,(R (R Z6432 u40 40) u104 104),Z2221,Z2221⟩,⟨Z3443,Z7083,Z3443,Z3443⟩⟩,⟨⟨Z652,(R Z5105 u84 84),Z652,Z652⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5784 u124 124),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2425 u63 63),(R (R Z6688 u40 40) u104 104),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3653,(R Z7304 u80 80),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4154 u84 84),Z7530,(R u65 Z63 65)⟩,⟨Z926,(R Z5290 u124 124),Z926,Z926⟩,⟨(R Z1813 u100 100),Z6068,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2767 u118 118),(R (R Z6864 u40 40) u104 104),(R Z2767 u118 118),(R Z2767 u118 118)⟩⟩,⟨⟨(R u71 Z318 71),Z4660,(R (R Z7762 u40 40) u104 104),(R u71 Z318 71)⟩,⟨Z1114,Z5466,Z1114,Z1114⟩,⟨Z2083,Z6280,Z2083,Z2083⟩,⟨(R (R Z3069 u124 124) u127 127),Z6978,(R (R Z3069 u124 124) u127 127),(R (R Z3069 u124 124) u127 127)⟩⟩,⟨⟨Z519,(R Z5019 u124 124),Z519,Z519⟩,⟨Z1322,(R Z5673 u100 100),Z1322,Z1322⟩,⟨Z2244,Z6484,Z2244,Z2244⟩,⟨Z3503,(R (R Z7132 u40 40) u104 104),Z3503,Z3503⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R Z5138 u84 84),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R (R Z1577 u32 32) u63 63),(R (R (R Z5816 u63 63) u124 124) u127 127),(R (R Z1577 u32 32) u63 63),(R (R Z1577 u32 32) u63 63)⟩,⟨(R u64 Z2460 64),Z6732,(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3716,(R (R Z7372 u40 40) u104 104),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4252 u63 63) u127 127),Z7578,(R u71 (R u65 Z125 65) 71)⟩,⟨Z972,Z5320,Z972,Z972⟩,⟨Z1888,Z6120,Z1888,Z1888⟩,⟨Z2857,Z6894,Z2857,Z2857⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4726 u63 63) u127 127),Z7827,(R u7 Z335 7)⟩,⟨(R u71 Z1158 71),Z5499,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2128 121),(R Z6340 u80 80),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3320,Z7019,Z3320,Z3320⟩⟩,⟨⟨(R u76 Z587 76),(R Z5052 u124 124),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1368,(R (R (R Z5706 u63 63) u100 100) u127 127),Z1368,Z1368⟩,⟨Z2310,(R (R Z6550 u40 40) u104 104),Z2310,Z2310⟩,⟨Z3563,(R (R (R Z7197 u40 40) u80 80) u104 104),Z3563,Z3563⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5164 u63 63) u84 84) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1666 1),(R Z5858 u124 124),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2535 121),Z6763,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3782,(R (R (R Z7418 u40 40) u80 80) u104 104),Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3859,(R (R (R Z7479 u40 40) u80 80) u104 104),(R u1 Z16 1)⟩,⟨(R u65 Z854 65),(R Z5206 u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1735,Z5986,Z1735,Z1735⟩,⟨Z2632,Z6802,Z2632,Z2632⟩⟩,⟨⟨Z259,(R Z4414 u124 124),Z7646,Z259⟩,⟨Z1049,(R Z5380 u124 124),Z1049,Z1049⟩,⟨Z1931,Z6178,Z1931,Z1931⟩,⟨(R u121 Z2950 121),(R Z6933 u80 80),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4935 u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 Z1217 96),(R Z5557 u124 124),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2187,Z6392,Z2187,Z2187⟩,⟨Z3385,(R (R Z7063 u40 40) u104 104),Z3385,Z3385⟩⟩,⟨⟨Z628,(R (R Z5086 u84 84) u124 124),Z628,Z628⟩,⟨Z1409,(R (R Z5760 u63 63) u127 127),Z1409,Z1409⟩,⟨(R u126 Z2384 126),(R (R Z6636 u40 40) u104 104),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3610,(R (R Z7283 u40 40) u104 104),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4076 u100 100),Z7503,(R u65 Z33 65)⟩,⟨Z908,(R (R (R Z5257 u63 63) u100 100) u127 127),Z908,Z908⟩,⟨Z1767,Z6032,Z1767,Z1767⟩,⟨(R (R u116 (R (R Z2717 u84 84) u100 100) 116) u124 124),Z6828,(R (R u116 (R (R Z2717 u84 84) u100 100) 116) u124 124),(R (R u116 (R (R Z2717 u84 84) u100 100) 116) u124 124)⟩⟩,⟨⟨Z293,(R Z4584 u124 124),Z7717,Z293⟩,⟨Z1077,Z5423,Z1077,Z1077⟩,⟨(R u7 Z1992 7),(R Z6236 u80 80),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z6954 u40 40) u104 104),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u76 Z479 76),Z4971,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u121 Z1277 121),(R Z5654 u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2230,Z6448,Z2230,Z2230⟩,⟨Z3455,(R (R Z7090 u40 40) u104 104),Z3455,Z3455⟩⟩,⟨⟨Z663,(R Z5110 u84 84),Z663,Z663⟩,⟨Z1487,Z5792,Z1487,Z1487⟩,⟨Z2431,Z6713,Z2431,Z2431⟩,⟨Z3666,Z7317,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4171 u84 84),Z7542,(R u65 Z67 65)⟩,⟨Z938,(R Z5296 u124 124),Z938,Z938⟩,⟨Z1817,(R (R Z6082 u40 40) u104 104),Z1817,Z1817⟩,⟨Z2826,(R (R Z6874 u40 40) u104 104),Z2826,Z2826⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4671 u63 63) u127 127),Z7778,(R u71 Z322 71)⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R Z5472 u63 63) u127 127),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u57 Z2093 57),(R Z6296 u80 80),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6993,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u76 Z526 76),(R Z5027 u124 124),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R Z1339 u94 94),(R (R (R Z5679 u63 63) u100 100) u127 127),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2250,Z6504,Z2250,Z2250⟩,⟨Z3517,(R (R Z7153 u40 40) u104 104),Z3517,Z3517⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5147 u63 63) u84 84) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u96 Z1582 96),(R (R Z5831 u63 63) u127 127),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2481,Z6736,Z2481,Z2481⟩,⟨Z3737,(R (R Z7383 u40 40) u104 104),Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z160,(R Z4308 u124 124),Z7589,Z160⟩,⟨Z978,(R Z5325 u124 124),Z978,Z978⟩,⟨Z1897,Z6132,Z1897,Z1897⟩,⟨(R Z2872 u127 127),Z6901,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4730 u63 63) u124 124) u127 127),(R (R Z7843 u40 40) u104 104),(R u7 Z340 7)⟩,⟨(R u71 Z1167 71),(R (R Z5507 u63 63) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2151,Z6354,Z2151,Z2151⟩,⟨Z3324,Z7026,Z3324,Z3324⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R Z5057 u84 84),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨Z1375,(R Z5715 u124 124),Z1375,Z1375⟩,⟨(R (R Z2320 u46 46) u61 61),Z6572,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3569,Z7209,Z3569,Z3569⟩⟩,⟨⟨(R Z780 u12 12),(R Z5172 u84 84),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u65 Z1694 65),(R (R Z5865 u63 63) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2544 121),Z6771,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3803,(R Z7435 u80 80),Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3863,Z7489,(R u65 Z20 65)⟩,⟨Z866,(R (R Z5221 u63 63) u127 127),Z866,Z866⟩,⟨Z1746,Z5998,Z1746,Z1746⟩,⟨(R u116 Z2643 116),Z6808,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨Z268,(R Z4478 u100 100),(R (R Z7662 u40 40) u104 104),Z268⟩,⟨Z1054,(R Z5395 u124 124),Z1054,Z1054⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z6192,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2954 121),(R Z6938 u80 80),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z436,Z4942,Z436,Z436⟩,⟨(R u96 Z1228 96),(R (R Z5565 u63 63) u127 127),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2196,Z6408,Z2196,Z2196⟩,⟨Z3413,(R Z7070 u80 80),Z3413,Z3413⟩⟩,⟨⟨Z635,(R Z5093 u84 84),Z635,Z635⟩,⟨(R u96 Z1421 96),Z5769,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u126 Z2391 126),(R (R Z6656 u40 40) u104 104),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3632,(R Z7294 u80 80),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4096,Z7515,(R u1 Z37 1)⟩,⟨(R Z912 u84 84),Z5271,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1788,(R Z6042 u80 80),Z1788,Z1788⟩,⟨Z2735,Z6835,Z2735,Z2735⟩⟩,⟨⟨Z297,Z4594,Z7741,Z297⟩,⟨(R Z1097 u30 30),(R Z5429 u124 124),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u7 Z1997 7),Z6248,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3021 57),Z6963,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z484,(R Z4994 u100 100),Z484,Z484⟩,⟨Z1288,(R (R (R Z5662 u63 63) u100 100) u127 127),Z1288,Z1288⟩,⟨Z2236,Z6462,Z2236,Z2236⟩,⟨Z3470,Z7108,Z3470,Z3470⟩⟩,⟨⟨Z683,(R (R Z5127 u84 84) u100 100),Z683,Z683⟩,⟨(R Z1497 u94 94),(R Z5800 u124 124),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2440,Z6718,Z2440,Z2440⟩,⟨Z3675,Z7335,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4187 u63 63) u84 84) u127 127),(R (R Z7557 u40 40) u104 104),(R u65 Z71 65)⟩,⟨Z943,(R (R Z5306 u63 63) u127 127),Z943,Z943⟩,⟨Z1833,Z6100,Z1833,Z1833⟩,⟨Z2837,Z6880,Z2837,Z2837⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4689 u63 63) u127 127),(R (R Z7808 u40 40) u104 104),(R u71 Z327 71)⟩,⟨(R u7 Z1137 7),(R (R Z5480 u63 63) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2112 121),(R Z6312 u80 80),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128),Z6998,(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128)⟩⟩,⟨⟨Z545,(R (R Z5035 u63 63) u127 127),Z545,Z545⟩,⟨Z1347,(R (R Z5691 u100 100) u124 124),Z1347,Z1347⟩,⟨Z2259,(R (R Z6516 u40 40) u104 104),Z2259,Z2259⟩,⟨Z3528,(R (R Z7164 u40 40) u104 104),Z3528,Z3528⟩⟩,⟨⟨(R u7 Z720 7),(R Z5151 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u96 Z1637 96),(R (R (R Z5837 u63 63) u124 124) u127 127),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R Z6743 u40 40) u104 104),(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R Z2505 u80 80) u104 104) u128 128)⟩,⟨Z3756,(R Z7398 u80 80),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4313,Z7594,(R Z166 u12 12)⟩,⟨Z987,(R (R Z5339 u63 63) u127 127),Z987,Z987⟩,⟨Z1902,Z6140,Z1902,Z1902⟩,⟨(R Z2877 u127 127),Z6918,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4905 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1174 71),(R Z5523 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6362,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3351,Z7031,Z3351,Z3351⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R Z5066 u84 84),(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨Z1384,(R (R Z5737 u63 63) u127 127),Z1384,Z1384⟩,⟨Z2330,(R (R Z6584 u40 40) u104 104),Z2330,Z2330⟩,⟨Z3575,(R (R Z7222 u40 40) u104 104),Z3575,Z3575⟩⟩,⟨⟨(R (R Z784 u12 12) u32 32),(R (R Z5181 u84 84) u124 124),(R (R Z784 u12 12) u32 32),(R (R Z784 u12 12) u32 32)⟩,⟨(R u65 Z1701 65),(R (R (R Z5871 u63 63) u124 124) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2551 121),(R Z6781 u80 80),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3809,(R Z7446 u80 80),Z3809,Z3809⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3830,(R Z7457 u80 80),(R u1 Z5 1)⟩,⟨(R u65 Z840 65),(R (R (R Z5189 u63 63) u84 84) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1717,Z5968,Z1717,Z1717⟩,⟨(R (R Z2585 u54 54) u58 58),Z6794,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4344,(R (R Z7607 u40 40) u104 104),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1027,(R (R (R Z5362 u63 63) u100 100) u127 127),Z1027,Z1027⟩,⟨Z1914,(R (R Z6152 u40 40) u104 104),Z1914,Z1914⟩,⟨(R u57 Z2940 57),Z6924,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4915 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1195,(R Z5540 u124 124),Z1195,Z1195⟩,⟨Z2173,Z6374,Z2173,Z2173⟩,⟨Z3372,Z7054,Z3372,Z3372⟩⟩,⟨⟨Z615,(R Z5077 u84 84),Z615,Z615⟩,⟨Z1391,(R (R Z5749 u63 63) u127 127),Z1391,Z1391⟩,⟨Z2344,(R (R Z6612 u40 40) u104 104),Z2344,Z2344⟩,⟨Z3591,Z7250,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3881,Z7495,(R u65 Z26 65)⟩,⟨Z882,(R (R Z5234 u63 63) u127 127),Z882,Z882⟩,⟨(R Z1759 u100 100),(R (R Z6010 u40 40) u104 104),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u116 Z2648 116),Z6817,(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨Z286,(R (R (R Z4512 u63 63) u100 100) u127 127),Z7698,Z286⟩,⟨Z1067,(R (R Z5407 u63 63) u127 127),Z1067,Z1067⟩,⟨(R (R Z1971 u104 104) u118 118),Z6208,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u121 Z2959 121),Z6946,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R Z462 u12 12),Z4959,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u57 Z1248 57),Z5577,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2216,Z6424,Z2216,Z2216⟩,⟨Z3428,(R (R (R Z7077 u40 40) u80 80) u104 104),Z3428,Z3428⟩⟩,⟨⟨Z649,(R (R Z5100 u84 84) u124 124),Z649,Z649⟩,⟨Z1458,(R (R Z5778 u63 63) u127 127),Z1458,Z1458⟩,⟨Z2402,(R (R Z6676 u40 40) u104 104),Z2402,Z2402⟩,⟨Z3647,(R Z7300 u80 80),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4120 u63 63) u127 127),(R (R Z7526 u40 40) u104 104),(R u1 Z42 1)⟩,⟨Z917,(R Z5283 u124 124),Z917,Z917⟩,⟨Z1803,Z6056,Z1803,Z1803⟩,⟨Z2758,(R (R Z6851 u40 40) u104 104),Z2758,Z2758⟩⟩,⟨⟨(R u7 Z315 7),(R Z4644 u124 124),(R (R Z7754 u40 40) u104 104),(R u7 Z315 7)⟩,⟨Z1103,(R (R (R Z5453 u63 63) u100 100) u127 127),Z1103,Z1103⟩,⟨(R u71 Z2022 71),Z6268,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z3058 121),Z6975,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z515 u12 12),Z5008,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1312 u58 58),(R Z5669 u100 100),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2241,(R (R Z6476 u40 40) u104 104),Z2241,Z2241⟩,⟨Z3495,Z7121,Z3495,Z3495⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R (R Z5134 u84 84) u100 100),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1565,(R Z5812 u124 124),Z1565,Z1565⟩,⟨(R Z2452 u127 127),Z6725,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3712,Z7359,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4248 u124 124),Z7572,(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z968 u84 84),Z5316,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1877,Z6114,Z1877,Z1877⟩,⟨Z2852,Z6891,Z2852,Z2852⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4718 u63 63) u127 127),(R (R Z7823 u40 40) u104 104),(R u71 Z332 71)⟩,⟨(R u7 Z1146 7),(R Z5492 u124 124),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2123 121),(R Z6328 u80 80),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3317,Z7016,Z3317,Z3317⟩⟩,⟨⟨(R u76 Z581 76),Z5047,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1363,(R (R (R Z5701 u63 63) u100 100) u127 127),Z1363,Z1363⟩,⟨(R (R Z2289 u100 100) u124 124),Z6536,(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨Z3547,(R (R Z7183 u40 40) u104 104),Z3547,Z3547⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5156 u63 63) u84 84) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128),(R Z5850 u124 124),(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128)⟩,⟨(R u57 Z2515 57),Z6757,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3776,(R Z7411 u80 80),Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3841,(R Z7470 u80 80),(R u1 Z12 1)⟩,⟨(R u65 Z849 65),Z5197,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1729,Z5978,Z1729,Z1729⟩,⟨(R u116 Z2602 116),Z6799,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4366 u63 63) u127 127),Z7627,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1044,Z5373,Z1044,Z1044⟩,⟨Z1922,Z6168,Z1922,Z1922⟩,⟨(R u57 Z2947 57),Z6928,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4925 u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1207 u32 32),(R Z5549 u124 124),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2183,(R (R Z6384 u40 40) u104 104),Z2183,Z2183⟩,⟨Z3378,Z7059,Z3378,Z3378⟩⟩,⟨⟨Z623,(R Z5081 u84 84),Z623,Z623⟩,⟨Z1396,Z5755,Z1396,Z1396⟩,⟨(R u126 Z2377 126),Z6628,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3596,(R (R Z7273 u40 40) u104 104),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4060,Z7500,(R u65 Z30 65)⟩,⟨Z895,(R Z5251 u100 100),Z895,Z895⟩,⟨Z1763,Z6020,Z1763,Z1763⟩,⟨(R u116 Z2693 116),Z6822,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨Z290,Z4554,(R (R Z7707 u40 40) u104 104),Z290⟩,⟨Z1074,(R (R Z5416 u63 63) u127 127),Z1074,Z1074⟩,⟨(R (R Z1976 u104 104) u118 118),Z6224,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u121 Z2963 121),Z6951,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z476,(R (R Z4965 u63 63) u127 127),Z476,Z476⟩,⟨(R u121 Z1271 121),(R (R Z5585 u63 63) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2222,Z6434,Z2222,Z2222⟩,⟨Z3445,Z7084,Z3445,Z3445⟩⟩,⟨⟨Z653,(R Z5106 u84 84),Z653,Z653⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5785 u63 63) u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2426 u63 63),Z6692,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3656,Z7308,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4160 u84 84),Z7535,(R u65 Z64 65)⟩,⟨Z928,(R (R Z5291 u63 63) u127 127),Z928,Z928⟩,⟨(R Z1814 u100 100),Z6072,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2769 u118 118),Z6865,(R Z2769 u118 118),(R Z2769 u118 118)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4666 u124 124),Z7765,(R u71 Z319 71)⟩,⟨(R (R Z1124 u94 94) u118 118),Z5468,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u57 Z2086 57),Z6284,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u64 Z3077 64),Z6983,(R u64 Z3077 64),(R u64 Z3077 64)⟩⟩,⟨⟨(R u76 Z522 76),(R (R Z5020 u63 63) u127 127),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1328,(R Z5674 u100 100),Z1328,Z1328⟩,⟨Z2245,Z6492,Z2245,Z2245⟩,⟨Z3505,Z7141,Z3505,Z3505⟩⟩,⟨⟨Z705,(R Z5139 u84 84),Z705,Z705⟩,⟨(R (R Z1578 u32 32) u63 63),(R (R Z5822 u63 63) u127 127),(R (R Z1578 u32 32) u63 63),(R (R Z1578 u32 32) u63 63)⟩,⟨Z2461,(R Z6733 u80 80),Z2461,Z2461⟩,⟨Z3719,Z7376,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4284,Z7581,(R u71 (R u65 Z126 65) 71)⟩,⟨Z973,Z5321,Z973,Z973⟩,⟨Z1893,Z6124,Z1893,Z1893⟩,⟨Z2858,(R (R Z6896 u40 40) u104 104),Z2858,Z2858⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4727 u63 63) u127 127),Z7829,(R u7 Z336 7)⟩,⟨(R u71 Z1161 71),(R (R Z5502 u63 63) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2131,(R Z6348 u80 80),Z2131,Z2131⟩,⟨Z3321,Z7021,Z3321,Z3321⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z5053 u63 63) u127 127),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1372,(R (R (R (R Z5707 u63 63) u100 100) u124 124) u127 127),Z1372,Z1372⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z6552 u40 40) u104 104),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3564,(R Z7199 u80 80),Z3564,Z3564⟩⟩,⟨⟨(R u71 Z751 71),(R Z5168 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u1 Z1672 1),(R (R Z5859 u63 63) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2538 121),(R Z6764 u80 80),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3783,(R Z7420 u80 80),Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3860,(R (R (R Z7480 u40 40) u80 80) u104 104),(R u1 Z17 1)⟩,⟨(R u65 Z856 65),(R (R Z5207 u63 63) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1736,Z5988,Z1736,Z1736⟩,⟨(R Z2635 u52 52),Z6805,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨Z262,(R (R Z4419 u63 63) u127 127),(R (R Z7647 u40 40) u104 104),Z262⟩,⟨Z1050,(R (R Z5381 u63 63) u127 127),Z1050,Z1050⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z6180,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2951 121),(R Z6934 u80 80),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4936 u63 63) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 Z1222 96),(R (R Z5558 u63 63) u127 127),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2188,Z6400,Z2188,Z2188⟩,⟨Z3386,Z7064,Z3386,Z3386⟩⟩,⟨⟨Z629,(R (R (R Z5087 u63 63) u84 84) u127 127),Z629,Z629⟩,⟨(R (R Z1415 u12 12) u32 32),(R Z5766 u124 124),(R (R Z1415 u12 12) u32 32),(R (R Z1415 u12 12) u32 32)⟩,⟨(R u126 Z2386 126),Z6644,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3611,(R (R Z7284 u40 40) u104 104),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4088,Z7508,(R u65 Z34 65)⟩,⟨Z909,(R (R Z5267 u63 63) u127 127),Z909,Z909⟩,⟨Z1770,Z6036,Z1770,Z1770⟩,⟨(R (R u116 (R (R Z2718 u84 84) u100 100) 116) u124 124),Z6829,(R (R u116 (R (R Z2718 u84 84) u100 100) 116) u124 124),(R (R u116 (R (R Z2718 u84 84) u100 100) 116) u124 124)⟩⟩,⟨⟨Z294,(R (R Z4586 u63 63) u127 127),(R (R Z7723 u40 40) u104 104),Z294⟩,⟨Z1079,Z5425,Z1079,Z1079⟩,⟨(R u7 Z1993 7),Z6238,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6955,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u76 Z480 76),Z4976,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u121 Z1279 121),(R Z5655 u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2233,Z6452,Z2233,Z2233⟩,⟨Z3456,Z7091,Z3456,Z3456⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5111 u84 84),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1490,(R Z5794 u124 124),Z1490,Z1490⟩,⟨Z2432,Z6715,Z2432,Z2432⟩,⟨Z3671,Z7320,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4182 u84 84) u124 124),(R (R Z7547 u40 40) u104 104),(R u65 Z68 65)⟩,⟨Z940,(R (R Z5297 u63 63) u127 127),Z940,Z940⟩,⟨Z1820,(R (R Z6084 u40 40) u104 104),Z1820,Z1820⟩,⟨Z2828,(R (R Z6875 u40 40) u104 104),Z2828,Z2828⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4672 u63 63) u127 127),Z7797,(R u71 Z324 71)⟩,⟨Z1129,Z5473,Z1129,Z1129⟩,⟨(R u57 Z2095 57),(R Z6300 u80 80),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6994,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u76 Z529 76),(R (R Z5028 u63 63) u127 127),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R Z1340 u94 94),(R (R Z5685 u100 100) u124 124),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2253,Z6508,Z2253,Z2253⟩,⟨Z3519,Z7154,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z714 7),(R Z5148 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u96 Z1584 96),(R Z5833 u124 124),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R (R Z2501 u104 104) u128 128),Z6737,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3738,(R (R Z7388 u40 40) u104 104),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4310 u63 63) u127 127),Z7590,(R Z162 u12 12)⟩,⟨Z981,(R (R Z5326 u63 63) u127 127),Z981,Z981⟩,⟨Z1898,Z6134,Z1898,Z1898⟩,⟨(R Z2873 u127 127),(R Z6902 u80 80),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4731 u63 63) u124 124) u127 127),(R (R Z7845 u40 40) u104 104),(R u7 Z342 7)⟩,⟨(R u71 Z1169 71),(R (R (R Z5508 u63 63) u124 124) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6356,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3326,(R (R Z7027 u40 40) u104 104),Z3326,Z3326⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R Z5058 u84 84),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨Z1378,(R (R Z5716 u63 63) u127 127),Z1378,Z1378⟩,⟨Z2323,Z6576,Z2323,Z2323⟩,⟨Z3570,(R (R Z7210 u40 40) u104 104),Z3570,Z3570⟩⟩,⟨⟨(R (R Z781 u12 12) u32 32),(R Z5175 u84 84),(R (R Z781 u12 12) u32 32),(R (R Z781 u12 12) u32 32)⟩,⟨(R u65 Z1695 65),(R (R Z5867 u63 63) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2547 121),Z6772,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3805,(R Z7437 u80 80),Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3864,Z7490,(R u65 Z21 65)⟩,⟨Z875,Z5225,Z875,Z875⟩,⟨Z1755,Z6000,Z1755,Z1755⟩,⟨(R u116 Z2644 116),Z6811,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨Z269,(R Z4484 u100 100),(R (R Z7668 u40 40) u104 104),Z269⟩,⟨Z1056,(R (R Z5396 u63 63) u127 127),Z1056,Z1056⟩,⟨Z1955,Z6196,Z1955,Z1955⟩,⟨(R u121 Z2955 121),(R Z6939 u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z440,Z4946,Z440,Z440⟩,⟨(R Z1231 u84 84),(R Z5570 u124 124),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2198,Z6412,Z2198,Z2198⟩,⟨Z3422,(R Z7072 u80 80),Z3422,Z3422⟩⟩,⟨⟨Z641,(R Z5094 u84 84),Z641,Z641⟩,⟨(R u76 Z1423 76),Z5771,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u126 Z2393 126),Z6658,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3633,(R Z7295 u80 80),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4108,Z7518,(R u1 Z38 1)⟩,⟨(R Z913 u84 84),Z5274,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1789,(R Z6044 u80 80),Z1789,Z1789⟩,⟨(R (R Z2740 u54 54) u61 61),Z6842,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z298,Z4595,(R (R Z7743 u40 40) u104 104),Z298⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5430 u63 63) u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u71 Z2016 71),Z6252,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3022 57),(R (R Z6966 u40 40) u104 104),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z485,(R Z4995 u100 100),Z485,Z485⟩,⟨Z1296,(R Z5663 u100 100),Z1296,Z1296⟩,⟨Z2237,Z6464,Z2237,Z2237⟩,⟨Z3471,Z7110,Z3471,Z3471⟩⟩,⟨⟨Z685,(R (R Z5128 u84 84) u100 100),Z685,Z685⟩,⟨(R Z1498 u94 94),(R (R Z5801 u63 63) u127 127),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R Z2448 u127 127),Z6719,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3677,Z7339,Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z87,(R (R (R Z4188 u63 63) u84 84) u127 127),(R (R Z7558 u40 40) u104 104),Z87⟩,⟨Z958,(R Z5308 u124 124),Z958,Z958⟩,⟨(R (R Z1839 u40 40) u52 52),Z6104,(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨Z2838,Z6885,Z2838,Z2838⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4691 u63 63) u127 127),(R (R Z7809 u40 40) u104 104),(R u71 Z328 71)⟩,⟨(R u7 Z1139 7),Z5484,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2115 121),(R Z6316 u80 80),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7009,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R u76 Z574 76),Z5037,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1349,(R (R (R Z5692 u63 63) u100 100) u127 127),Z1349,Z1349⟩,⟨Z2269,Z6518,Z2269,Z2269⟩,⟨Z3531,(R (R Z7166 u40 40) u104 104),Z3531,Z3531⟩⟩,⟨⟨(R u7 Z722 7),(R Z5152 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R Z5842 u63 63) u127 127),(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨(R (R (R Z2506 u80 80) u104 104) u128 128),Z6748,(R (R (R Z2506 u80 80) u104 104) u128 128),(R (R (R Z2506 u80 80) u104 104) u128 128)⟩,⟨Z3757,(R Z7399 u80 80),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4316,Z7596,(R u76 Z178 76)⟩,⟨(R Z992 u52 52),(R Z5352 u100 100),(R Z992 u52 52),(R Z992 u52 52)⟩,⟨Z1903,Z6142,Z1903,Z1903⟩,⟨Z2878,Z6919,Z2878,Z2878⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R Z4906 u84 84),(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨(R u71 Z1175 71),(R (R Z5530 u100 100) u124 124),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2163,Z6364,Z2163,Z2163⟩,⟨Z3352,Z7035,Z3352,Z3352⟩⟩,⟨⟨Z599,(R Z5070 u84 84),Z599,Z599⟩,⟨Z1386,(R Z5741 u124 124),Z1386,Z1386⟩,⟨Z2334,Z6592,Z2334,Z2334⟩,⟨Z3581,Z7232,Z3581,Z3581⟩⟩,⟨⟨Z811,(R (R (R Z5182 u63 63) u84 84) u127 127),Z811,Z811⟩,⟨(R u65 Z1703 65),(R (R (R Z5872 u63 63) u124 124) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2560,(R Z6786 u80 80),Z2560,Z2560⟩,⟨Z3820,(R (R (R Z7448 u40 40) u80 80) u104 104),Z3820,Z3820⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3833,(R Z7461 u80 80),(R u1 Z6 1)⟩,⟨(R u65 Z843 65),(R (R (R Z5191 u63 63) u84 84) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1723,(R Z5972 u80 80),Z1723,Z1723⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6795,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4356,(R (R Z7613 u40 40) u104 104),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1032,Z5363,Z1032,Z1032⟩,⟨Z1919,Z6154,Z1919,Z1919⟩,⟨(R u57 Z2941 57),Z6925,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4919 u84 84) u124 124),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R Z1203 u32 32),(R (R Z5541 u63 63) u127 127),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2175,Z6376,Z2175,Z2175⟩,⟨Z3373,Z7055,Z3373,Z3373⟩⟩,⟨⟨Z618,(R Z5078 u84 84),Z618,Z618⟩,⟨Z1392,(R (R Z5751 u63 63) u127 127),Z1392,Z1392⟩,⟨Z2345,Z6618,Z2345,Z2345⟩,⟨Z3593,(R (R Z7252 u40 40) u104 104),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3887,(R (R Z7496 u40 40) u104 104),(R u65 Z27 65)⟩,⟨Z885,(R Z5247 u100 100),Z885,Z885⟩,⟨(R Z1760 u100 100),(R (R Z6012 u40 40) u104 104),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u116 Z2649 116),Z6818,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨Z287,(R Z4546 u124 124),(R (R Z7700 u40 40) u104 104),Z287⟩,⟨Z1070,(R (R Z5411 u63 63) u127 127),Z1070,Z1070⟩,⟨(R (R Z1973 u104 104) u118 118),Z6212,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u121 Z2960 121),Z6947,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u76 Z469 76),Z4961,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u121 Z1265 121),(R (R Z5580 u63 63) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2217,Z6428,Z2217,Z2217⟩,⟨Z3430,(R Z7078 u80 80),Z3430,Z3430⟩⟩,⟨⟨Z650,(R (R (R Z5101 u63 63) u84 84) u127 127),Z650,Z650⟩,⟨Z1461,Z5779,Z1461,Z1461⟩,⟨Z2403,(R (R Z6678 u40 40) u104 104),Z2403,Z2403⟩,⟨Z3649,(R (R (R Z7302 u40 40) u80 80) u104 104),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4123 u84 84),Z7527,(R u1 Z44 1)⟩,⟨Z919,(R (R Z5284 u63 63) u127 127),Z919,Z919⟩,⟨Z1805,Z6060,Z1805,Z1805⟩,⟨Z2761,Z6852,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4646 u63 63) u127 127),(R (R Z7759 u40 40) u104 104),(R u7 Z316 7)⟩,⟨Z1105,(R Z5462 u124 124),Z1105,Z1105⟩,⟨(R u71 Z2023 71),Z6272,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3059 121),Z6976,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z517 u12 12),(R Z5010 u124 124),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5670 u100 100) u124 124),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2242,Z6478,Z2242,Z2242⟩,⟨Z3498,Z7129,Z3498,Z3498⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R (R (R Z5136 u84 84) u100 100) u124 124),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R Z1574 u32 32),(R (R Z5813 u63 63) u127 127),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R Z2453 u127 127),(R (R Z6726 u40 40) u104 104),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3713,Z7366,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4250 u63 63) u127 127),(R (R Z7573 u40 40) u104 104),(R u7 (R u1 Z101 1) 7)⟩,⟨Z969,Z5317,Z969,Z969⟩,⟨Z1879,Z6116,Z1879,Z1879⟩,⟨Z2854,Z6892,Z2854,Z2854⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4719 u63 63) u127 127),(R (R Z7824 u40 40) u104 104),(R u71 Z333 71)⟩,⟨(R u7 Z1148 7),(R (R Z5493 u63 63) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2125 121),(R (R (R Z6330 u40 40) u80 80) u104 104),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3318,(R (R Z7017 u40 40) u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u76 Z582 76),(R Z5049 u124 124),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1364,(R (R Z5703 u100 100) u124 124),Z1364,Z1364⟩,⟨Z2295,Z6544,Z2295,Z2295⟩,⟨Z3548,(R Z7189 u80 80),Z3548,Z3548⟩⟩,⟨⟨(R u71 Z746 71),(R Z5158 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1659,(R (R Z5851 u63 63) u127 127),Z1659,Z1659⟩,⟨(R u57 Z2518 57),Z6758,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3778,(R Z7413 u80 80),Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3854,(R Z7473 u80 80),(R u1 Z14 1)⟩,⟨(R u65 Z851 65),Z5198,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1730,Z5980,Z1730,Z1730⟩,⟨(R Z2611 u118 118),Z6800,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4376 u100 100),Z7636,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1046,Z5375,Z1046,Z1046⟩,⟨Z1923,Z6172,Z1923,Z1923⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6931,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u65 Z422 65),Z4929,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u96 Z1210 96),(R (R Z5550 u63 63) u127 127),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2185,Z6386,Z2185,Z2185⟩,⟨Z3382,Z7060,Z3382,Z3382⟩⟩,⟨⟨Z625,(R Z5082 u84 84),Z625,Z625⟩,⟨Z1398,Z5757,Z1398,Z1398⟩,⟨(R u126 Z2380 126),Z6632,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3608,Z7277,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4064,Z7501,(R u65 Z31 65)⟩,⟨Z897,(R Z5253 u100 100),Z897,Z897⟩,⟨(R Z1764 u100 100),Z6028,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R (R u116 (R Z2714 u84 84) 116) u124 124),(R (R Z6824 u40 40) u104 104),(R (R u116 (R Z2714 u84 84) 116) u124 124),(R (R u116 (R Z2714 u84 84) 116) u124 124)⟩⟩,⟨⟨Z291,Z4564,(R (R Z7713 u40 40) u104 104),Z291⟩,⟨Z1075,(R (R (R Z5417 u63 63) u124 124) u127 127),Z1075,Z1075⟩,⟨Z1977,Z6232,Z1977,Z1977⟩,⟨(R u121 Z2964 121),Z6952,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4967 u100 100),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u121 Z1274 121),(R (R (R Z5586 u63 63) u124 124) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2223,Z6436,Z2223,Z2223⟩,⟨Z3446,Z7085,Z3446,Z3446⟩⟩,⟨⟨Z654,(R Z5107 u84 84),Z654,Z654⟩,⟨Z1484,(R (R Z5787 u63 63) u127 127),Z1484,Z1484⟩,⟨Z2428,Z6698,Z2428,Z2428⟩,⟨Z3661,Z7310,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4162 u84 84),Z7540,(R u65 Z65 65)⟩,⟨Z930,Z5292,Z930,Z930⟩,⟨(R Z1815 u100 100),Z6076,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2770 u118 118),(R (R Z6869 u40 40) u104 104),(R Z2770 u118 118),(R Z2770 u118 118)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4669 u63 63) u127 127),(R (R Z7771 u40 40) u104 104),(R u71 Z320 71)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5469,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u57 Z2089 57),Z6292,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3095 u52 52) u58 58),Z6985,(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨(R u76 Z523 76),Z5021,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R Z1336 u94 94),(R Z5676 u100 100),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2247,Z6500,Z2247,Z2247⟩,⟨Z3509,(R (R Z7147 u40 40) u104 104),Z3509,Z3509⟩⟩,⟨⟨(R u7 Z707 7),(R Z5142 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u96 Z1580 96),(R (R Z5827 u63 63) u127 127),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u64 Z2464 64),Z6734,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3733,(R (R Z7378 u40 40) u104 104),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4288,Z7582,(R u71 (R u65 Z127 65) 71)⟩,⟨Z975,Z5322,Z975,Z975⟩,⟨Z1894,Z6126,Z1894,Z1894⟩,⟨Z2863,Z6897,Z2863,Z2863⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4728 u63 63) u127 127),(R (R Z7834 u40 40) u104 104),(R u7 Z337 7)⟩,⟨(R u71 Z1163 71),(R Z5504 u124 124),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2136,Z6350,Z2136,Z2136⟩,⟨Z3322,(R (R Z7022 u40 40) u104 104),Z3322,Z3322⟩⟩,⟨⟨(R u76 Z592 76),(R (R Z5055 u63 63) u127 127),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1373,Z5712,Z1373,Z1373⟩,⟨(R (R Z2318 u46 46) u61 61),Z6556,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3566,Z7202,Z3566,Z3566⟩⟩,⟨⟨(R Z754 u80 80),(R (R Z5170 u84 84) u124 124),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u65 Z1689 65),(R (R Z5861 u63 63) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2541 121),Z6766,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3789,(R Z7422 u80 80),Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3861,(R (R (R Z7482 u40 40) u80 80) u104 104),(R u1 Z18 1)⟩,⟨Z859,(R Z5210 u100 100),Z859,Z859⟩,⟨Z1743,Z5992,Z1743,Z1743⟩,⟨(R Z2637 u52 52),Z6806,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨Z265,(R (R Z4420 u63 63) u127 127),Z7654,Z265⟩,⟨Z1051,(R Z5388 u124 124),Z1051,Z1051⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z6184,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2952 121),(R Z6936 u80 80),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4937,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u96 Z1223 96),Z5562,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2189,Z6404,Z2189,Z2189⟩,⟨Z3388,(R Z7068 u80 80),Z3388,Z3388⟩⟩,⟨⟨Z631,(R Z5091 u84 84),Z631,Z631⟩,⟨(R (R Z1417 u12 12) u32 32),(R (R Z5767 u63 63) u127 127),(R (R Z1417 u12 12) u32 32),(R (R Z1417 u12 12) u32 32)⟩,⟨(R u126 Z2388 126),Z6652,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3613,(R (R Z7286 u40 40) u104 104),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z35,Z4092,Z7512,Z35⟩,⟨Z910,Z5268,Z910,Z910⟩,⟨Z1773,Z6038,Z1773,Z1773⟩,⟨Z2719,Z6832,Z2719,Z2719⟩⟩,⟨⟨Z295,(R (R Z4588 u63 63) u127 127),Z7727,Z295⟩,⟨Z1082,Z5426,Z1082,Z1082⟩,⟨(R u7 Z1995 7),Z6240,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3018,Z6956,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z4978 u63 63) u127 127),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u121 Z1280 121),(R Z5659 u100 100),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2234,Z6456,Z2234,Z2234⟩,⟨Z3458,Z7096,Z3458,Z3458⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5113 u84 84) u124 124),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1495 u94 94),(R (R Z5795 u63 63) u127 127),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2434,(R Z6716 u80 80),Z2434,Z2434⟩,⟨Z3672,(R (R Z7327 u40 40) u104 104),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4184 u84 84) u124 124),Z7549,(R u65 Z69 65)⟩,⟨Z941,(R Z5301 u124 124),Z941,Z941⟩,⟨Z1822,Z6086,Z1822,Z1822⟩,⟨Z2829,(R (R Z6877 u40 40) u104 104),Z2829,Z2829⟩⟩,⟨⟨(R u71 Z325 71),(R Z4686 u124 124),(R (R Z7798 u40 40) u104 104),(R u71 Z325 71)⟩,⟨(R u7 Z1132 7),Z5474,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2100 57),(R Z6304 u80 80),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3198 126),Z6995,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z535,Z5031,Z535,Z535⟩,⟨Z1341,(R (R (R Z5686 u63 63) u100 100) u127 127),Z1341,Z1341⟩,⟨Z2254,Z6512,Z2254,Z2254⟩,⟨Z3521,Z7157,Z3521,Z3521⟩⟩,⟨⟨(R u7 Z716 7),(R Z5149 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u96 Z1585 96),(R (R Z5834 u63 63) u127 127),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R (R Z2503 u80 80) u128 128),Z6738,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3739,Z7392,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4311 u63 63) u127 127),(R (R Z7592 u40 40) u104 104),(R Z163 u12 12)⟩,⟨Z982,Z5337,Z982,Z982⟩,⟨Z1899,Z6136,Z1899,Z1899⟩,⟨(R Z2875 u127 127),Z6903,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4732 u63 63) u124 124) u127 127),(R (R Z7847 u40 40) u104 104),(R u71 Z361 71)⟩,⟨(R u71 Z1171 71),(R Z5521 u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6358,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3327,(R (R Z7028 u40 40) u104 104),Z3327,Z3327⟩⟩,⟨⟨(R u76 Z596 76),(R (R Z5061 u84 84) u100 100),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1379,(R Z5723 u124 124),Z1379,Z1379⟩,⟨Z2325,Z6580,Z2325,Z2325⟩,⟨Z3572,Z7212,Z3572,Z3572⟩⟩,⟨⟨(R Z782 u32 32),(R (R Z5176 u84 84) u124 124),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R u65 Z1698 65),(R (R (R Z5868 u63 63) u124 124) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2548 121),(R (R Z6774 u40 40) u104 104),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3806,(R (R (R Z7439 u40 40) u80 80) u104 104),Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3866,Z7491,(R u65 Z22 65)⟩,⟨Z877,Z5226,Z877,Z877⟩,⟨Z1756,Z6002,Z1756,Z1756⟩,⟨(R u116 Z2645 116),Z6812,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨Z270,(R Z4486 u100 100),Z7672,Z270⟩,⟨Z1058,(R Z5401 u124 124),Z1058,Z1058⟩,⟨Z1957,Z6200,Z1957,Z1957⟩,⟨(R u121 Z2956 121),(R Z6940 u80 80),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z450,(R Z4950 u124 124),Z450,Z450⟩,⟨Z1235,(R (R Z5571 u63 63) u127 127),Z1235,Z1235⟩,⟨Z2207,Z6416,Z2207,Z2207⟩,⟨Z3424,(R Z7073 u80 80),Z3424,Z3424⟩⟩,⟨⟨Z644,(R Z5095 u84 84),Z644,Z644⟩,⟨(R u96 (R u76 Z1426 76) 96),(R Z5772 u124 124),(R u96 (R u76 Z1426 76) 96),(R u96 (R u76 Z1426 76) 96)⟩,⟨(R u126 Z2394 126),Z6664,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3642,(R Z7297 u80 80),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4114 u124 124),Z7523,(R u1 Z39 1)⟩,⟨(R Z914 u84 84),(R Z5275 u124 124),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1790,Z6046,Z1790,Z1790⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z6843 u40 40) u104 104),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4614 u124 124),Z7747,(R u7 Z304 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5449 u100 100),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u71 Z2018 71),Z6256,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3032 57),Z6967,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z491,(R (R Z5000 u100 100) u124 124),Z491,Z491⟩,⟨Z1302,(R Z5665 u100 100),Z1302,Z1302⟩,⟨Z2238,Z6468,Z2238,Z2238⟩,⟨Z3472,Z7114,Z3472,Z3472⟩⟩,⟨⟨Z687,(R (R Z5129 u84 84) u100 100),Z687,Z687⟩,⟨Z1499,(R Z5805 u124 124),Z1499,Z1499⟩,⟨Z2449,Z6720,Z2449,Z2449⟩,⟨Z3707,Z7354,Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z88,(R Z4208 u100 100),Z7561,Z88⟩,⟨(R Z964 u84 84),(R (R Z5309 u63 63) u127 127),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1871,Z6106,Z1871,Z1871⟩,⟨(R Z2849 u63 63),Z6887,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4707 u63 63) u127 127),(R (R Z7811 u40 40) u104 104),(R u71 Z329 71)⟩,⟨(R u7 Z1141 7),Z5485,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2117 121),(R Z6318 u80 80),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7010,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R u76 Z575 76),(R Z5040 u124 124),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1352,(R (R Z5696 u100 100) u124 124),Z1352,Z1352⟩,⟨(R u76 Z2272 76),Z6520,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3534,Z7167,Z3534,Z3534⟩⟩,⟨⟨(R u7 Z723 7),(R Z5153 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128),(R Z5845 u124 124),(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128)⟩,⟨Z2507,(R Z6749 u80 80),Z2507,Z2507⟩,⟨Z3763,(R Z7401 u80 80),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4328,Z7601,(R (R Z190 u84 84) u100 100)⟩,⟨(R Z993 u52 52),(R Z5353 u100 100),(R Z993 u52 52),(R Z993 u52 52)⟩,⟨Z1905,Z6144,Z1905,Z1905⟩,⟨(R u116 Z2911 116),Z6920,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z387,(R Z4910 u84 84),Z387,Z387⟩,⟨Z1177,(R (R (R Z5531 u63 63) u100 100) u127 127),Z1177,Z1177⟩,⟨Z2166,Z6368,Z2166,Z2166⟩,⟨Z3353,Z7037,Z3353,Z3353⟩⟩,⟨⟨Z605,(R (R Z5071 u84 84) u124 124),Z605,Z605⟩,⟨Z1388,(R (R Z5742 u63 63) u127 127),Z1388,Z1388⟩,⟨Z2336,Z6600,Z2336,Z2336⟩,⟨Z3583,Z7241,Z3583,Z3583⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5185 u84 84) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1704 65),Z5956,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z6787 u80 80),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3821,(R Z7450 u80 80),Z3821,Z3821⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3835,(R (R (R Z7463 u40 40) u80 80) u104 104),(R u1 Z7 1)⟩,⟨(R u65 Z845 65),(R (R (R (R Z5192 u63 63) u84 84) u124 124) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1724,Z5974,Z1724,Z1724⟩,⟨(R u116 Z2589 116),Z6796,(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4362 u124 124),Z7615,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1038,(R Z5371 u124 124),Z1038,Z1038⟩,⟨Z1920,Z6158,Z1920,Z1920⟩,⟨(R u57 Z2945 57),Z6926,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4920 u63 63) u84 84) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1205,Z5542,Z1205,Z1205⟩,⟨Z2177,Z6380,Z2177,Z2177⟩,⟨Z3375,Z7056,Z3375,Z3375⟩⟩,⟨⟨Z620,(R Z5079 u84 84),Z620,Z620⟩,⟨Z1393,(R (R (R Z5752 u63 63) u124 124) u127 127),Z1393,Z1393⟩,⟨Z2346,Z6620,Z2346,Z2346⟩,⟨Z3594,(R (R Z7260 u40 40) u104 104),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4052 u84 84),Z7497,(R u65 Z28 65)⟩,⟨Z888,(R Z5248 u100 100),Z888,Z888⟩,⟨(R Z1761 u100 100),Z6014,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2658,Z6819,Z2658,Z2658⟩⟩,⟨⟨Z288,(R Z4548 u124 124),Z7701,Z288⟩,⟨Z1072,(R Z5413 u124 124),Z1072,Z1072⟩,⟨(R (R Z1974 u104 104) u118 118),(R (R Z6214 u40 40) u104 104),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u121 Z2961 121),Z6948,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z470 76),Z4962,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u121 Z1268 121),(R Z5582 u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2220,(R (R Z6430 u40 40) u104 104),Z2220,Z2220⟩,⟨Z3441,Z7082,Z3441,Z3441⟩⟩,⟨⟨Z651,(R (R Z5103 u84 84) u100 100),Z651,Z651⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5782 u63 63) u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2412,(R (R Z6680 u40 40) u104 104),Z2412,Z2412⟩,⟨Z3651,(R Z7303 u80 80),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4148 u84 84),Z7528,(R u65 Z62 65)⟩,⟨Z922,Z5288,Z922,Z922⟩,⟨Z1808,Z6064,Z1808,Z1808⟩,⟨(R Z2766 u118 118),(R (R Z6858 u40 40) u104 104),(R Z2766 u118 118),(R Z2766 u118 118)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4648 u63 63) u127 127),(R (R Z7760 u40 40) u104 104),(R u7 Z317 7)⟩,⟨Z1108,(R (R Z5463 u63 63) u127 127),Z1108,Z1108⟩,⟨(R Z2024 u104 104),(R (R Z6276 u40 40) u104 104),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u121 Z3060 121),(R (R Z6977 u40 40) u104 104),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z5011 u63 63) u127 127),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R Z1314 u30 30) u58 58),(R (R (R Z5671 u63 63) u100 100) u127 127),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2243,Z6480,Z2243,Z2243⟩,⟨Z3501,Z7130,Z3501,Z3501⟩⟩,⟨⟨(R Z703 u94 94),(R (R (R (R Z5137 u63 63) u84 84) u100 100) u127 127),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R Z1576 u32 32) u63 63),(R (R Z5815 u63 63) u127 127),(R (R Z1576 u32 32) u63 63),(R (R Z1576 u32 32) u63 63)⟩,⟨Z2454,Z6730,Z2454,Z2454⟩,⟨Z3715,Z7371,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4251 u63 63) u127 127),Z7574,(R u71 (R u65 Z115 65) 71)⟩,⟨Z971,Z5318,Z971,Z971⟩,⟨Z1885,Z6118,Z1885,Z1885⟩,⟨Z2855,Z6893,Z2855,Z2855⟩⟩,⟨⟨Z334,(R (R Z4720 u63 63) u127 127),(R (R Z7826 u40 40) u104 104),Z334⟩,⟨(R u7 Z1149 7),(R (R Z5498 u63 63) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2126 121),(R (R (R Z6332 u40 40) u80 80) u104 104),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3319,Z7018,Z3319,Z3319⟩⟩,⟨⟨(R u76 Z586 76),(R (R Z5050 u63 63) u127 127),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1365,(R (R (R Z5704 u63 63) u100 100) u127 127),Z1365,Z1365⟩,⟨Z2308,Z6548,Z2308,Z2308⟩,⟨Z3550,(R Z7195 u80 80),Z3550,Z3550⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5163 u84 84) u124 124),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1663 1),(R (R (R Z5852 u63 63) u124 124) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2530,(R (R Z6759 u40 40) u104 104),Z2530,Z2530⟩,⟨Z3780,(R Z7416 u80 80),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3858,(R (R (R Z7474 u40 40) u80 80) u104 104),(R u1 Z15 1)⟩,⟨(R u65 Z853 65),Z5202,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1734,Z5984,Z1734,Z1734⟩,⟨Z2613,(R (R Z6801 u40 40) u104 104),Z2613,Z2613⟩⟩,⟨⟨Z247,Z4408,Z7639,Z247⟩,⟨Z1047,Z5376,Z1047,Z1047⟩,⟨Z1924,(R Z6176 u80 80),Z1924,Z1924⟩,⟨(R u121 Z2949 121),(R Z6932 u80 80),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4931,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1212,Z5556,Z1212,Z1212⟩,⟨Z2186,Z6390,Z2186,Z2186⟩,⟨Z3384,Z7061,Z3384,Z3384⟩⟩,⟨⟨Z626,(R Z5084 u84 84),Z626,Z626⟩,⟨Z1403,(R Z5759 u124 124),Z1403,Z1403⟩,⟨(R u126 Z2382 126),(R (R Z6634 u40 40) u104 104),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3609,(R (R Z7278 u40 40) u104 104),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4068,Z7502,(R u65 Z32 65)⟩,⟨Z899,(R (R Z5256 u100 100) u124 124),Z899,Z899⟩,⟨Z1765,Z6030,Z1765,Z1765⟩,⟨(R (R u116 (R (R Z2716 u84 84) u100 100) 116) u124 124),Z6825,(R (R u116 (R (R Z2716 u84 84) u100 100) 116) u124 124),(R (R u116 (R (R Z2716 u84 84) u100 100) 116) u124 124)⟩⟩,⟨⟨Z292,(R Z4582 u124 124),Z7714,Z292⟩,⟨Z1076,Z5420,Z1076,Z1076⟩,⟨(R u7 Z1990 7),(R Z6234 u80 80),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6953,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u76 Z478 76),Z4968,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u121 Z1276 121),(R Z5653 u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2225,Z6440,Z2225,Z2225⟩,⟨Z3454,Z7087,Z3454,Z3454⟩⟩,⟨⟨Z657,(R Z5108 u84 84),Z657,Z657⟩,⟨Z1485,(R (R (R Z5788 u63 63) u124 124) u127 127),Z1485,Z1485⟩,⟨Z2429,Z6708,Z2429,Z2429⟩,⟨Z3663,Z7316,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4164 u84 84),(R (R Z7541 u40 40) u104 104),(R u65 Z66 65)⟩,⟨Z935,Z5295,Z935,Z935⟩,⟨(R Z1816 u100 100),Z6080,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2825,Z6870,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4670 u63 63) u127 127),(R (R Z7777 u40 40) u104 104),(R u71 Z321 71)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5471 u124 124),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u57 Z2091 57),(R Z6294 u80 80),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6988,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u76 Z525 76),Z5022,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R Z1337 u94 94),(R (R Z5678 u100 100) u124 124),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2248,Z6502,Z2248,Z2248⟩,⟨Z3512,Z7149,Z3512,Z3512⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5146 u84 84) u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u96 Z1581 96),Z5828,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u64 Z2473 64),Z6735,(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3735,Z7380,Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z141,(R Z4306 u124 124),Z7584,Z141⟩,⟨Z976,Z5323,Z976,Z976⟩,⟨Z1895,Z6128,Z1895,Z1895⟩,⟨Z2864,Z6898,Z2864,Z2864⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4729 u63 63) u124 124) u127 127),(R (R Z7836 u40 40) u104 104),(R u7 Z339 7)⟩,⟨(R u71 Z1165 71),(R (R Z5505 u63 63) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2138,Z6352,Z2138,Z2138⟩,⟨Z3323,Z7024,Z3323,Z3323⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R (R (R Z5056 u63 63) u124 124) u127 127),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨Z1374,Z5713,Z1374,Z1374⟩,⟨(R (R Z2319 u46 46) u61 61),Z6560,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3568,Z7203,Z3568,Z3568⟩⟩,⟨⟨(R (R Z779 u12 12) u32 32),(R (R (R Z5171 u63 63) u84 84) u127 127),(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨(R u65 Z1692 65),(R (R (R Z5862 u63 63) u124 124) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2542 121),Z6767,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3801,(R Z7430 u80 80),Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3862,(R Z7483 u80 80),(R u65 Z19 65)⟩,⟨Z864,(R Z5220 u124 124),Z864,Z864⟩,⟨Z1744,Z5996,Z1744,Z1744⟩,⟨(R u116 Z2640 116),Z6807,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨Z267,(R Z4472 u100 100),Z7661,Z267⟩,⟨Z1053,(R (R Z5389 u63 63) u127 127),Z1053,Z1053⟩,⟨(R (R Z1949 u46 46) u54 54),Z6188,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2953 121),(R Z6937 u80 80),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4941,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1224,(R Z5564 u124 124),Z1224,Z1224⟩,⟨Z2194,Z6406,Z2194,Z2194⟩,⟨Z3412,(R Z7069 u80 80),Z3412,Z3412⟩⟩,⟨⟨Z632,(R Z5092 u84 84),Z632,Z632⟩,⟨(R (R Z1420 u12 12) u32 32),Z5768,(R (R Z1420 u12 12) u32 32),(R (R Z1420 u12 12) u32 32)⟩,⟨(R u126 Z2390 126),(R (R Z6654 u40 40) u104 104),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3620,(R Z7293 u80 80),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4094,Z7514,(R u1 Z36 1)⟩,⟨(R Z911 u84 84),Z5270,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1787,Z6040,Z1787,Z1787⟩,⟨Z2732,(R (R Z6834 u40 40) u104 104),Z2732,Z2732⟩⟩,⟨⟨Z296,Z4590,(R (R Z7736 u40 40) u104 104),Z296⟩,⟨Z1088,Z5427,Z1088,Z1088⟩,⟨(R u7 Z1996 7),Z6244,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3020 57),Z6961,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z482 76),(R Z4991 u100 100),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1282,(R (R Z5661 u100 100) u124 124),Z1282,Z1282⟩,⟨Z2235,Z6460,Z2235,Z2235⟩,⟨Z3469,(R (R Z7102 u40 40) u104 104),Z3469,Z3469⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R (R Z5114 u63 63) u84 84) u127 127),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1496 u94 94),Z5798,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2438,Z6717,Z2438,Z2438⟩,⟨Z3674,Z7329,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4186 u63 63) u84 84) u127 127),Z7553,(R u65 Z70 65)⟩,⟨Z942,(R (R Z5302 u63 63) u127 127),Z942,Z942⟩,⟨Z1827,Z6092,Z1827,Z1827⟩,⟨Z2831,Z6878,Z2831,Z2831⟩⟩,⟨⟨(R u71 Z326 71),(R Z4688 u124 124),(R (R Z7803 u40 40) u104 104),(R u71 Z326 71)⟩,⟨(R u7 Z1135 7),(R Z5479 u124 124),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2102 57),(R Z6308 u80 80),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 Z3205 126),(R (R Z6996 u40 40) u104 104),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z538,(R Z5034 u124 124),Z538,Z538⟩,⟨Z1346,(R Z5690 u100 100),Z1346,Z1346⟩,⟨Z2256,(R (R Z6514 u40 40) u104 104),Z2256,Z2256⟩,⟨Z3522,(R (R Z7163 u40 40) u104 104),Z3522,Z3522⟩⟩,⟨⟨(R u7 Z719 7),(R Z5150 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1605 u127 127),(R (R Z5836 u63 63) u127 127),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R (R (R Z2504 u80 80) u104 104) u128 128),Z6741,(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R (R Z2504 u80 80) u104 104) u128 128)⟩,⟨Z3754,Z7396,Z3754,Z3754⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4312 u63 63) u127 127),Z7593,Z164⟩,⟨Z984,(R Z5338 u124 124),Z984,Z984⟩,⟨Z1900,Z6138,Z1900,Z1900⟩,⟨(R Z2876 u127 127),(R (R Z6912 u40 40) u104 104),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4904 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1172 71),(R Z5522 u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6360,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3337,(R (R Z7030 u40 40) u104 104),Z3337,Z3337⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R Z5063 u84 84),(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨Z1381,(R (R Z5724 u63 63) u127 127),Z1381,Z1381⟩,⟨Z2326,(R (R Z6582 u40 40) u104 104),Z2326,Z2326⟩,⟨Z3574,Z7214,Z3574,Z3574⟩⟩,⟨⟨(R (R Z783 u12 12) u32 32),(R (R (R Z5177 u63 63) u84 84) u127 127),(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨(R u65 Z1700 65),(R (R Z5870 u63 63) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2550 121),(R Z6780 u80 80),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3808,(R Z7445 u80 80),Z3808,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3868,Z7493,(R u65 Z23 65)⟩,⟨Z878,Z5231,Z878,Z878⟩,⟨Z1757,Z6004,Z1757,Z1757⟩,⟨(R u116 Z2646 116),(R (R Z6813 u40 40) u104 104),(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨Z271,(R Z4500 u100 100),Z7682,Z271⟩,⟨Z1060,(R (R Z5402 u63 63) u127 127),Z1060,Z1060⟩,⟨Z1959,Z6202,Z1959,Z1959⟩,⟨(R u121 Z2957 121),(R (R (R Z6941 u40 40) u80 80) u104 104),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z459,(R (R Z4951 u63 63) u127 127),Z459,Z459⟩,⟨(R u57 Z1239 57),(R Z5575 u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2210,Z6418,Z2210,Z2210⟩,⟨Z3425,(R Z7074 u80 80),Z3425,Z3425⟩⟩,⟨⟨Z646,(R Z5096 u84 84),Z646,Z646⟩,⟨(R u96 (R u76 Z1432 76) 96),(R (R Z5773 u63 63) u127 127),(R u96 (R u76 Z1432 76) 96),(R u96 (R u76 Z1432 76) 96)⟩,⟨Z2396,Z6672,Z2396,Z2396⟩,⟨Z3644,(R Z7298 u80 80),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4116 u124 124),Z7524,(R u1 Z40 1)⟩,⟨Z915,(R (R Z5276 u63 63) u127 127),Z915,Z915⟩,⟨Z1791,Z6048,Z1791,Z1791⟩,⟨(R (R Z2743 u54 54) u61 61),Z6845,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4618 u63 63) u127 127),(R (R Z7749 u40 40) u104 104),(R u7 Z305 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5451 u100 100),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u71 Z2019 71),Z6260,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3033 57),Z6968,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z493,(R (R (R Z5001 u63 63) u100 100) u127 127),Z493,Z493⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5666 u100 100),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2239,Z6472,Z2239,Z2239⟩,⟨Z3473,Z7119,Z3473,Z3473⟩⟩,⟨⟨Z696,(R (R Z5131 u84 84) u100 100),Z696,Z696⟩,⟨Z1553,(R (R Z5806 u63 63) u127 127),Z1553,Z1553⟩,⟨(R Z2450 u127 127),Z6721,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3708,Z7355,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4221,Z7563,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z966 u84 84),(R (R Z5311 u63 63) u127 127),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1873,Z6108,Z1873,Z1873⟩,⟨(R Z2850 u63 63),Z6888,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4716 u124 124),(R (R Z7818 u40 40) u104 104),(R u71 Z330 71)⟩,⟨(R u7 Z1143 7),(R (R Z5487 u63 63) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2119 121),(R Z6320 u80 80),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u64 (R u62 Z3278 62) 64),(R (R Z7011 u40 40) u104 104),(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨(R u76 Z576 76),(R (R Z5041 u63 63) u127 127),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1358,(R (R (R Z5697 u63 63) u100 100) u127 127),Z1358,Z1358⟩,⟨(R u76 Z2275 76),Z6524,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3545,(R Z7173 u80 80),Z3545,Z3545⟩⟩,⟨⟨(R u7 Z725 7),(R Z5154 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128),(R (R Z5846 u63 63) u127 127),(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128)⟩,⟨(R u57 Z2509 57),Z6751,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3774,(R Z7403 u80 80),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4332,Z7605,(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z994 u52 52),(R Z5356 u100 100),(R Z994 u52 52),(R Z994 u52 52)⟩,⟨Z1909,Z6148,Z1909,Z1909⟩,⟨(R (R (R Z2928 u104 104) u118 118) u128 128),Z6922,(R (R (R Z2928 u104 104) u118 118) u128 128),(R (R (R Z2928 u104 104) u118 118) u128 128)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4913 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1182,Z5532,Z1182,Z1182⟩,⟨Z2167,Z6370,Z2167,Z2167⟩,⟨Z3355,(R (R Z7048 u40 40) u104 104),Z3355,Z3355⟩⟩,⟨⟨Z606,(R (R (R Z5072 u63 63) u84 84) u127 127),Z606,Z606⟩,⟨Z1389,(R (R Z5746 u63 63) u127 127),Z1389,Z1389⟩,⟨Z2339,Z6602,Z2339,Z2339⟩,⟨Z3585,(R (R Z7243 u40 40) u104 104),Z3585,Z3585⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5186 u63 63) u84 84) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1706,Z5960,Z1706,Z1706⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z6788 u40 40) u80 80) u104 104),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3823,(R Z7454 u80 80),Z3823,Z3823⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39298 ok39298)
