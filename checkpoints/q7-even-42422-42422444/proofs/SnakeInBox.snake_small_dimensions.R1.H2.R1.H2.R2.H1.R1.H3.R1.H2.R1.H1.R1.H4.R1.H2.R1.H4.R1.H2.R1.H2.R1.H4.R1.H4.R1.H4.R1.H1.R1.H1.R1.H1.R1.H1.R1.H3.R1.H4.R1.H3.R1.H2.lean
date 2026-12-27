import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1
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
private def s34905 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293511) (lf 57349) (lf 57349)) (node (lf 12013887651) (lf 8486511165991677591580) (lf 12013887651) (lf 12013887651)) (node (lf 15369543813) (lf 9150611991234194735176) (lf 15369543813) (lf 15369543813)) (node (lf 108203214782563297027211302) (lf 828755800930730020) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 95118293082253) (lf 3342703) (lf 95118293082253) (lf 95118293082253)) (node (lf 103915728511147) (lf 125355869110316) (lf 103915728511147) (lf 103915728511147)) (node (lf 6376005711) (lf 1103490770289606676) (lf 6376005711) (lf 6376005711)) (node (lf 16040943823) (lf 999906875724660804) (lf 16040943823) (lf 16040943823))) (node (node (lf 117108525670533) (lf 13422911560) (lf 117108525670533) (lf 117108525670533)) (node (lf 1499191) (lf 125357211287616) (lf 1499191) (lf 1499191)) (node (lf 66526426865737) (lf 134705073340496) (lf 66526426865737) (lf 66526426865737)) (lf 1693419988264583256)) (node (node (lf 6936696433977169445004) (lf 10469310492) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12953575607) (lf 8486529194683838267446) (lf 12953575607) (lf 12953575607)) (node (lf 14967070927) (lf 7231817312605183361044) (lf 14967070927) (lf 14967070927)) (lf 3375389))) (node (node (node (lf 1597573) (lf 3424597) (lf 1597573) (lf 1597573)) (node (lf 88858040197222780681601030) (lf 15704342568) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535120453701) (lf 8486529211176512684116) (lf 44535120453701) (lf 44535120453701)) (node (lf 9076870067985174806694) (lf 7969876235535350530084) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1187979) (lf 3219847) (lf 1187979) (lf 1187979)) (node (lf 3288719399) (lf 7822320301741961707564) (lf 3288719399) (lf 3288719399)) (node (lf 12396644407632502259728) (lf 134702523695130) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 15973810352)) (node (node (lf 14563942551) (lf 954863185889493046) (lf 14563942551) (lf 14563942551)) (node (lf 7010591510958326464662) (lf 126458065109076) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 52232909840411) (lf 7305577262904345001996) (lf 52232909840411) (lf 52232909840411)) (lf 1810621)) (node (node (lf 6375858207) (lf 9150359765465805717532) (lf 6375858207) (lf 6375858207)) (node (lf 175926222913568) (lf 8412724206189379584058) (lf 175926222913568) (lf 175926222913568)) (node (lf 123709890961569) (lf 972878684514615316) (lf 123709890961569) (lf 123709890961569)) (lf 3326247))) (node (node (node (lf 1220741) (lf 3490139) (lf 1220741) (lf 1220741)) (node (lf 58827831877675) (lf 1026930672914726952) (lf 58827831877675) (lf 58827831877675)) (node (lf 14564270279) (lf 8412724223781565628506) (lf 14564270279) (lf 14564270279)) (node (lf 128108608659657) (lf 909828290939273254) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 5436088337) (lf 327691) (lf 5436088337) (lf 5436088337)) (node (lf 12819226791) (lf 8412724198492798189612) (lf 12819226791) (lf 12819226791)) (node (lf 51132995625029) (lf 1103509463061299236) (lf 51132995625029) (lf 51132995625029)) (lf 2007267)) (node (node (lf 85232590957989897410068490) (lf 900825483422728203) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 11585104749883086422042) (lf 128657893703776) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6510321755) (lf 7453178237092054122508) (lf 6510321755) (lf 6510321755)) (lf 3285391)) (node (node (lf 53330676293649) (lf 8043600157037493141532) (lf 53330676293649) (lf 53330676293649)) (node (lf 5033730115) (lf 1008911876090413120) (lf 5033730115) (lf 5033730115)) (node (lf 15504007331) (lf 7231844337501482516506) (lf 15504007331) (lf 15504007331)) (lf 3309873))) (node (node (node (lf 1138699) (lf 3506533) (lf 1138699) (lf 1138699)) (node (lf 8633913991695816810634) (lf 1053962166686400552) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 129207314800843) (lf 1103464381473275916) (lf 129207314800843) (lf 129207314800843)) (node (lf 131407411962027) (lf 1044939579503476798) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 10403111059) (lf 11543863340) (lf 10403111059) (lf 10403111059)) (node (lf 106114751766673) (lf 136351656640566) (lf 106114751766673) (lf 106114751766673)) (node (lf 52232775721031) (lf 134703329247300) (lf 52232775721031) (lf 52232775721031)) (lf 2023543)) (node (node (lf 51129505521691) (lf 125353654517846) (lf 51129505521691) (lf 51129505521691)) (node (lf 12953559213) (lf 8486403093894271664182) (lf 12953559213) (lf 12953559213)) (node (lf 1810589) (lf 828753600296828940) (lf 1810589) (lf 1810589)) (lf 3326223)) (node (node (lf 12953329809) (lf 8633977032190565351452) (lf 12953329809) (lf 12953329809)) (node (lf 55531042021381) (lf 9150539933640156676168) (lf 55531042021381) (lf 55531042021381)) (node (lf 128108474179749) (lf 972878684917268506) (lf 128108474179749) (lf 128108474179749)) (lf 3375425)))) (node (node (node (node (lf 155655) (lf 3195211) (lf 155655) (lf 155655)) (node (lf 55528357437477) (lf 11543085096) (lf 55528357437477) (lf 55528357437477)) (node (lf 56630687899719) (lf 981901273039814740) (lf 56630687899719) (lf 56630687899719)) (node (lf 135805324288199) (lf 7010555471708161441828) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 10537246853) (lf 3424627) (lf 10537246853) (lf 10537246853)) (node (lf 103915460059277) (lf 7379517379178834346028) (lf 103915460059277) (lf 103915460059277)) (node (lf 7449731147) (lf 1103509461987557396) (lf 7449731147) (lf 7449731147)) (node (lf 16040911023) (lf 972886377069412422) (lf 16040911023) (lf 16040911023))) (node (node (lf 10256777031044682629126) (lf 14630871130) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 34638307581975) (lf 116561655005256) (lf 34638307581975) (lf 34638307581975)) (node (lf 123709622493385) (lf 1103512765085892696) (lf 123709622493385) (lf 123709622493385)) (lf 1121531563521933496)) (node (node (lf 8117414155484147122316) (lf 1026906483658653724) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 105015911309471) (lf 8043645209526441345082) (lf 105015911309471) (lf 105015911309471)) (node (lf 53332690018385) (lf 6051252713483388846100) (lf 53332690018385) (lf 53332690018385)) (lf 3522845))) (node (node (node (lf 1335443) (lf 3408215) (lf 1335443) (lf 1335443)) (node (lf 100067236438178) (lf 1035927976698888232) (lf 100067236438178) (lf 100067236438178)) (node (lf 57729796874311) (lf 1026940568519524438) (lf 57729796874311) (lf 57729796874311)) (node (lf 57731273498665) (lf 8191246171619522560036) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1302667) (lf 3441021) (lf 1302667) (lf 1302667)) (node (lf 4228243499) (lf 8412616112101741101100) (lf 4228243499) (lf 4228243499)) (node (lf 6107603027) (lf 747685507328426016) (lf 6107603027) (lf 6107603027)) (lf 1007735)) (node (node (lf 1515669) (lf 1026920777309929483) (lf 1515669) (lf 1515669)) (node (lf 9076653869361651826838) (lf 15033172054) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 104576584816600607743361050) (lf 8191020978444014092300) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 16577716415)) (node (node (lf 14966595743) (lf 109961632350236) (lf 14966595743) (lf 14966595743)) (node (lf 106115691389089) (lf 7822320312737077985344) (lf 106115691389089) (lf 106115691389089)) (node (lf 123709958062240) (lf 5903651740395191353366) (lf 123709958062240) (lf 123709958062240)) (lf 3195179))) (node (node (node (lf 11074117765) (lf 3318163) (lf 11074117765) (lf 11074117765)) (node (lf 90068884532267569981440010) (lf 981901273039798312) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 15638012101) (lf 8634103167064992415834) (lf 15638012101) (lf 15638012101)) (node (lf 15638241481) (lf 1044936279760633894) (lf 15638241481) (lf 15638241481))) (node (node (lf 11879456909) (lf 102263909990440) (lf 11879456909) (lf 11879456909)) (node (lf 35737416622125) (lf 8634112148975479734316) (lf 35737416622125) (lf 35737416622125)) (node (lf 51132995510293) (lf 891803993939427366) (lf 51132995510293) (lf 51132995510293)) (lf 2023635)) (node (node (lf 120407060603027) (lf 981894675969933323) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015911276715) (lf 136354743648356) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510321693) (lf 6272613637970259607564) (lf 6510321693) (lf 6510321693)) (lf 3547567)) (node (node (lf 10805829789) (lf 7379562406379015110684) (lf 10805829789) (lf 10805829789)) (node (lf 14161584323) (lf 8486511185782886891584) (lf 14161584323) (lf 14161584323)) (node (lf 1876069) (lf 6125057707475405668378) (lf 1876069) (lf 1876069)) (lf 3424567))) (node (node (node (lf 614411) (lf 3424615) (lf 614411) (lf 614411)) (node (lf 26941055131685) (lf 1117015860944044072) (lf 26941055131685) (lf 26941055131685)) (node (lf 13624713357) (lf 1103473177566429196) (lf 13624713357) (lf 13624713357)) (node (lf 130857656139946) (lf 999907981276201030) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 14161240211) (lf 1035922481624170540) (lf 14161240211) (lf 14161240211)) (node (lf 864788446912544912) (lf 12482953274) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 103367511432038939215151174) (lf 134705074077790) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 7986798679)) (node (node (lf 10478164982626875817996) (lf 1053962168901124186) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1564735) (lf 8486457137089800208438) (lf 1564735) (lf 1564735)) (node (lf 53332690034719) (lf 828759097855049740) (lf 53332690034719) (lf 53332690034719)) (lf 3277077)) (node (node (lf 8265006124671624773776) (lf 8412670146501176623132) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 13490495683) (lf 1053952271081717832) (lf 13490495683) (lf 13490495683)) (node (lf 1099004218327990436) (lf 828753601639006240) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3506497)))) (node (node (node (node (lf 548875) (lf 3178833) (lf 548875) (lf 548875)) (node (lf 94569074278532) (lf 12885426216) (lf 94569074278532) (lf 94569074278532)) (node (lf 98531217821735768159698950) (lf 1053958868151484500) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 135805726941383) (lf 891813892295540772) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 139275) (lf 3375481) (lf 139275) (lf 139275)) (node (lf 103915460010125) (lf 7379535393577343860780) (lf 103915460010125) (lf 103915460010125)) (node (lf 14966972619) (lf 134702523662358) (lf 14966972619) (lf 14966972619)) (lf 131407411994831)) (node (node (lf 12282159251) (lf 15435874315) (lf 12282159251) (lf 12282159251)) (node (lf 105015777091751) (lf 125357748158536) (lf 105015777091751) (lf 105015777091751)) (node (lf 14564368585) (lf 5903624713299868942348) (lf 14564368585) (lf 14564368585)) (lf 1007707)) (node (node (lf 2214846487) (lf 7379472334386467536924) (lf 2214846487) (lf 2214846487)) (node (lf 12819292335) (lf 8043681238323460374586) (lf 12819292335) (lf 12819292335)) (node (lf 53332287299617) (lf 7231844334202947633172) (lf 53332287299617) (lf 53332287299617)) (lf 3277089))) (node (node (node (lf 1089541) (lf 3178841) (lf 1089541) (lf 1089541)) (node (lf 1035927981531652258) (lf 1035930175722176552) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 57730333745221) (lf 1026943867054456918) (lf 57730333745221) (lf 57730333745221)) (node (lf 66527500738633) (lf 8781623046772594769956) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1695903) (lf 3383707) (lf 1695903) (lf 1695903)) (node (lf 7449600047) (lf 8043735273822407524396) (lf 7449600047) (lf 7449600047)) (node (lf 6107586579) (lf 1103503965234642976) (lf 6107586579) (lf 6107586579)) (lf 1007715)) (node (node (lf 1777825) (lf 954865384912748602) (lf 1777825) (lf 1777825)) (node (lf 16711622839) (lf 16643981398) (lf 16711622839) (lf 16711622839)) (node (lf 122610245066907) (lf 6051225687487578062860) (lf 122610245066907) (lf 122610245066907)) (lf 16510599358)) (node (node (lf 12819095703) (lf 123155772080156) (lf 12819095703) (lf 12819095703)) (node (lf 106115288670369) (lf 8412616123096857378880) (lf 106115288670369) (lf 106115288670369)) (node (lf 7181475939) (lf 828755799991205910) (lf 7181475939) (lf 7181475939)) (lf 3375405))) (node (node (node (lf 13221798021) (lf 3440993) (lf 13221798021) (lf 13221798021)) (node (lf 129204227498147) (lf 1117009263874179112) (lf 129204227498147) (lf 129204227498147)) (node (lf 12175256455500754599946) (lf 8486529217773582450784) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1925227) (lf 8560262118987189125158) (lf 1925227) (lf 1925227))) (node (node (lf 1204243) (lf 119852807553035) (lf 1204243) (lf 1204243)) (node (lf 35737416572945) (lf 109963377180726) (lf 35737416572945) (lf 35737416572945)) (node (lf 119311307530437) (lf 1103509463195516966) (lf 119311307530437) (lf 119311307530437)) (lf 1728691)) (node (node (lf 120409073868947) (lf 1035937874786959432) (lf 120409073868947) (lf 120409073868947)) (node (lf 855787295844221098) (lf 7379535399074901999670) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 14832853205) (lf 7305631306099873546252) (lf 14832853205) (lf 14832853205)) (lf 3244301)) (node (node (lf 15100813471) (lf 8412580074508629049372) (lf 15100813471) (lf 15100813471)) (node (lf 15235342531) (lf 8634103152771341254720) (lf 15235342531) (lf 15235342531)) (node (lf 107598678076773038304280644) (lf 7305649328194964455450) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3391803))) (node (node (node (lf 1663115) (lf 3359083) (lf 1663115) (lf 1663115)) (node (lf 26941055082509) (lf 100067101294636) (lf 26941055082509) (lf 26941055082509)) (node (lf 120959836651660) (lf 1103500665357533196) (lf 120959836651660) (lf 120959836651660)) (node (lf 7315742765) (lf 1044953873154637912) (lf 7315742765) (lf 7315742765))) (node (node (lf 1243008891726479364) (lf 12214255627) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 3959840803) (lf 126456320278586) (lf 3959840803) (lf 3959840803)) (node (lf 53332287348821) (lf 1103509464806129726) (lf 53332287348821) (lf 53332287348821)) (lf 16712130791)) (node (node (lf 103914386186389) (lf 1117015860944044043) (lf 103914386186389) (lf 103914386186389)) (node (lf 34638576148527) (lf 1026920777310191670) (lf 34638576148527) (lf 34638576148527)) (node (lf 105784551419033653416149022) (lf 8560145011103226118156) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3227927)) (node (node (lf 2886000675) (lf 1026906483659030556) (lf 2886000675) (lf 2886000675)) (node (lf 15369543875) (lf 8634058121173113978952) (lf 15369543875) (lf 15369543875)) (node (lf 61029942616103) (lf 7305793446681575456800) (lf 61029942616103) (lf 61029942616103)) (lf 3195205)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293521) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125355869642884) (lf 14630469672) (lf 125355869642884) (lf 125355869642884)) (node (lf 126457260597442) (lf 8634058127770183745620) (lf 126457260597442) (lf 126457260597442)) (node (lf 9076870068535266394278) (lf 1071957877390688292) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 647179) (lf 3473785) (lf 647179) (lf 647179)) (node (lf 846771849111306380) (lf 864785692227010604) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16040845519) (lf 1103503964563554326) (lf 16040845519) (lf 16040845519)) (lf 16040911055)) (node (node (lf 1237141) (lf 16643981323) (lf 1237141) (lf 1237141)) (node (lf 100617327796375) (lf 14227783764) (lf 100617327796375) (lf 100617327796375)) (node (lf 16711950553) (lf 6493920523659648335884) (lf 16711950553) (lf 16711950553)) (lf 893021)) (node (node (lf 4228112411) (lf 8264916049926136627228) (lf 4228112411) (lf 4228112411)) (node (lf 35738356162593) (lf 8412670162993851039802) (lf 35738356162593) (lf 35738356162593)) (node (lf 12986944727638820388896) (lf 8191075026037589147668) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3211559))) (node (node (node (lf 2483200005) (lf 3359067) (lf 2483200005) (lf 2483200005)) (node (lf 57727649128485) (lf 954873077803057192) (lf 57727649128485) (lf 57727649128485)) (node (lf 119310502125765) (lf 1035953265466703958) (lf 119310502125765) (lf 119310502125765)) (node (lf 13282196222757368004680) (lf 7305703377987562766374) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 2214731789) (lf 981870490002604060) (lf 2214731789) (lf 2214731789)) (node (lf 16040468655) (lf 9150539918246993887276) (lf 16040468655) (lf 16040468655)) (node (lf 14698569923) (lf 134702523777060) (lf 14698569923) (lf 14698569923)) (lf 811059)) (node (node (lf 1269787) (lf 1026922978950807610) (lf 1269787) (lf 1269787)) (node (lf 34638576050203) (lf 128657491050586) (lf 34638576050203) (lf 34638576050203)) (node (lf 999920078253867162) (lf 828747003226963980) (lf 999920078253867162) (lf 999920078253867162)) (lf 3187075)) (node (node (lf 1318945) (lf 136349911810076) (lf 1318945) (lf 1318945)) (node (lf 869299194036617376) (lf 8043735284817523802176) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15369789635) (lf 6125039693076896153626) (lf 15369789635) (lf 15369789635)) (lf 3522861))) (node (node (node (lf 1187973) (lf 3375461) (lf 1187973) (lf 1187973)) (node (lf 129205167055019) (lf 126450683002920) (lf 129205167055019) (lf 129205167055019)) (node (lf 15772278987) (lf 9150639028225121796196) (lf 15772278987) (lf 15772278987)) (node (lf 109412288176133265261609002) (lf 1044936280029069354) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 10134659219) (lf 126453166161960) (lf 10134659219) (lf 10134659219)) (node (lf 11215908654132681310224) (lf 123157516910646) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 9003002018649834406036) (lf 1103500667370799146) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 958549)) (node (node (lf 8043618172539877081226) (lf 1008922874092453972) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 855786745484361882) (lf 900819986804178998) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1843421) (lf 828752500785184780) (lf 1843421) (lf 1843421)) (lf 3211535)) (node (node (lf 15100813469) (lf 8043681221830785957916) (lf 15100813469) (lf 15100813469)) (node (lf 1613893) (lf 8265096218100487585864) (lf 1613893) (lf 1613893)) (node (lf 107598678076773038304034852) (lf 828755800259641370) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3522875))) (node (node (node (lf 9887580933094851559428) (lf 3539307) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11068532859376786292748) (lf 116559775957036) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14765555852) (lf 1103472078591655956) (lf 14765555852) (lf 14765555852)) (node (lf 13503516619794991923246) (lf 891820483728162884) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 117108525670547) (lf 12885426187) (lf 117108525670547) (lf 117108525670547)) (node (lf 12282388627) (lf 116561118134336) (lf 12282388627) (lf 12282388627)) (node (lf 66526963769431) (lf 1103503967784779846) (lf 66526963769431) (lf 66526963769431)) (lf 16577781943)) (node (node (lf 103914654638229) (lf 1117018061242564708) (lf 103914654638229) (lf 103914654638229)) (node (lf 106115691405495) (lf 9150566945342316298294) (lf 106115691405495) (lf 106115691405495)) (node (lf 15101321435) (lf 6125012668180596998164) (lf 15101321435) (lf 15101321435)) (lf 3195163)) (node (node (lf 15235063971) (lf 8486484144393913319452) (lf 15235063971) (lf 15235063971)) (node (lf 125908377215173) (lf 8634085142770878251080) (lf 125908377215173) (lf 125908377215173)) (node (lf 108203214782563847118798918) (lf 6272640672762163413028) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3162439))))) (node (node (node (node (node (lf 155653) (lf 3342663) (lf 155653) (lf 155653)) (node (lf 15235113123) (lf 9150593952646429409308) (lf 15235113123) (lf 15235113123)) (node (lf 125908377182341) (lf 8634112164368642523208) (lf 125908377182341) (lf 125908377182341)) (node (lf 128108608643239) (lf 7305676355290286866468) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 10537279629) (lf 3482023) (lf 10537279629) (lf 10537279629)) (node (lf 97318390292621) (lf 126455380754476) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449747535) (lf 134700107169812) (lf 7449747535) (lf 7449747535)) (node (lf 16040943791) (lf 1044942872669454404) (lf 16040943791) (lf 16040943791))) (node (node (lf 954848892909928580) (lf 14227767307) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 34638307680295) (lf 126456722931776) (lf 34638307680295) (lf 34638307680295)) (node (lf 66526963769417) (lf 134705744511056) (lf 66526963769417) (lf 66526963769417)) (lf 1693419988130267224)) (node (node (lf 8117288054694580748428) (lf 900805692213231644) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12953575599) (lf 8634103147273783115830) (lf 12953575599) (lf 12953575599)) (node (lf 14967070879) (lf 7305604288900155785236) (lf 14967070879) (lf 14967070879)) (lf 3391773))) (node (node (node (lf 1204363) (lf 3473749) (lf 1204363) (lf 1204363)) (node (lf 88859811084653856798556166) (lf 16643981352) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 48933166964805) (lf 8634103163766457532500) (lf 48933166964805) (lf 48933166964805)) (node (lf 1908841) (lf 7453376408669798318116) (lf 1908841) (lf 1908841))) (node (node (lf 1302673) (lf 3375485) (lf 1302673) (lf 1302673)) (node (lf 4228259887) (lf 900814489246040108) (lf 4228259887) (lf 4228259887)) (node (lf 1513262256791027728) (lf 1103500666297057306) (lf 1513262256791027728) (lf 1513262256791027728)) (lf 1949872)) (node (node (lf 1515671) (lf 100064886964278) (lf 1515671) (lf 1515671)) (node (lf 9076653869361651925158) (lf 128657088397396) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 104576584825608357357961290) (lf 7453151215494289850380) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 16376365244)) (node (node (lf 10805829787) (lf 100066027552796) (lf 10805829787) (lf 10805829787)) (node (lf 106115691421881) (lf 8486529196882861523002) (lf 106115691421881) (lf 106115691421881)) (node (lf 123709958095064) (lf 1044936278552674324) (lf 123709958095064) (lf 123709958095064)) (lf 3457321))) (node (node (node (lf 1351813) (lf 3539291) (lf 1351813) (lf 1351813)) (node (lf 58827831861283) (lf 1035937872303685672) (lf 58827831861283) (lf 58827831861283)) (node (lf 15638012103) (lf 8634085152666482901082) (lf 15638012103) (lf 15638012103)) (node (lf 16712016103) (lf 101166210482214) (lf 16712016103) (lf 16712016103))) (node (node (lf 5436219409) (lf 1138728) (lf 5436219409) (lf 5436219409)) (node (lf 16040452263) (lf 9150593961442522431532) (lf 16040452263) (lf 16040452263)) (node (lf 46734814781461) (lf 134702523793446) (lf 46734814781461) (lf 46734814781461)) (lf 2007251)) (node (node (lf 102815008792731) (lf 1026926277485690944) (lf 102815008792731) (lf 102815008792731)) (node (lf 105016045559979) (lf 136354475212896) (lf 105016045559979) (lf 105016045559979)) (node (lf 6241869909) (lf 693631313797922828) (lf 6241869909) (lf 6241869909)) (lf 3318163)) (node (node (lf 10625612834976808796176) (lf 8264961085922410414108) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 5033746499) (lf 1026926274868330560) (lf 5033746499) (lf 5033746499)) (node (lf 15772442819) (lf 7305631313796454940698) (lf 15772442819) (lf 15772442819)) (lf 3326257))) (node (node (node (lf 106507) (lf 3539301) (lf 106507) (lf 106507)) (node (lf 8633913990596238000266) (lf 1117012562409111592) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 129207314768067) (lf 1103466580496564236) (lf 129207314768067) (lf 129207314768067)) (node (lf 131407411765419) (lf 972885284000301124) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 12013723795) (lf 837764098019508268) (lf 12013723795) (lf 12013723795)) (node (lf 12953460909) (lf 105565599039546) (lf 12953460909) (lf 12953460909)) (node (lf 52232775720983) (lf 134703463465030) (lf 52232775720983) (lf 52232775720983)) (lf 8121147495)) (node (node (lf 15944730714125) (lf 128652189450326) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953559197) (lf 954863182332723254) (lf 12953559197) (lf 12953559197)) (node (lf 1826911) (lf 828755799320117260) (lf 1826911) (lf 1826911)) (lf 3178773)) (node (node (lf 15100813457) (lf 954848888681562140) (lf 15100813457) (lf 15100813457)) (node (lf 11953868501719538221060) (lf 1008916274136924232) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1099005867797004484) (lf 7969885237237047148570) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3408193)))) (node (node (node (node (lf 548871) (lf 3244363) (lf 548871) (lf 548871)) (node (lf 10773348923200854310916) (lf 1026915279751708712) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 98530627489893313900199942) (lf 1008922871206690900) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 128108608413863) (lf 7305703376888051138596) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 11610988677) (lf 3473779) (lf 11610988677) (lf 11610988677)) (node (lf 103915728511141) (lf 8412535047308448284716) (lf 103915728511141) (lf 103915728511141)) (node (lf 6375989319) (lf 1103512760522489876) (lf 6375989319) (lf 6375989319)) (node (lf 1958095) (lf 1044943972181082182) (lf 1958095) (lf 1958095))) (node (node (lf 10256777044239291965446) (lf 15033524320) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 11437512784544503578662) (lf 13422477384) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 136904298930389) (lf 1103509466953613406) (lf 136904298930389) (lf 136904298930389)) (lf 1121531563521802424)) (node (node (lf 8117414157133615890572) (lf 1116978477548240924) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12819325111) (lf 8265006138411358617658) (lf 12819325111) (lf 12819325111)) (node (lf 53332690018337) (lf 6272613642368306118676) (lf 53332690018337) (lf 53332690018337)) (lf 3178785))) (node (node (node (lf 1597587) (lf 3424599) (lf 1597587) (lf 1597587)) (node (lf 126455515504802) (lf 900822184887795752) (lf 126455515504802) (lf 126455515504802)) (node (lf 57730333745223) (lf 1035947767908483158) (lf 57730333745223) (lf 57730333745223)) (node (lf 66527500755017) (lf 8560181053094384680996) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1433739) (lf 3473789) (lf 1433739) (lf 1433739)) (node (lf 7449468971) (lf 8486403088396713525292) (lf 7449468971) (lf 7449468971)) (node (lf 6107619411) (lf 134702523744288) (lf 6107619411) (lf 6107619411)) (lf 974947)) (node (node (lf 1777813) (lf 1026920779927552054) (lf 1777813) (lf 1777813)) (node (lf 9076653868811560468630) (lf 15301640278) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610379350171) (lf 8559955859918876213260) (lf 122610379350171) (lf 122610379350171)) (lf 16040845503)) (node (node (lf 10671579287) (lf 116558702215196) (lf 10671579287) (lf 10671579287)) (node (lf 106115691323553) (lf 900825484362317888) (lf 106115691323553) (lf 106115691323553)) (node (lf 123709823844512) (lf 6051225692985136201750) (lf 123709823844512) (lf 123709823844512)) (lf 3244331))) (node (node (node (lf 13221601413) (lf 3342687) (lf 13221601413) (lf 13221601413)) (node (lf 102816082665643) (lf 1008922871206674472) (lf 102816082665643) (lf 102816082665643)) (node (lf 15638143177) (lf 8634112174264247173210) (lf 15638143177) (lf 15638143177)) (node (lf 136904835899593) (lf 1071957877524906022) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1319057) (lf 105562444922920) (lf 1319057) (lf 1319057)) (node (lf 35737416622121) (lf 9150638997438796218412) (lf 35737416622121) (lf 35737416622121)) (node (lf 102762974726248130400632900) (lf 91267720151078) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 2023603)) (node (node (lf 120409073885339) (lf 981894679258415176) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015911276699) (lf 128658296356966) (lf 105015911276699) (lf 105015911276699)) (node (lf 6241820701) (lf 828750301761896460) (lf 6241820701) (lf 6241820701)) (lf 3383707)) (node (node (lf 106113677910173) (lf 7822284264148849655836) (lf 106113677910173) (lf 106113677910173)) (node (lf 15235326147) (lf 8634085138372831739968) (lf 15235326147) (lf 15235326147)) (node (lf 57731139264581) (lf 6272631660065350516762) (lf 57731139264581) (lf 57731139264581)) (lf 3473719))) (node (node (node (lf 1155211) (lf 3457383) (lf 1155211) (lf 1155211)) (node (lf 26941055131661) (lf 1035953265466703912) (lf 26941055131661) (lf 26941055131661)) (node (lf 14832722061) (lf 134702523580428) (lf 14832722061) (lf 14832722061)) (node (lf 130857655943338) (lf 1044943977549987910) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 7748434236364146507923) (lf 1053936880133685292) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1466419) (lf 119859250413626) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215151126) (lf 134705745166440) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 7986798647)) (node (node (lf 10478164980977407000588) (lf 1117012563684425818) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 35738356244535) (lf 9150539923744552026166) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332690001999) (lf 7010555458514021908492) (lf 53332690001999) (lf 53332690001999)) (lf 3326229)) (node (node (lf 1335331) (lf 9150539909450900865052) (lf 1335331) (lf 1335331)) (node (lf 117111478853827) (lf 8265123239698251857992) (lf 117111478853827) (lf 117111478853827)) (node (lf 1099005867796758692) (lf 828759099197227040) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3522881)))) (node (node (node (node (lf 286739) (lf 3211601) (lf 286739) (lf 286739)) (node (lf 125355869642914) (lf 13422362664) (lf 125355869642914) (lf 125355869642914)) (node (lf 127007486189767) (lf 1117009263874195540) (lf 127007486189767) (lf 127007486189767)) (node (lf 135805726941351) (lf 101166076264484) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 139271) (lf 3408249) (lf 139271) (lf 139271)) (node (lf 846773498580123812) (lf 8412553061706957799468) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 16040714443) (lf 1103490770423824406) (lf 16040714443) (lf 16040714443)) (lf 131407411994799)) (node (node (lf 12282224791) (lf 15704342535) (lf 12282224791) (lf 12282224791)) (node (lf 101717107859607) (lf 126457259802696) (lf 101717107859607) (lf 101717107859607)) (node (lf 16711885013) (lf 6051198665889813790732) (lf 16711885013) (lf 16711885013)) (lf 1007675)) (node (node (lf 4228128799) (lf 7822194192156302082076) (lf 4228128799) (lf 4228128799)) (node (lf 12819292319) (lf 8265042167208377647162) (lf 12819292319) (lf 12819292319)) (node (lf 12986944728738600517712) (lf 7305631310497920057364) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3326241))) (node (node (node (lf 1409392645) (lf 3211609) (lf 1409392645) (lf 1409392645)) (node (lf 26940786663461) (lf 900825483422728232) (lf 26940786663461) (lf 26940786663461)) (node (lf 57730333810761) (lf 1035951066443415638) (lf 57730333810761) (lf 57730333810761)) (node (lf 66527500738601) (lf 8781695104366632828964) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1695919) (lf 10469212171) (lf 1695919) (lf 1695919)) (node (lf 11879702699) (lf 8265096202707324796972) (lf 11879702699) (lf 11879702699)) (node (lf 14698586323) (lf 1103509462792863776) (lf 14698586323) (lf 14698586323)) (lf 1007699)) (node (node (lf 14564139169) (lf 102263910219834) (lf 14564139169) (lf 14564139169)) (node (lf 16711688377) (lf 123159932829786) (lf 16711688377) (lf 16711688377)) (node (lf 122610245001371) (lf 6125012663782550487052) (lf 122610245001371) (lf 122610245001371)) (lf 15973728446)) (node (node (lf 14966579351) (lf 125354795368476) (lf 14966579351) (lf 14966579351)) (node (lf 869299194305118384) (lf 8486403099391829803072) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7181492323) (lf 972878684648833046) (lf 7181492323) (lf 7181492323)) (lf 3391789))) (node (node (node (lf 188423) (lf 3490145) (lf 188423) (lf 188423)) (node (lf 129205167038635) (lf 119852807929896) (lf 129205167038635) (lf 129205167038635)) (node (lf 12175328513094792527882) (lf 8634103170363527299168) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 61030211084331) (lf 828759099868315690) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 1543675923) (lf 123151745089547) (lf 1543675923) (lf 1543675923)) (node (lf 91880723694654925561987088) (lf 116560447045686) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 119311307530389) (lf 1103512761730449446) (lf 119311307530389) (lf 119311307530389)) (lf 1108019663920054450)) (node (node (lf 6862900449933387776138) (lf 116554004594699) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 855787295844221082) (lf 8043618185729653817398) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1810651) (lf 720652911562194956) (lf 1810651) (lf 1810651)) (lf 3260685)) (node (node (lf 123708011454623) (lf 8486367050803601473564) (lf 123708011454623) (lf 123708011454623)) (node (lf 14161633475) (lf 8634112159970596012096) (lf 14161633475) (lf 14161633475)) (node (lf 107598678076773038304280612) (lf 8560027925209495666714) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3440955))) (node (node (node (lf 1155085) (lf 3391851) (lf 1155085) (lf 1155085)) (node (lf 59926672416781) (lf 102266124582956) (lf 59926672416781) (lf 59926672416781)) (node (lf 13557596300) (lf 1103503963892465676) (lf 13557596300) (lf 13557596300)) (node (lf 7315693613) (lf 1071975470918910040) (lf 7315693613) (lf 7315693613))) (node (node (lf 10182981046450943836164) (lf 12214951990) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 3959840787) (lf 128655343566906) (lf 3959840787) (lf 3959840787)) (node (lf 48934106603593) (lf 1103500669115629636) (lf 48934106603593) (lf 48934106603593)) (lf 16712130743)) (node (node (lf 103914386186381) (lf 1117015862219309152) (lf 103914386186381) (lf 103914386186381)) (node (lf 34638576148511) (lf 1035927976699150390) (lf 34638576148511) (lf 34638576148511)) (node (lf 12913153249393756454942) (lf 5682272796012252938260) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3277079)) (node (node (lf 11208532131) (lf 1116978477548617756) (lf 11208532131) (lf 11208532131)) (node (lf 125908377182403) (lf 9150566955237920948296) (lf 125908377182403) (lf 125908377182403)) (node (lf 57731273252903) (lf 882793493264105504) (lf 57731273252903) (lf 57731273252903)) (lf 3227973)))) (node (node (node (node (lf 1138821) (lf 3342673) (lf 1138821) (lf 1138821)) (node (lf 56628540153895) (lf 15033172008) (lf 56628540153895) (lf 56628540153895)) (node (lf 126457663258823) (lf 9150566961834990714964) (lf 126457663258823) (lf 126457663258823)) (node (lf 8781695141208057757862) (lf 8560145024297365651492) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 385055) (lf 3506553) (lf 385055) (lf 385055)) (node (lf 846773498580074636) (lf 8412580083304722071596) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 12396644407632502259728) (lf 1103509462121775126) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 16040911023)) (node (node (lf 14563860629) (lf 16644137080) (lf 14563860629) (lf 14563860629)) (node (lf 105015642742935) (lf 119860995244116) (lf 105015642742935) (lf 105015642742935)) (node (lf 16711885001) (lf 828743704692031500) (lf 16711885001) (lf 16711885001)) (lf 1711434936395595868)) (node (node (lf 6375596059) (lf 8412490002516081475612) (lf 6375596059) (lf 6375596059)) (node (lf 175926223028272) (lf 1026922976333447226) (lf 175926223028272) (lf 175926223028272)) (node (lf 123710025212121) (lf 7305649324896429572116) (lf 123710025212121) (lf 123710025212121)) (lf 3227943))) (node (node (node (lf 4630683653) (lf 3391835) (lf 4630683653) (lf 4630683653)) (node (lf 10920940892388331929636) (lf 109956934729768) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 128106595147973) (lf 1117018059967332438) (lf 128106595147973) (lf 128106595147973)) (node (lf 13282128667113555558440) (lf 855785095410728998) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 3288473613) (lf 1008892087766876188) (lf 3288473613) (lf 3288473613)) (node (lf 11745452199) (lf 1026915279752052780) (lf 11745452199) (lf 11745452199)) (node (lf 14698569875) (lf 1103486373316771876) (lf 14698569875) (lf 14698569875)) (lf 679987)) (node (node (lf 50031738724379) (lf 1035930178205564986) (lf 50031738724379) (lf 50031738724379)) (node (lf 11585104751532957909034) (lf 136354072559706) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 999920078253801626) (lf 7010456379322219577356) (lf 999920078253801626) (lf 999920078253801626)) (lf 3195139)) (node (node (lf 35736342749213) (lf 7379517370382741323804) (lf 35736342749213) (lf 35736342749213)) (node (lf 869298094524989600) (lf 8265096213702441074752) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 15369789603) (lf 6272613645666841002010) (lf 15369789603) (lf 15369789603)) (lf 3178801))) (node (node (node (lf 1646725) (lf 3391845) (lf 1646725) (lf 1646725)) (node (lf 129205167022243) (lf 136347495612456) (lf 129205167022243) (lf 129205167022243)) (node (lf 14698504387) (lf 9150639029324633423974) (lf 14698504387) (lf 14698504387)) (node (lf 109412288167125515646877738) (lf 8560181056392919564330) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 10403094675) (lf 128652189450280) (lf 10403094675) (lf 10403094675)) (node (lf 106114751783085) (lf 125356540198966) (lf 106114751783085) (lf 106114751783085)) (node (lf 9002984002601856041108) (lf 1103512761998884906) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 2040053)) (node (node (lf 1286173) (lf 1053958870366240852) (lf 1286173) (lf 1286173)) (node (lf 12953559227) (lf 8043681236124437119030) (lf 12953559227) (lf 12953559227)) (node (lf 15101304989) (lf 7010501415318493364236) (lf 15101304989) (lf 15101304989)) (lf 3244303)) (node (node (lf 106113677893777) (lf 8265042150715703230492) (lf 106113677893777) (lf 106113677893777)) (node (lf 55530236715075) (lf 8412670170690432434248) (lf 55530236715075) (lf 55530236715075)) (node (lf 128108474425541) (lf 7453250302382673575962) (lf 128108474425541) (lf 128108474425541)) (lf 3244351))) (node (node (node (lf 9887652990688889487364) (lf 3162479) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11068532857727317475340) (lf 11543429164) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1695823) (lf 1103473178103300116) (lf 1695823) (lf 1695823)) (node (lf 1648378493358686254) (lf 7969885260326791331908) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 10537312389) (lf 12886040640) (lf 10537312389) (lf 10537312389)) (node (lf 12550824099) (lf 12885606464) (lf 12550824099) (lf 12550824099)) (node (lf 66526426882121) (lf 1103509465343000646) (lf 66526426882121) (lf 66526426882121)) (lf 2039929)) (node (node (lf 103914654638221) (lf 1053968765970890854) (lf 103914654638221) (lf 103914654638221)) (node (lf 12953575611) (lf 8412724203990356328502) (lf 12953575611) (lf 12953575611)) (node (lf 123710025195679) (lf 6272586620770541846548) (lf 123710025195679) (lf 123710025195679)) (lf 3244315)) (node (node (lf 11476983971) (lf 8634058096983858167836) (lf 11476983971) (lf 11476983971)) (node (lf 125907571875973) (lf 9150593976835685220424) (lf 125907571875973) (lf 125907571875973)) (node (lf 108203214782563847118798886) (lf 828753601907441700) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3211591))))) (node (node (node (node (node (lf 286725) (lf 3457353) (lf 286725) (lf 286725)) (node (lf 8338730055520019054755) (lf 8486529180390187106332) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8412670170696942895236) (lf 9150620998433449492552) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 131407277777095) (lf 7969759141945038684196) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 11611021453) (lf 3359091) (lf 11611021453) (lf 11611021453)) (node (lf 103915460059301) (lf 128654404042796) (lf 103915460059301) (lf 103915460059301)) (node (lf 5302214727) (lf 1103500665894404116) (lf 5302214727) (lf 5302214727)) (node (lf 1958119) (lf 8191327254005001420868) (lf 1958119) (lf 1958119))) (node (node (lf 1237015) (lf 704523) (lf 1237015) (lf 1237015)) (node (lf 34638307680279) (lf 128655746220096) (lf 34638307680279) (lf 34638307680279)) (node (lf 12691792317210438565960) (lf 1103503968992739416) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 136904835801273)) (node (node (lf 8117414157133615939732) (lf 954848888546983964) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12953575583) (lf 9150620988537844842550) (lf 12953575583) (lf 12953575583)) (node (lf 1008928926708908190) (lf 693635711844433940) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3473693))) (node (node (node (lf 1335435) (lf 3490133) (lf 1335435) (lf 1335435)) (node (lf 88859811120685952352403462) (lf 900819985864507432) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729259987013) (lf 9150611997831264501844) (lf 57729259987013) (lf 57729259987013)) (node (lf 66527500755045) (lf 891802891542118436) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1433745) (lf 3391869) (lf 1433745) (lf 1433745)) (node (lf 7449485359) (lf 8043681230626878980140) (lf 7449485359) (lf 7449485359)) (node (lf 1728595) (lf 1103509462390210586) (lf 1728595) (lf 1728595)) (lf 15973810352)) (node (node (lf 1777815) (lf 981884783653765174) (lf 1777815) (lf 1777815)) (node (lf 9076653869361651925142) (lf 136353669906516) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 104576584825608357357961242) (lf 666609716033650700) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 16577847519)) (node (node (lf 10805829783) (lf 102265050841116) (lf 10805829783) (lf 10805829783)) (node (lf 106115691421873) (lf 8634103149472806371386) (lf 106115691421873) (lf 106115691421873)) (node (lf 1013431976714764448) (lf 8560181044298291658772) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3522857))) (node (node (node (lf 1613957) (lf 3178845) (lf 1613957) (lf 1613957)) (node (lf 90067113590792198824411146) (lf 1117002666804314152) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 128107668906181) (lf 9150593986731289870426) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638257865) (lf 972878685722574886) (lf 15638257865) (lf 15638257865))) (node (node (lf 1187981) (lf 100059182333963) (lf 1187981) (lf 1187981)) (node (lf 16040583343) (lf 8486529189186280128556) (lf 16040583343) (lf 16040583343)) (node (lf 51133264076869) (lf 855775196920397862) (lf 51133264076869) (lf 51133264076869)) (lf 2007219)) (node (node (lf 120407194837147) (lf 1035933476740448320) (lf 120407194837147) (lf 120407194837147)) (node (lf 105016045559963) (lf 126459138850916) (lf 105016045559963) (lf 105016045559963)) (node (lf 6241869853) (lf 7969687071156861091852) (lf 6241869853) (lf 6241869853)) (lf 3449251)) (node (node (lf 10625756950164884652048) (lf 8412535038512355262492) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 13356277955) (lf 1035933474257289280) (lf 13356277955) (lf 13356277955)) (node (lf 15772442787) (lf 720660608143589402) (lf 15772442787) (lf 15772442787)) (lf 3359031))) (node (node (node (lf 221195) (lf 3359079) (lf 221195) (lf 221195)) (node (lf 8633913991695749628042) (lf 1026943867054456872) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8634058124478159274122) (lf 1103469879031496716) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 129207851638955) (lf 1044942878038360132) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 14161207443) (lf 900814488306286599) (lf 14161207443) (lf 14161207443)) (node (lf 11879686289) (lf 109963645616186) (lf 11879686289) (lf 11879686289)) (node (lf 48934106488855) (lf 16443179088) (lf 48934106488855) (lf 48934106488855)) (lf 8121147479)) (node (node (lf 18143888187405) (lf 1008926172627337306) (lf 18143888187405) (lf 18143888187405)) (node (lf 12684992669) (lf 8043735279319965663286) (lf 12684992669) (lf 12684992669)) (node (lf 53332690034775) (lf 7453250294686092181516) (lf 53332690034775) (lf 53332690034775)) (lf 3195157)) (node (node (lf 15101075617) (lf 8043735265026314502172) (lf 15101075617) (lf 15101075617)) (node (lf 11953940559313576148996) (lf 1026930672914841672) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1099005867797004452) (lf 6272631663363885400096) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3440961)))) (node (node (node (node (lf 155659) (lf 3260747) (lf 155659) (lf 155659)) (node (lf 125905692565667) (lf 12214255656) (lf 125905692565667) (lf 125905692565667)) (node (lf 98531217785703672605851654) (lf 1026937269984608340) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407143526599) (lf 7969786163542802956324) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 11611119757) (lf 3539315) (lf 11611119757) (lf 11611119757)) (node (lf 97318390243469) (lf 8633895976193365557292) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449731143) (lf 1103472078725873686) (lf 7449731143) (lf 7449731143)) (node (lf 1958063) (lf 8560262136579375169606) (lf 1958063) (lf 1958063))) (node (node (lf 84023517546408279781031942) (lf 15301640203) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11437512784544503578646) (lf 119860189937736) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101272277) (lf 5534689831825006821388) (lf 15101272277) (lf 15101272277)) (lf 1121530463204868280)) (node (node (lf 1302559) (lf 94568469331996) (lf 1302559) (lf 1302559)) (node (lf 12819325103) (lf 8412580091001303466042) (lf 12819325103) (lf 12819325103)) (node (lf 53332689952801) (lf 828750302298767380) (lf 53332689952801) (lf 53332689952801)) (lf 3211553))) (node (node (node (lf 1597603) (lf 3473751) (lf 1597603) (lf 1597603)) (node (lf 126456052375714) (lf 102260353220648) (lf 126456052375714) (lf 126456052375714)) (node (lf 48933703852101) (lf 1053962166686400598) (lf 48933703852101) (lf 48933703852101)) (node (lf 66527500754985) (lf 7969903257133114802212) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1695883) (lf 3506557) (lf 1695883) (lf 1695883)) (node (lf 4228243495) (lf 8633977040986658373676) (lf 4228243495) (lf 4228243495)) (node (lf 5839151123) (lf 134700912476192) (lf 5839151123) (lf 5839151123)) (lf 974931)) (node (node (lf 14564139157) (lf 1035927979182309430) (lf 14564139157) (lf 14564139157)) (node (lf 12953526455) (lf 15435874390) (lf 12953526455) (lf 12953526455)) (node (lf 121510733373595) (lf 8781316788803793485836) (lf 121510733373595) (lf 121510733373595)) (lf 16510730462)) (node (node (lf 12819095707) (lf 10469687324) (lf 12819095707) (lf 12819095707)) (node (lf 106115557171377) (lf 8043681241621995257920) (lf 106115557171377) (lf 106115557171377)) (node (lf 1859683) (lf 828747003898052630) (lf 1859683) (lf 1859683)) (lf 3260715))) (node (node (node (lf 11074183301) (lf 3375457) (lf 11074183301) (lf 11074183301)) (node (lf 129204361732267) (lf 1026937269984591912) (lf 129204361732267) (lf 129204361732267)) (node (lf 1044953874296258756) (lf 9150621008329054142554) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16712016073) (lf 7969885243834116915238) (lf 16712016073) (lf 16712016073))) (node (node (lf 1450129) (lf 109960491499560) (lf 1450129) (lf 1450129)) (node (lf 35737416605737) (lf 102266795671606) (lf 35737416605737) (lf 35737416605737)) (node (lf 102762974726248130400632852) (lf 1103500667102363686) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1859795)) (node (node (lf 102815008776339) (lf 1008916277022687304) (lf 102815008776339) (lf 102815008776339)) (node (lf 105015911211163) (lf 136354877866086) (lf 105015911211163) (lf 105015911211163)) (node (lf 12839366271999406669852) (lf 7010483400919983849484) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 3178765)) (node (node (lf 123705863954589) (lf 8043645193033766928412) (lf 123705863954589) (lf 123705863954589)) (node (lf 13624729795) (lf 9150593972437638709312) (lf 13624729795) (lf 13624729795)) (node (lf 57731139018789) (lf 6493992588950267789338) (lf 57731139018789) (lf 57731139018789)) (lf 3522871))) (node (node (node (lf 1269899) (lf 3539303) (lf 1269899) (lf 1269899)) (node (lf 24741897609229) (lf 1117018059967332392) (lf 24741897609229) (lf 24741897609229)) (node (lf 14832672909) (lf 1103490769752735756) (lf 14832672909) (lf 14832672909)) (node (lf 129207784521898) (lf 1071965575314260038) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 1220629) (lf 1116987274916986924) (lf 1220629) (lf 1220629)) (node (lf 3959873587) (lf 123157785346106) (lf 3959873587) (lf 3959873587)) (node (lf 103367511405016791359471638) (lf 134706147819630) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 7986667575)) (node (node (lf 88521223397517) (lf 1026943869671735392) (lf 88521223397517) (lf 88521223397517)) (node (lf 35738356244527) (lf 981884780365398070) (lf 35738356244527) (lf 35738356244527)) (node (lf 53332690001951) (lf 7969786150348663422988) (lf 53332690001951) (lf 53332690001951)) (lf 3162391)) (node (node (lf 2617548835) (lf 981870486714236956) (lf 2617548835) (lf 2617548835)) (node (lf 125907571876035) (lf 8412697192288196706376) (lf 125907571876035) (lf 125907571876035)) (node (lf 1892455) (lf 972878685319921696) (lf 1892455) (lf 1892455)) (lf 3547567)))) (node (node (node (node (lf 548883) (lf 3244369) (lf 548883) (lf 548883)) (node (lf 1026915284114751620) (lf 14227767336) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 113263121064130) (lf 8265123246295321624660) (lf 113263121064130) (lf 113263121064130)) (node (lf 131407143297191) (lf 972878685588357156) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 253963) (lf 3424633) (lf 253963) (lf 253963)) (node (lf 792728653582860428) (lf 8633913990591875072044) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14966972615) (lf 134700241387542) (lf 14966972615) (lf 14966972615)) (lf 16040943823)) (node (node (lf 100615985488019) (lf 15704342539) (lf 100615985488019) (lf 100615985488019)) (node (lf 135802102669479) (lf 128656283091016) (lf 135802102669479) (lf 135802102669479)) (node (lf 136904298930377) (lf 6124985642184786214924) (lf 136904298930377) (lf 136904298930377)) (lf 1007725)) (node (node (lf 6375612447) (lf 774704903586414620) (lf 6375612447) (lf 6375612447)) (node (lf 7084410014100092207262) (lf 8412616119798322495546) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 12986944728738600517664) (lf 720657309608706068) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3326245))) (node (node (node (lf 2483134469) (lf 3227993) (lf 2483134469) (lf 2483134469)) (node (lf 57727112241189) (lf 1026926274868150312) (lf 57727112241189) (lf 57727112241189)) (node (lf 12101532535098123534404) (lf 1053965465221333078) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 57731139051561) (lf 828755801064947750) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 927837191354318986) (lf 10470121500) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 11879702695) (lf 8412670155297269645356) (lf 11879702695) (lf 11879702695)) (node (lf 14295916739) (lf 1103473179177041956) (lf 14295916739) (lf 14295916739)) (lf 1007667)) (node (node (lf 1777849) (lf 981886982677020730) (lf 1777849) (lf 1777849)) (node (lf 136352328261814) (lf 125358956118106) (lf 136352328261814) (lf 136352328261814)) (node (lf 120410684874907) (lf 6272586616372495335436) (lf 120410684874907) (lf 120410684874907)) (lf 135255903944894)) (node (node (lf 14966841503) (lf 126454307012636) (lf 14966841503) (lf 14966841503)) (node (lf 869299194305118368) (lf 9150485886046581620800) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15504023779) (lf 1044936278686892054) (lf 15504023779) (lf 15504023779)) (lf 3457325))) (node (node (node (lf 319495) (lf 3514795) (lf 319495) (lf 319495)) (node (lf 102816082649251) (lf 123151745466408) (lf 102816082649251) (lf 102816082649251)) (node (lf 99740291233317385788735498) (lf 9150621011627589025888) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 61030076604459) (lf 7969786166841337839658) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1812111379) (lf 125351036780555) (lf 1812111379) (lf 1812111379)) (node (lf 11215841098488869093392) (lf 12214517814) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 119311307415701) (lf 1071947979034574886) (lf 119311307415701) (lf 119311307415701)) (lf 991349)) (node (node (lf 8043492070650799079562) (lf 116557561380948) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 855787295844155546) (lf 8412580088802280210486) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 14832853149) (lf 7969714092754625363980) (lf 14832853149) (lf 14832853149)) (lf 3326221)) (node (node (lf 10805813393) (lf 9150449837458353291292) (lf 10805813393) (lf 10805813393)) (node (lf 15235375299) (lf 954873077937373256) (lf 15235375299) (lf 15235375299)) (node (lf 107598678058756990325784612) (lf 828753601236353050) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3473723))) (node (node (node (lf 24740957921293) (lf 3441003) (lf 24740957921293) (lf 24740957921293)) (node (lf 11068262641749675245580) (lf 105564659515436) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14765605004) (lf 1103464382010146836) (lf 14765605004) (lf 14765605004)) (node (lf 1957999) (lf 1044957171689521246) (lf 1957999) (lf 1957999))) (node (node (lf 10537312403) (lf 12482723851) (lf 10537312403) (lf 10537312403)) (node (lf 12550856883) (lf 136351925076026) (lf 12550856883) (lf 12550856883)) (node (lf 66526426882133) (lf 1103509465208782916) (lf 66526426882133) (lf 66526426882133)) (lf 2023655)) (node (node (lf 121506572230797) (lf 1035953267949748324) (lf 121506572230797) (lf 121506572230797)) (node (lf 96111964126363120197550110) (lf 1116992771199778870) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 12913153249393488019486) (lf 6051207677487115059220) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3326231)) (node (node (lf 11476967587) (lf 8265123215508996046876) (lf 11476967587) (lf 11476967587)) (node (lf 14295834821) (lf 8412724213885960978504) (lf 14295834821) (lf 14295834821)) (node (lf 61029808365639) (lf 7969876233336327274528) (lf 61029808365639) (lf 61029808365639)) (lf 3260741)))) (node (node (node (node (lf 1204357) (lf 3375445) (lf 1204357) (lf 1204357)) (node (lf 56628540137507) (lf 15301640232) (lf 56628540137507) (lf 56628540137507)) (node (lf 126457663250626) (lf 8412724220483030745172) (lf 126457663250626) (lf 126457663250626)) (node (lf 9076843046387410583718) (lf 7305793448880598712356) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 647215) (lf 3539321) (lf 647215) (lf 647215)) (node (lf 1433647) (lf 8486367059599694495788) (lf 1433647) (lf 1433647)) (node (lf 1513254010252492816) (lf 1103469879971020826) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 16040927409)) (node (node (lf 1319063) (lf 837769595577647158) (lf 1319063) (lf 1319063)) (node (lf 135802505322663) (lf 123159530176596) (lf 135802505322663) (lf 135802505322663)) (node (lf 1117015867454554312) (lf 7010429357724455305228) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 2007261)) (node (node (lf 4228112407) (lf 8486276978811053899804) (lf 4228112407) (lf 4228112407)) (node (lf 175926223028256) (lf 8412697184591615311930) (lf 175926223028256) (lf 175926223028256)) (node (lf 123710025212065) (lf 7969732111551181389844) (lf 123710025212065) (lf 123710025212065)) (lf 3260711))) (node (node (node (lf 4630814725) (lf 3440987) (lf 4630814725) (lf 4630814725)) (node (lf 1333122667527872548) (lf 981894675969933352) (lf 1333122667527872548) (lf 1333122667527872548)) (node (lf 13490512069) (lf 1117019159478976598) (lf 13490512069) (lf 13490512069)) (node (lf 15638257893) (lf 882806693175001126) (lf 15638257893) (lf 15638257893))) (node (node (lf 5435957261) (lf 1053928084040663068) (lf 5435957261) (lf 5435957261)) (node (lf 12819226795) (lf 8265123224305089069100) (lf 12819226795) (lf 12819226795)) (node (lf 981901281160872082) (lf 1103490771363348516) (lf 981901281160872082) (lf 981901281160872082)) (lf 111830139851395718072385586)) (node (node (lf 85231410240267290920763402) (lf 1053944576715079738) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 11585104751532957909018) (lf 125359358771296) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 990912328639266970) (lf 7231817308207136849932) (lf 990912328639266970) (lf 990912328639266970)) (lf 3219847)) (node (node (lf 53330676293663) (lf 7822239228152575868956) (lf 53330676293663) (lf 53330676293663)) (node (lf 1597507) (lf 9150539929242110165056) (lf 1597507) (lf 1597507)) (node (lf 15772475619) (lf 828750302701420570) (lf 15772475619) (lf 15772475619)) (lf 3211569))) (node (node (node (lf 1646737) (lf 3424613) (lf 1646737) (lf 1646737)) (node (lf 6862972516324592599178) (lf 1026940568519524392) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 15772246211) (lf 134704670924888) (lf 15772246211) (lf 15772246211)) (node (lf 109412288176132714901618730) (lf 972878686393663536) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 12013707411) (lf 136348770959400) (lf 12013707411) (lf 12013707411)) (node (lf 11879702701) (lf 126456051843126) (lf 11879702701) (lf 11879702701)) (node (lf 9003002017000365523092) (lf 134702523875376) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2007269)) (node (node (lf 18143888236565) (lf 1117009265149542484) (lf 18143888236565) (lf 18143888236565)) (node (lf 12685107373) (lf 8265042165009354391606) (lf 12685107373) (lf 12685107373)) (node (lf 1810645) (lf 7305649320498383061004) (lf 1810645) (lf 1810645)) (lf 3260687)) (node (node (lf 123705863938193) (lf 8412616103305648078876) (lf 123705863938193) (lf 123705863938193)) (node (lf 55531042021443) (lf 8486457146985404858440) (lf 55531042021443) (lf 55531042021443)) (node (lf 128108474425509) (lf 765696604417376282) (lf 128108474425509) (lf 128108474425509)) (lf 3309887))) (node (node (node (lf 9887652997286160605194) (lf 3285391) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 11068532859376786243596) (lf 119858310889516) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 5436465227) (lf 1103478675661520916) (lf 5436465227) (lf 5436465227)) (node (lf 16040943847) (lf 8560181070686570725444) (lf 16040943847) (lf 16040943847))) (node (node (lf 14295474325) (lf 13422362631) (lf 14295474325) (lf 14295474325)) (node (lf 12550824083) (lf 119859653066816) (lf 12550824083) (lf 12550824083)) (node (lf 53332287332425) (lf 1103512763877933126) (lf 53332287332425) (lf 53332287332425)) (lf 13872496543863466164312)) (node (node (lf 121506840682637) (lf 1117019160754192486) (lf 121506840682637) (lf 121506840682637)) (node (lf 106115691372719) (lf 8486511180285328752694) (lf 106115691372719) (lf 106115691372719)) (node (lf 15101321423) (lf 828747003763834900) (lf 15101321423) (lf 15101321423)) (lf 3277083)) (node (node (lf 12013854883) (lf 9150566931048665137180) (lf 12013854883) (lf 12013854883)) (node (lf 15369674949) (lf 8486529204579442917448) (lf 15369674949) (lf 15369674949)) (node (lf 108203214755541699262988326) (lf 7969741127546529169444) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3227975))))) (node (node (node (node (node (lf 548869) (lf 3162443) (lf 548869) (lf 548869)) (node (lf 1351717) (lf 8634103132980131954716) (lf 1351717) (lf 1351717)) (node (lf 47834058006599) (lf 9150639012831959007304) (lf 47834058006599) (lf 47834058006599)) (node (lf 131407277777063) (lf 828759099465662500) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 95118293049477) (lf 3391859) (lf 95118293049477) (lf 95118293049477)) (node (lf 95119232770189) (lf 136350985551916) (lf 95119232770189) (lf 95119232770189)) (node (lf 6375989323) (lf 1103503964429336596) (lf 6375989323) (lf 6375989323)) (node (lf 16040911055) (lf 8560262135479863541828) (lf 16040911055) (lf 16040911055))) (node (node (lf 10256632915856606773254) (lf 14630469643) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 30239992635415) (lf 136352327729216) (lf 30239992635415) (lf 30239992635415)) (node (lf 12691900407449987481672) (lf 1103509466550960216) (lf 12691900407449987481672) (lf 12691900407449987481672)) (lf 1121531563521933528)) (node (node (lf 8117414157133615939724) (lf 1008892084880736284) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 105015911309487) (lf 7379562422871689527354) (lf 105015911309487) (lf 105015911309487)) (node (lf 1843297) (lf 7969687075554907602964) (lf 1843297) (lf 1843297)) (lf 3490077))) (node (node (node (lf 1597579) (lf 3359063) (lf 1597579) (lf 1597579)) (node (lf 127005875298467) (lf 1026920777309929512) (lf 127005875298467) (lf 127005875298467)) (node (lf 48933703852103) (lf 9150639019429028773972) (lf 48933703852103) (lf 48933703852103)) (node (lf 57731273498697) (lf 7969885242734605287460) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1695889) (lf 3416479) (lf 1695889) (lf 1695889)) (node (lf 3154468903) (lf 8265042159511796252716) (lf 3154468903) (lf 3154468903)) (node (lf 5839167571) (lf 1103472079396962336) (lf 5839167571) (lf 5839167571)) (lf 1900720)) (node (node (lf 1319061) (lf 1008906381418037302) (lf 1319061) (lf 1319061)) (node (lf 9076626847213796245654) (lf 14630469718) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 104576584825608357357895706) (lf 7969660049559096819724) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 16577847487)) (node (node (lf 12819112095) (lf 105563585773596) (lf 12819112095) (lf 12819112095)) (node (lf 106115691389105) (lf 9150639005135377612858) (lf 106115691389105) (lf 106115691389105)) (node (lf 123709958095008) (lf 999880487445594132) (lf 123709958095008) (lf 123709958095008)) (lf 3162411))) (node (node (node (lf 10000375941) (lf 3277151) (lf 10000375941) (lf 10000375941)) (node (lf 90068884478223274941366282) (lf 116554004594728) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14564270277) (lf 8486529214475047567450) (lf 14564270277) (lf 14564270277)) (node (lf 16712016101) (lf 999900283486847014) (lf 16712016101) (lf 16712016101))) (node (node (lf 10805715085) (lf 100064886702120) (lf 10805715085) (lf 10805715085)) (node (lf 1450033) (lf 9150611975841031946284) (lf 1450033) (lf 1450033)) (node (lf 48933972254741) (lf 1103490771497566246) (lf 48933972254741) (lf 48933972254741)) (lf 2023651)) (node (node (lf 102814874558611) (lf 981894675969933319) (lf 102814874558611) (lf 102814874558611)) (node (lf 103916399583387) (lf 128658162139236) (lf 103916399583387) (lf 103916399583387)) (node (lf 6510321749) (lf 6051252709085342334988) (lf 6510321749) (lf 6510321749)) (lf 3514795)) (node (node (lf 10625756967207516225552) (lf 8412553052910864777244) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 13624713411) (lf 8412724209487914467392) (lf 13624713411) (lf 13624713411)) (node (lf 8634112179769926238370) (lf 7969714100451206758426) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3408183))) (node (node (node (lf 352267) (lf 3408231) (lf 352267) (lf 352267)) (node (lf 1417261) (lf 1035951066443415592) (lf 1417261) (lf 1417261)) (node (lf 14832722117) (lf 1103472078054785036) (lf 14832722117) (lf 14832722117)) (node (lf 130857656139978) (lf 972886383511928902) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 12013756563) (lf 900814492802809900) (lf 12013756563) (lf 12013756563)) (node (lf 12953460881) (lf 116560715481146) (lf 12953460881) (lf 12953460881)) (node (lf 52232641372183) (lf 134704671424600) (lf 52232641372183) (lf 52232641372183)) (lf 8121147447)) (node (node (lf 10478164982626875818004) (lf 1026940571136852058) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 864795044787617948) (lf 8412670160794827784246) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 53332690034767) (lf 7969759128750899150860) (lf 53332690034767) (lf 53332690034767)) (lf 3227925)) (node (node (lf 123708011454609) (lf 8265096193911231774748) (lf 123708011454609) (lf 123708011454609)) (node (lf 11953940565910847266820) (lf 1035937872303800392) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 9003056068993060733092) (lf 828752502127362080) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3473729)))) (node (node (node (node (lf 286731) (lf 3342667) (lf 286731) (lf 286731)) (node (lf 125905692565637) (lf 12482723880) (lf 125905692565637) (lf 125905692565637)) (node (lf 98531217821735768226848774) (lf 1035944469373567060) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131407143526567) (lf 855785095276511268) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 6346382602072256233604) (lf 3252619) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 103915728511117) (lf 7084387488397454164012) (lf 103915728511117) (lf 103915728511117)) (node (lf 13893198023) (lf 1103473178237517846) (lf 13893198023) (lf 13893198023)) (node (lf 16040943847) (lf 1044953867785797712) (lf 16040943847) (lf 16040943847))) (node (node (lf 10671546515) (lf 15301959780) (lf 10671546515) (lf 10671546515)) (node (lf 101717107957927) (lf 123158724870216) (lf 101717107957927) (lf 101717107957927)) (node (lf 136903762026697) (lf 5682263784414951669772) (lf 136903762026697) (lf 136903762026697)) (lf 1007723)) (node (node (lf 2214846491) (lf 7084324429206577840156) (lf 2214846491) (lf 2214846491)) (node (lf 12819325087) (lf 7822320309438543102010) (lf 12819325087) (lf 12819325087)) (node (lf 53332555800609) (lf 7010483405318030360596) (lf 53332555800609) (lf 53332555800609)) (lf 3244321))) (node (node (node (lf 873787397950750852) (lf 3490135) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 126456052433063) (lf 1026922976333217832) (lf 126456052433063) (lf 126456052433063)) (node (lf 57729796874309) (lf 1117012562409111638) (lf 57729796874309) (lf 57729796874309)) (node (lf 57731273269289) (lf 972867685371740196) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 1433759) (lf 3539325) (lf 1433759) (lf 1433759)) (node (lf 7449468967) (lf 9150485875051465343020) (lf 7449468967) (lf 7449468967)) (node (lf 6107586627) (lf 1103500666699710496) (lf 6107586627) (lf 6107586627)) (lf 974899)) (node (node (lf 1515681) (lf 1053942377691824182) (lf 1515681) (lf 1515681)) (node (lf 136902151184567) (lf 15704342614) (lf 136902151184567) (lf 136902151184567)) (node (lf 122610245066955) (lf 5682272791614206427148) (lf 122610245066955) (lf 122610245066955)) (lf 16510730430)) (node (node (lf 14966579355) (lf 119857237147676) (lf 14966579355) (lf 14966579355)) (node (lf 106115557105825) (lf 8265042170506912530496) (lf 106115557105825) (lf 106115557105825)) (node (lf 6913040483) (lf 828753600967917590) (lf 6913040483) (lf 6913040483)) (lf 3309867))) (node (node (node (lf 13221666949) (lf 3408225) (lf 13221666949) (lf 13221666949)) (node (lf 102815948431523) (lf 1035944469373550632) (lf 102815948431523) (lf 102815948431523)) (node (lf 1663051) (lf 9150639022727563657306) (lf 1663051) (lf 1663051)) (node (lf 1117020816129425608) (lf 8560181054193896308774) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 11879587985) (lf 5771689995) (lf 11879587985) (lf 11879587985)) (node (lf 35737416605713) (lf 105565330604086) (lf 35737416605713) (lf 35737416605713)) (node (lf 102762974726248130400518164) (lf 1103503965637296166) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 1859763)) (node (node (lf 120409073901723) (lf 1026930675532202056) (lf 120409073901723) (lf 120409073901723)) (node (lf 102816351084699) (lf 136355146301546) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101305051) (lf 7231844329804901122060) (lf 15101305051) (lf 15101305051)) (lf 3195149)) (node (node (lf 12953329823) (lf 8265006121918684200988) (lf 12953329823) (lf 12953329823)) (node (lf 14161600707) (lf 8486529200181396406336) (lf 14161600707) (lf 14161600707)) (node (lf 59930162274341) (lf 7010501423015074758682) (lf 59930162274341) (lf 59930162274341)) (lf 3359035))) (node (node (node (lf 1400971) (lf 3228009) (lf 1400971) (lf 1400971)) (node (lf 59926403964941) (lf 1117019159478976552) (lf 59926403964941) (lf 59926403964941)) (node (lf 14765605060) (lf 134699570298892) (lf 14765605060) (lf 14765605060)) (node (lf 7315742821) (lf 118759604551760) (lf 7315742821) (lf 7315742821))) (node (node (lf 46731190509587) (lf 12214255623) (lf 46731190509587) (lf 46731190509587)) (node (lf 3691405347) (lf 125356808634426) (lf 3691405347) (lf 3691405347)) (node (lf 1777753) (lf 1103500668712976446) (lf 1777753) (lf 1777753)) (lf 2040055)) (node (node (lf 86322065875085) (lf 1053965467436007520) (lf 86322065875085) (lf 86322065875085)) (node (lf 35738356211759) (lf 1008906378532274230) (lf 35738356211759) (lf 35738356211759)) (node (lf 52232909938767) (lf 972878683977744396) (lf 52232909938767) (lf 52232909938767)) (lf 3211543)) (node (node (lf 2885984291) (lf 1008892084881113116) (lf 2885984291) (lf 2885984291)) (node (lf 14295802051) (lf 8486484168583169130568) (lf 14295802051) (lf 14295802051)) (node (lf 61029942616135) (lf 7305766425083811184672) (lf 61029942616135) (lf 61029942616135)) (lf 3178821)))) (node (node (node (node (lf 548899) (lf 3260753) (lf 548899) (lf 548899)) (node (lf 125355399856260) (lf 704552) (lf 125355399856260) (lf 125355399856260)) (node (lf 1035941177416278210) (lf 8412697198885266473044) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 9076870068535266394310) (lf 999900283352629284) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 385035) (lf 3449251) (lf 385035) (lf 385035)) (node (lf 846773498580123788) (lf 7379562415175108132908) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 16040714439) (lf 1103500666028621846) (lf 16040714439) (lf 16040714439)) (lf 16040943791)) (node (node (lf 100066162565266) (lf 15704612970) (lf 100066162565266) (lf 100066162565266)) (node (lf 105015642841239) (lf 136352864600136) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101272265) (lf 6272559594774731063308) (lf 15101272265) (lf 15101272265)) (lf 1007709)) (node (node (lf 2080595991) (lf 8043555121041219354652) (lf 2080595991) (lf 2080595991)) (node (lf 1581121) (lf 8486403096093294919738) (lf 1581121) (lf 1581121)) (node (lf 12986944728738600452128) (lf 7969714097152671875092) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3162407))) (node (node (node (lf 4630618117) (lf 3277145) (lf 4630618117) (lf 4630618117)) (node (lf 57727649128487) (lf 1035933474257109032) (lf 57727649128487) (lf 57727649128487)) (node (lf 12101532535098593321030) (lf 1117015860944044118) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 66527500509225) (lf 828759099599880230) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1187857) (lf 837755296490422283) (lf 1187857) (lf 1187857)) (node (lf 12819243183) (lf 8634031084182186917932) (lf 12819243183) (lf 12819243183)) (node (lf 14295916691) (lf 792723702625468452) (lf 14295916691) (lf 14295916691)) (lf 811091)) (node (node (lf 972878685320429716) (lf 1008908580441292858) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 1531963) (lf 126458467762266) (lf 1531963) (lf 1531963)) (node (lf 999920078253867210) (lf 6493947545257412608012) (lf 999920078253867210) (lf 999920078253867210)) (lf 3162371)) (node (node (lf 8191210140627843104918) (lf 128653330300956) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 869299194305052832) (lf 954868679890862144) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 15772459235) (lf 6051252716781923729434) (lf 15772459235) (lf 15772459235)) (lf 3506477))) (node (node (node (lf 581639) (lf 3539297) (lf 581639) (lf 581639)) (node (lf 129204361715875) (lf 125351037157416) (lf 129204361715875) (lf 129204361715875)) (node (lf 14698537163) (lf 9150621013826612281444) (lf 14698537163) (lf 14698537163)) (node (lf 109412288176133265261609034) (lf 909828291207708714) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 1812127763) (lf 125353654517800) (lf 1812127763) (lf 1812127763)) (node (lf 11215908654132681342992) (lf 119858981978166) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 9003002018649834406084) (lf 134702523826218) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 958565)) (node (node (lf 8043618172539944263818) (lf 981901276328181844) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 846779546229620890) (lf 7822320307239519846454) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 15101305045) (lf 6272631652368769122316) (lf 15101305045) (lf 15101305045)) (lf 3162383)) (node (node (lf 12953329821) (lf 7822320292945868685340) (lf 12953329821) (lf 12953329821)) (node (lf 8338874188302428700867) (lf 8043735289215570313288) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 107598678076771388835266596) (lf 6494019610548032061466) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3506491))) (node (node (node (lf 80999653353768227677749252) (lf 3457387) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11068532859376786292772) (lf 109962706092076) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 120959836651660) (lf 1103466581033435156) (lf 120959836651660) (lf 120959836651660)) (node (lf 61030076833839) (lf 1071984267011932264) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 14295408787) (lf 12483387450) (lf 14295408787) (lf 14295408787)) (node (lf 12282388643) (lf 109964048269376) (lf 12282388643) (lf 12282388643)) (node (lf 53332287348809) (lf 1103500669249847366) (lf 53332287348809) (lf 53332287348809)) (lf 2023607)) (node (node (lf 88521223348365) (lf 1053967666459263076) (lf 88521223348365) (lf 88521223348365)) (node (lf 11732412989545260630046) (lf 8412697182392592056374) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 123710025195727) (lf 6051225691885624573972) (lf 123710025195727) (lf 123710025195727)) (lf 3162395)) (node (node (lf 12013838499) (lf 8412697168098940895260) (lf 12013838499) (lf 12013838499)) (node (lf 15369576645) (lf 8486511190180933402696) (lf 15369576645) (lf 15369576645)) (node (lf 61029808136231) (lf 8191237162221244547104) (lf 61029808136231) (lf 61029808136231)) (lf 3342661)))) (node (node (node (node (lf 1335429) (lf 3391829) (lf 1335429) (lf 1335429)) (node (lf 56628540203047) (lf 15435874344) (lf 56628540203047) (lf 56628540203047)) (node (lf 1646665) (lf 9150593983432754987092) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266164902) (lf 882795692287361060) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 81605370723245044590002182) (lf 3187075) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3288719403) (lf 8633941012189639344172) (lf 3288719403) (lf 3288719403)) (node (lf 1513262256791076880) (lf 765696606900404250) (lf 1513262256791076880) (lf 1513262256791076880)) (lf 1949928)) (node (node (lf 12416458903) (lf 900819990360948790) (lf 12416458903) (lf 12416458903)) (node (lf 135801968320663) (lf 125358553464916) (lf 135801968320663) (lf 135801968320663)) (node (lf 1794139) (lf 7231790286609372577804) (lf 1794139) (lf 1794139)) (lf 2007229)) (node (node (lf 6375596055) (lf 8633850931400998748188) (lf 6375596055) (lf 6375596055)) (node (lf 1441187619047604256) (lf 8634058113476532584506) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 123710025179297) (lf 828753600833699860) (lf 123710025179297) (lf 123710025179297)) (lf 3309863))) (node (node (node (lf 1155205) (lf 3473755) (lf 1155205) (lf 1155205)) (node (lf 1400875) (lf 1008916274136809512) (lf 1400875) (lf 1400875)) (node (lf 128107668906183) (lf 1117021358502264918) (lf 128107668906183) (lf 128107668906183)) (node (lf 136904835916005) (lf 891813892429758502) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 3288604689) (lf 1116978478823964700) (lf 3288604689) (lf 3288604689)) (node (lf 16040452267) (lf 8634058105779951190060) (lf 16040452267) (lf 16040452267)) (node (lf 1744981) (lf 1103500666968145956) (lf 1744981) (lf 1744981)) (lf 2023669)) (node (node (lf 85232590831888008332066826) (lf 1116994971498381370) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 11585104751532957843482) (lf 126458870415456) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1810525) (lf 7305604284502109274124) (lf 1810525) (lf 1810525)) (lf 3227907)) (node (node (lf 53330676293661) (lf 819740899860201500) (lf 53330676293661) (lf 53330676293661)) (node (lf 4765294659) (lf 981890277923536960) (lf 4765294659) (lf 4765294659)) (node (lf 15504007363) (lf 7010483408616565243930) (lf 15504007363) (lf 15504007363)) (lf 3244337))) (node (node (node (lf 13422952580) (lf 3457381) (lf 13422952580) (lf 13422952580)) (node (lf 8633859947400709554314) (lf 1035947767908483112) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15772377291) (lf 1103463281961631756) (lf 15772377291) (lf 15772377291)) (node (lf 131407411962059) (lf 972881985465417790) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 14161191059) (lf 11543085067) (lf 14161191059) (lf 14161191059)) (node (lf 12953460911) (lf 128655075131446) (lf 12953460911) (lf 12953460911)) (node (lf 9003002018649834291348) (lf 134702926594110) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 2007253)) (node (node (lf 18143888236557) (lf 119856096297046) (lf 18143888236557) (lf 18143888236557)) (node (lf 12685107357) (lf 8412616117599299239990) (lf 12685107357) (lf 12685107357)) (node (lf 14832803997) (lf 7969732107153134878732) (lf 14832803997) (lf 14832803997)) (lf 3293455)) (node (node (lf 123708011454621) (lf 8486403079600620503068) (lf 123708011454621) (lf 123708011454621)) (node (lf 55531042054213) (lf 8634031099575349706824) (lf 55531042054213) (lf 55531042054213)) (node (lf 125909316706469) (lf 8191120065332397817882) (lf 125909316706469) (lf 125909316706469)) (lf 3350935))) (node (node (node (lf 9731940485) (lf 3309935) (lf 9731940485) (lf 9731940485)) (node (lf 97318390292645) (lf 123156845821996) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436465223) (lf 134702523645972) (lf 5436465223) (lf 5436465223)) (node (lf 1958123) (lf 972885277557784644) (lf 1958123) (lf 1958123))) (node (node (lf 14295408773) (lf 13422362635) (lf 14295408773) (lf 14295408773)) (node (lf 837769598262853778) (lf 123158187999296) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 66526963769429) (lf 134704670638160) (lf 66526963769429) (lf 66526963769429)) (lf 1693419988264583272)) (node (node (lf 103914386137229) (lf 1117021359777448042) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115691372703) (lf 9150593966940080570422) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101321375) (lf 7010456383720266088468) (lf 15101321375) (lf 15101321375)) (lf 3326235)) (node (node (lf 15235080355) (lf 8412724189696705167388) (lf 15235080355) (lf 15235080355)) (node (lf 14295801989) (lf 8634103157169387765832) (lf 14295801989) (lf 14295801989)) (node (lf 108203214782563847118569510) (lf 8560036937906308562980) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3260743))))))
set_option maxRecDepth 524288 in
private def p34905 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x220c3da418386c20a4a0c0c1830e4206023edc1990f523e740e147a9833201541848fa68ee30e6416b47599022127a04fc7ab0f52223c45087710eb2027c084456f9ee61f6a04fc56f013d400e33f87328fbb21243ee50018e420eca407c7df101d1dde44f87769fff034c0834ffd8b9a30c27fdc59109353fe60f982169fef04440754ff583e60852755c06f1d553fce021805e9fe3161c0e34fef807e3fb6322805e8ebb1d7404f4feb82460caa7f4c5170b553f9e066801f1fcb110c02f4fe39ef601ea7f0c58d093d1da643e87689fbf0e640e14fdd80ce3e0a7edc7790ff53f6677286209faf01ac038847488ab0f0c22a4fd590221282404c8a110113f4e03782b301693f4617280b49f9f3dfc23a47c1813e1f04084446580e211927e6c2b501693f2e1cc89c88cf717dc33d475f813e1d7c7e4c84910fe19ea7e3c2b50d451d5e15986a28e73027c39c87568ec31d8404f4fc58c7a085a22ac65508a93f0e2c68ebe9f831d5c04f4fbf9ece088a443c8a7110e1af27dec2e3076d3eee1cc82d89f731634250480d8032027c406873a8f5f21243d74f6f80de3dba3f9c88f0fe53ede10982171f6b07d414b48038fbe200a7bdcf7b013d3ece0fa82109f631d6404f4ebf813e128475f87569f5f0ae434f4fad9f2a0e827d5c0c905d13ea617182968efb07cc3be4fa781ae041a122c33904893e962a084ab0aca14927d1c08d05313e8603382449f3f0b341d047d1914e1f427cecf730f1d3e6e40d87df0ea93e66064828d05d13dfe03580c9051a3dfa7cbc1e50b553e5644a87e49f270ad41144f918dfe3e3e38d8893114e22923d1c8830f451d1e3a388249f1b3bcc2ca483b914e20ea79cc6750d411f3e79c87ce912b225c44a4f8b8ebe027a40fc8a7103d1d2e1cd874b0f9d3e263128ea682ef031c0bb4f79818a3de27c3c247013e20343d447a7913e1e9a7c2c1f10bee08923cdc88f0f353e0e029809f0f8204327c0c8b10f9d1d3e450874e9ecb3d9416a4ead8d7a1c6c75688849ed31af47b488589eff01240474f7d91421ea27bbc0551eed3dee3ab889f0e993de6035803f011d1d6e3ad809e8ffb223c3fe4f7783e2088a3dec3c309ce1042169c07705a61d3c45087bc9eeb1f0404f47418e82027a7b9c88f0ee11f063b8888f0eb51d063a0875c8e871d0c3e04f63809208420bbc06b02ee3d8a3b6c89f0ed91df6160831104511dce43e877c8e831d043b981069ee3065c083477991421de27b7c1f504c91fe644f87f8901b22843ac473d827e1de43be873d0e821d64406809f001611420abc06d02ad3db605182e88f3b1dcc43e879c9ed71e343b2c8a10ec93da64588884843301bc10c4ed380e23b4a3cfc7430f3d21ce45388729ecf1e7c04f87430ebd086615e82608427084c00f821882b301b407081589ecb027c3dd889f0ead3d8e023808e9ec307cc1144f5f878a10627aec021005a0842451c8a30e353d6e03681589eb31a1439747cd8dbe0fd42ae84d68e931d243e64f5783fa07fc3694eff86c6158477f4f558dde3d4e2898f518db60ccc38547478e8e226a7a7c3631e9b1b7c3914f4b810611e27a4c6e30c561bf27a3c13b02cd3c6e78d87ce8e8b22543a287e507353d163518f43858e0e6a39cc7391e83204424e4f3f8dd210242744f3d8db60cc43854f3b8de61b6c197870a9e331b6c78c47e183f200ba3a5c74b0fc13ce63a587e107393cde1ce830d1e6b1f843e2c8b10f893cce2af87229e630d7c7584f2f8a363c52796c35f0db63ac2795c64d0d3d3ca62aa87229e4f06fc1ce4abb89f22aea380c6d50e013c962a987229e47086c185488991121af2410c897104120e641c88b10f013c86377872e8faf210442a87d69e3f22c441c4f1d90723c6e45888909e33190c3834f17819e0ba278ac6db0c9a1c1a789c5250d7a20f444b88889e2313a440e88279162209a787c35306aa0bec12f4f0d9e0a1b4a785c3b71e130b9c783c2df01693c16014802b0b8d3c0e2b0808303ba061a780c203057e097a77fc1db0106061a759c6c11d653bf61b187229df70af412e4ef98576097a77bc55d07fa11ba258c4a909620f8c00c87ef113e1cda77ac55308be11ba779c895112e21422f1c6dd0bc53bc636c84f3094e132a777c1f703ea0d5a776c35306ae01bc0fa82bd04bd3bae0fa828504b93ba624a8eca9dcf0dec1a94ee580e2123c1e684648f2f0b543cb889f0f753b8e1ae83569dc3028c05385849dbf12540d985849dbb0d843914003800e000c000847f084e139420581091db71ffc76cc87d0ee53b5e38d885d112e22a20fcc1f703f21b4a76ac48f08293b4e24884649da31a7c35382b91d9f126405a4ecd8ab211d2765c1a90b093b262ac84788e1b1b6c3864ec78db61bbc3854ec5815e07a2761c0cd00bd3b06224805e9d7f227c4084ebd8e360e6c45288a70fc53aee3618eb98ac23ade1b287229d6b1b0c759c3631d6315843914eaf8a461c6c41c8ead9162228a755c2bf04c13aa60fd825c9d4f1b5437f85d31d4b224c42dc8a710b53a8e2ac87229d4315042924e9f81d2055274ec6d50dce1c0274dc4b5096e00ba74cc71305da0dac19d4e9783f60aec1184e958a821c442b284ab0a453a4e74984f909f62eba749cbab0a062f02748ce9116b2140c5b74e9189f213ec5ae423b843608ea37ec6d50df9) (ReplayFast.packedGroup 6 0x12cc26b5101879a105a87fc85d10e943f636d8eb6a1f7209445250f98c8e178a87bc5410b2943d62a884b309b1424e3379092a1e7207c42d85d10d6e132a878c4b309b943be32485e2a1db12cc1fe84dca1d7140c38050e987f2137a873c0cf0b4606a476850e59116438e43b865aa1c321c43d850df87fa17a286ec2531dc5436e2b18538a1b316dc33350d78d8a1c8a86ac1df0769434e2a9845f0a6d43462aa814b0a71433e2dd802ea19b19d434f50cb91361c02864c8210999431e1fb8478a18b040426e50c38b7616e4017508b8a92422a860c4ff217f132c1ec8478a17b12cc29b4fd185ba3f4285dc35d0e4542062a19080a1731a3434581cd0b4d42de34680b4a16b3e541ce41cd83ba073405a50b38a1a168a858c0fd09b142be1a28722a15b13d484850ab90ee222a854c3690739429e1298668a14b04b40c250a38b6e1792850cf8f0df9427e1298350a13b0dec84c509b85c61a8a84cc67f0e5d425e2878f14a12b07d412f509380d2019c84150919f1e1c02847c1b9076d42363948352a11701940319089837e05a2843cfa5210b20f444a8700a10716c432d5081895214a283fc05510021ff43cf875b001e088a83ec06b018e02d283dc01d042141e6390846ea0ef154c29e5075878a10e420a48458bf621ac422507386720dda838c465078e3b22837c03300a602e483688830eda1d32836c16500ed0dd6151839906e941ae36e8216a0d316f43335067817600dc44b50658ab6062a831c06d20c315f405a505f835603840a9505d8a623a7a82dc5ef0cf1416628b85a8a04b01dc81281c4a0af0334760c0451d8141560ce8309020d414e0a9815701d214da828c0430896017a7d3c5c51f4d183601580dd01be107430686110da50f4637b872c879f0f441e786d28f531564237422186121ea43ce8220875f0ebc391504f851e05fc7bc504d8d161cb2825c2b7019e0eac174504989022152823c1b1016941161d382e8a087206c2504f359e6a0e6a820c6950e5940fe2db85e2a07b19fc335503b8a82221281cc2b905d140de2258136a06b06d41ca5033836a4072818c5bd0cd940be1df840aa05b1a0405a502b86ca0a62814c5ed082d409e0158414a04b1d3c3c6502387921012810c223002e103280fc495083940761628ecea037125420d50198b6e19b280bc7670ea140561e29013892a1052808c81b0945403e0168216a01b16440e2500b85221c8a7ffcf8111453f8e1e284149f831b6c3914f9d8b16138c0e28f9d02111e5e15085f10f2e088a7dfc4e702193eee3ec86bc9f73131c07948af915e0e527c2c3c508393a862f6841c9163157439148af858a1cb2456c3bf081922ae3f5871a915301240638291114f05ec04741c381ae063c3a8874d0ea63dcc3bb8791020e04f40e18301066e0e5c1ca48a1878a101244fc71b07971fac1ce43c987960f24369432989061272169c2a1046602ec01a827105a50c8619086cb0651027e0cf809e8e7b01a439e42d380c60b4a44bc0631fc512c602a8fbe895f12bc258424580ce0912447c4811f7122361518fba88ab01a422a488980ae3e123dec4870f79220e0c88ffe91030134108465d8e1e197232dc70f0cb5196638786588caf1c3c32b45278e22149a291c7110a45175636b85d48baf1b5c2eb413d80ca04f2110c055044101ee031807a848f019c123413f80ca04fa0a0c0650281103602b840c80ef018c03b445380d2114a205c0570815104602b8410881f015c207422580aa0892111c05504450436029810c8213014c084410b80a6042a083c053020d1146034845080f3018c03c407d80c601f2267c6d9099d133636c84cc8493019c12446ff8daa1bfa19dc713067514a638885288a4b1c44292487f8e223a821a0c71306810cfe389833e867b1c4c19e47038daa1c0a265c6d90995176636b85d88ba31b5c2e845d38dae174a43ec897111121a644b88689057225c41547c9912e1f2242ec89710b921ee453888c8f67229c3d94783914e1e0a00cc88f003121be447886e906b223c41a4767911e1d9a42ac89f1f811cde44f8736900f227c43d47ed913e201a3f5c7ed0fd51f663f687d88f731fb43dc47a58fda1e923c4c7ed0f11214e42a885290832154420482f90aa20ba412c85510491e1e42a878690ef220c43b486b910621aa402c8831009217e441885e8e7f22c439f4871916221c2432c8b110c91f7e3ef888090971f7c425481b8fbe206a3fbc7df0fed2126424887e908f21f4423483790fa20da3c8c87d0f211cee450873a8fe322843f8471b915e1c6a452c8ad0e352236452871a911722ac38d488591521c6a35ec88d0d79211644586bc8e7f221435e454d908a153200cc73f00311cee39d80188e6f1cdc00c5009857a19fc1bd82649ee3035c0298f70a00b063c8024fa58e223e92780c06f1e013be60378ef89df701bc77d4eeb80de3baa2f2c6dd0bc90996037826484bb01bc12e425f80de097a130c06f04c13aa60378ea884c701bc13147078db61c1a26cc6df09b1023e035808e8bd71b742f545e78dba179a2f4c6dd0bd1137e36f84de89b71b7c26d44d78dbe135a26ec6df09b91c2636d87088e171b6c3854e9f80da3a7a0aac06d02a9054e03681529e331bc478c4ed5879a3b52761c0431d85401e3c781c2a00b019406a815d02793e9e2e1802e8f6b)) (q (ReplayFast.packedGroup 6 0x4ec48f896f203219b44b685ad0ce63ab248fc2ed0ce23792357c825099501d603a86ae916b157c7a746af9b9222d21b8c56108e901d647086d50e261524357807522d224844518dd71e3e249409d8fa5124501d6357854911c21b5438983a31b7201d4339887b11260dc474e84f912a90dc66dc83a311c21abc36a85490e2601d4339887b11261c6c3ec82ed1bae0dc419e813b1d3a13e44af48db8b0a400a1b8c3691bae36e41d188e10d5e0dc42c380ad015201c403785850e621b1c33643718daa152438980750ce6228c78f82ed0dce056c2c383711bae236c4b491611f4a258a46dc7130ce6228c43882ed015a02a412085b11afe19641b4867506e7161439943718e2619cc451807100da256c12085b1193e1cfc09d84a520ee255a03ac6e70a921b54389807100d60184037806d11b6229443d885311261c0427c807512c640644b0407585da15241208d7f1bb236c46b18e5706e60dc403a815f1bee11f4243859691b701c4035806f0ce2247c80c895b0aba0ff423b46af8a92238436a8713074613fc35788db0dce1c04449887b0ce219cc48fcd8f12ed236e27f85490daa45a443d88930e021b9449148c78cfa1a82357c07100de406427f85490daa1c4c46386af11b601c40379019125e090472c86370c5a247c49685b507ee178a357c07100de406436a87130c4635248b4892f114621ec120887111261bf435586e10d5e19646bf8d4d8cea0da43974d4980e201bc80c86d50e26236e74e88931b7e21ea463c54909fe1b5438988db10f6224c74e88c691b701c403790190ce2236a69dcd8d1afa057c68d4d378a9e35ea1d1c3a31b562382699c06b003601bc0128217053134be035806f052d23de28484d687470e8c47b497b80d601b42af80fd031125d61b1806b00da45fa499ce9d09f224ca46bc07100de19c4339893d203224e245ec5571fad22066c4815f1a250e8e6e483a3025e04a46a488b4875b192402f43a9858e1a8a1d1c3a31b720ccc48d8dc901560094114826700e201ac00d806f04820ea41d38e85075a406433582150d3a19f44408339117a25d446b862511b125d6316863312e922f66b8826d1c352206133802500360854055822900d601b444088c7125618cc1048dd2910322041368da91b9d22066978d33061234ea1d6c92f117a0eb4440855d22d92206035806d1ae635321d4c2410746372405580250452099c038801b00de0ea46ab8d371b9608544409019125e236c45e8d79043625ec31e8d5b8d0a1a826abcdc90482363c1d6c55322c10ea6133806b003600941d483ad0672355c1088d5a875b099c00d802507590e8e09783a29aaf09b41348d6a98ef1b7439143a39b920e8a1d6cd370422372a1d1cc7700d601bc03683ad1aae0e8c6e68d3780d601b413682691a6d0e8e1d188b5027645ac7048d489aaf0e8c1d688b504ce006c01282111b9604ec6ab916b1c130ce46a64d5b9ab609ac704516ba2da375c4844de58482327a6c5c5b10ba535ee038806d0af214ea6a4c06f1af635240af81631b1535266bd806b00de345c0ae8d489aaf01ac0378d5702be379263bc07100da1c8c361916b0a7a22d4484806b00da04ec6318c7702ca32728b0d161117945fe2ad81df030d3ffe25484cc9baf01c403685511f5137262b08dc89b9b34d41388dd69b9701ac037806d1a62372c1358dcc9f5312cc29e4dc986c601ac03681d7030d36ae7d4917c9b5337241848daa9ae735e41848d731b5205946974db98152008c08b4d7980d601b46dc8d7902ca34ca64fc71300de01b41a08c9f1ffd45f61b0806b003601bc0128edd22f741ac14c51798ce209041a0865922ef21dc3ea51759116217c2e84d7b80d601bc0368d351b7605946bd517390ee19628b8c29922df006c0128216a15742ac32c4fa98e4201ac0378fa8a2c304ec4b451598e2621ea6dfc8e10ce2245a6c7c07100de40f26bfc71322b13536035806d1a9a35fa186c6e7061935368b08d8f02c635323e3c7d10f8d35fe6bf8dbe861b0c3438087498e9222728b6c0230036040a8b4c07100de19c43399169125d45ae011801b0dbe040a8b4d0191255459e0eb83b4a2cb01ac036855b03b2061a6a1c16502ba350a864d0c9110943ee87d84caa2c719fc3514d7f9afe059469d516182ba057c68e4d5582c635528afc2bb03f608aa8aec2b522a1456e35586b709d14566338824111463e0419d51578402080c36951559d2a13e42b2883b109e16528a9c067053e3e2a8a8c1f304553a1606783b105d137de06b87c09beb37d42c485911bed37d6742858d1be9453e067914d834e02d28a5c0cf229306a405a5147892e106a8a2c2b30cce097a8a1c2b304fe07d412e5141834e44ca89fc1a7056e0eac1ca513d9d4a1bfa89dc5b10bad44e689680b500da0d5a89bcf8f1d3944d62908450a2670adc1ca5131856e0ba2897c85311493ee601d8fb8a25b01bc15e80b4a257034c06b8d0e8f83014c3e0512980a200ba893c2e106c244960428296a24712342f7840ca24302cc053822b223f007c02f511d8356038408b5101891e44027bac1911eea042a88dc1ad069a0af41ca5119869a3bea88bc37905ea0d4288ac561011a062a889c5af0ba5444625384f10999443e31986fca21b155c26b510b8de6191c384510981b6054a883c6cd0bc5441625987cca207) (q (ReplayFast.packedGroup 6 0x480c740c6d71d013e3e3878e818cde16c48724df59f1e1c0a6f9c6bf0e61369e15f86a29b3313bc6d385890b2237d42638d989b4f369c740858b1be5481e5a4866f169d4816582866f1601480e389870f15e5480627f84f1166147fe657858d1a0947f619a8ce6a3f713f427f8b169b4f131c6d3858b1b2947e627c9090a25f06fc8975025817240927cec1951f39256e312895a88e3375c238480b8782202a464c62d11910b6606182d8a0e70aa4839505b891a416a831c1af20c5088615682208c1b125c3064797846e1e5a8edc6cf23b535563728d54a03b01ac80e5195806a46526b9c19b1ae524d63378934923f154c48f51f7817a01e28a7c2b7229d41b6019906c848b0aa4122488f8182223a446c0bf11191156242845491130aac44447bd80ae1ef247bc55711ed47d62aa91f4a3d315448f451cb88fa472a8ddc1af235d46b606491baa33f00cc8cf51158ac2445289dc66f227544462a391109fdf03147f7488380a6220a7f2c0cd1fc93b9e1ad8ee68a6306bc298505d857a46b264fc03f193d3c060d7905c8cc319847804ea985763aa28fac14b0a7547ce24c82bf016947c624a9074a3df1b2c1a851ed8a12168a8f5c1df126147a60a591d2a3cf0bd419151e58dca1bf2842d0851d29478e1c08d7aa3c318a410486732225477e15a822ea3bb00a400e8216a3b70d4c1ac835d1e013f1e11782c31f8d229e06388a6a3b307cc11651d78da20c9a6a4c1f11a91371e02681029aab13d425384ec9a8b35146aa8dc6a3ab1be42da86168a6303a4298501d818a40728e9c4b30a7147460d79108912f02f424188969e8f15147a351cf8da60f248e6c5c1005d472e1e08450a39318146be4ef983f63be229ac0e90a6a3d6a8e3c03d085e17341f243d187a20e528e2c5c308ba199a8e1c981131a08244d951c18ab63ada5decbbd177613d45e64bbd89e213e45de51bf83ae0d8c1da51bd856a08aa8ddc2832373012c047495b8dc616bc4ad86fe9aff17dc6bf51b78ac2062a8dac55d09b946ce2a184a9099508ce0f68232a3631d14381512fa25e16628d7c53302a946b61a18eea9f4308442f447af9f421ebc8a951ab897a1b4a6a2c16502ba35128d4c5590b55469e0cf91a589ce04228d1c55b0e4546863b380f0a197154c23a482f8dca13a441790caa33f059405c8078a33b03cc3b3877a9aa300cc05c8d50a337178c8ccc6cd09b9465e2b084dca32b09c403d519391321c0a2b8c57110961dd28c8c2411d311d1e3a38702a31f1024726518d8dca1c027bbc1f1096136c61538f76846708cc6d8518b8dde1c1a8c4c191038d1d6642a8758a30f052c17a8352a30b456c2fc4fff8a863ffa8c1c35f0e45460637e917f8e7e22428bdc7470df945b63ff87fd1db21d6c0068108a2d716c433785d2a2d32554327461f8b5e174230dc61f0d8e186a7acc1911a19370e29984749aa305947ac4d3f9a7e370c0b18d509a7f05940ae8d3ea2c314cc2348180a22f117c3335115811a11e2818c72b0d3d405e1e184509bef065c6fb4f5980f2405c079492d8ce624b27a7c4a71e7d3cde1b082e307753c4e379832f0e113a1637787089cb3129c2654e5786663b1a70dc6ef1e2938261b18f24821b08943ce810c9bcb14fc3914dd386ca023414d4dcf86ca44526e6c3691e41372e1bd835b076d0dbe1b7830a9b9310247274dbf8b6a18726dcc71f22f50dd60c983749b630a842584dad832e066479b4da98d9a1b441024d9d84ca097c17a8d9b86ba0d4a6c6c3bf0846102a6bfc2af0445202e23e845107c61fcc4054d7d892e105a6bdc6f70e5d14c62988f5a9af33d5c1144d759e62023a6b9c521028135c6029819f1f1535ae063816d011d355e1ea86d29a930a9c1124c9f818a017a4bfd0b50e0525de0f385a692e7036c7ad496f839a24c24b5c88b10ee195a4b1d0711d99257e1ad911692bb366c6ce84e51ae9256e449885b0ba125662a2871105da04ec7894839907205a249fc35b0e4524f6342893b8dea1cb249cc6e30df924de28787cc926b0f7c499c5b10ba124c62ad85a692471bdc1c087309243069c896491f88be11da320c5b50c8124762db824d0cd123ce1b2808d052d0fb61f683fb005d23b63398209059a09f2471c07100de40c246bce351c82195472548c98436392210acdab00eb01d410a893f0daa247447188d7117624dc49988c9112621ec3878d8f127923262a385411262375c49a421580ea238c48e83a30036009449186ef0e12190c49d8647127208544648209043637ea03ac8bb00ea01c403588bf8aba11d2320c6410bc501d603a892112ba25cc2a388ed11e601c403584750aa615844b588bf0276247c6c7897e92af0da44aac6f51eb124be1388d62925b08242ec49278ac20d8c7e049258de21c22490c6ef07461c2c28983a312421c24038806b004e006c323840508e5248e0558025045111c62a9807100d6248c2228470924701c403580270036191c20284769243193438448e185fe1b4a45ed12f0b2909be28c870a80eb01d41378927117715647eb426f9b720e8c47080751b9224846eb88bb04de22f44b2426f8daa02ac035806f004a01b42a2813b05da1c4c6ec8d391b5a09bc38d87d9067a0c241148dd4917722f445d49219fae238403a8dc90ab214fc17686e70daa1c4c038806f117625642a989650952) (ReplayFast.packedGroup 6 0x4a3c235829923ba0d748f7838f2512055482686cb06ad47be8f78730a52719bc43d49ef89ea27ba948c67512d54a3e947835d036e4a440d69292a5230d749488350a51f0d740db928f25270d5c948c6c521754a3e1ae928502aa00ac8798464a50f3f44943820d05254a3638785b10cde4a2e76b85d2a5133f4489282c50d454a1e7e8802f01160a5a942c35d0aa6115c0db8071221e37cc1c6912492d71c3c2d8866f12d544967e89125016948ae051922aa507029c23252818c6e18ac535527f85021a8a779c5951de61bf2915c155014e00ac2324f8f878e3e3a862c55d07fe4312909c3611f81482e43a885d12653e3e28984d69bdf1b5436b8b48850b157436f8eb7050930d628184fb18690a1603884570966157429c927b241a482c90c86df1dba116c11f844f127a37cc91582850e62484c36386f7083a49e486f8def0daa49fc7c78b0116562cf45778adb136613e40df927ca4ff2c145a089b715e62c5456f81bf0a0649f61b592389bdf2bd44dc8b07162e2d0c5a68b3115c206fc204836b1bdd49ee2ae86df217549e628887cca41f0544127855d241e00bc042927787fe11e292ec35d04964134398846506920e3c1e983d5078e1b4c89c871d010a11e2860c6e523f1207627f90c10e0506de40e81b724b949d60148f5aa4e70fdc88a526d83720e720dbc1b7011a0d942b0926c9f5b3eb4380527189f23032841c66f210549be0e480b4a4db37cc879910f069a44b4935c1d5030d49a635586fca4cf1b7475c526587aa1192860c5611126207c86052639fa21a8a0dbc81d036e4972930c70f0b661b8c4439154a4631564918525f904a218292ed2570e660af4132802d08ca02c484d83d0a4af124c15f9256a4b711941ea83c70bc5496639886f715bd495e132802d08c9495627a850117d1494e1fb8640a4a30f642f1524f864a48f60d580e102a948261b4838b24722b7a8ffc4f5165d455644986fea01318fc2da883f8de2185a0dbc81d089e40240db849323fe156423386a304fe482441f492189f2140c5ea483f847e413449e87330d8e1bdc8af83690bd20cd4917923d107e24848aa89af130226b44da89a30aca086c723524d8b1a1d62924d22109e62ca2904c6ef209947fe1ae90f3a1c641321d6d0f3112506de03883ad036e3f441c79208836f0eb440e846507aa0f4c0db86dd0d4647fc36587271b3506de127881d08ca008410b81b6a3ff1b4c1a48730a21f0e3c6f941b7875a0d7414d846b00e2092c04281b7016924867c78b00836f0d7414d8085036e24846f9483f9362455457f41b7907e0e3c0db4f9581861ce241fc35d036237ca1d6c81d08ca00ac1e383d5201208fc09c834f069a05540d183ad050609fc83885e9243220fa78ec3a11f2a1bfa41fc02b0042040c1e383d507a6113c91784790e3a1b4c370910f107e45544d789ab136226e44d98f1d1301443e5918b39168228845a38b4f1e3b42046cc8f1d221d0eb640e8465005605540518021078e0f54127835d23fe0a6c92483ad0bc5492e3378bc6a4934904232484d9e3e21328aacf8f166a2cf45a48b2b037e4552920c021042d20fe902883f15f147fe1a6835d08d637ca871c6bf0e4520fe57e8b01210216c4871883ea013093c1ae82e312de119401591ff0d464024904cd9b0d961cc28ffc34d02aa068c1db496f89261a8a40ed1ff103922ae15e896e899f13fc267439f91560e7a8ffd2090aa647fa904c07108ae48240468365028a490413282bd057e1cca920c1f51fa20a6a904c553029647fe75d8538903b154c8ff85390d861b243669241103a154c227823f127a1c8c39682850cea2c8c58c8b210b661ba4904865d0bd2179443a83f70c4621a45849245881217e2921c6470bc920768ff9243089e115c2a98539094a1b0c36486cd24822072740c3df1de1207611f893d0e461cc4396828505120da433a92451d0217a42f283d907ee191c40e84cb249247ec59452499de213c4587481d9046207443b8f810cba1ae42d9833b15e13a0611f8e80a17f19343534e818db23a047c78b2b168a13c42d9865d10ea208485f5243a3fe49042a992430a71491e28a85a2a4871b3436486c3094a154c22b92430e6249162d381e31241490e5978b410aa6116c39187310e5a0a04142828909e21a145a586e9248617a42f283d907ee191c2658b15169e209444d8f48a4870af4132801f168e11e435383d9080a19342658a21169e209444d910ea483154c29c86c3217548fe0288478a47b2d044db8b23160a2d3c56f9201247706fc91cd0b51d3948de2009235841e17a2919c87d10e948c60f285a6a45f1b5436c8b24a45b188c37f522ba41a169c0d18153005209947e98da6a453068c05a5227880211e27bac0531ee948963ec8340a1cb1c3c8725223888e04da90dc6d71f1d48460df8166a3ff4844906921b23fd488627e84f11615487e15f86a0a43b07ec15d8264a437007c00e8265015e054a906c0a5014609940148152a3ff48342a9847923fe0fdc02f52198dde1cc290bc0db0205485619a8136a3ff115c906855308f2116c20291ff050211243535213834607a2908c55306ba0d346f9520d8aa6115c042920c9d032cf49018e811681483e125814f0169483614491ff80e2482c6f9cdf30e4532c68ff85890b2232c2905c2bd035a02d2904cb1f1646)))) (q (q (ReplayFast.packedGroup 6 0x1bbc90c910f0e5a0da46218d99160a32dc97348ab836e42142768d99240a15642d385a3037222ac27784930e662d3c9048b04a40b13b449e9299036e36646219204a45719cc43d520596722d1c5428b4f16962b7c3888673258106de84281b6a21f13b48428d9925d142162768d99210906de27681b70ab2366498846af87be1abc499493587be24d4357c6af10c130be2538c2e836f13b40db910f224b366496b510f8dba24fc29f84ed25f242120dbc4ed1b3206dc36d8f310dde1cb433a8df30df624f436c844f25c143ce23283c7005a01c4399872d071a0e3c36586bf04be02d4798922b0d460d5c064872108f137ce2a593049b3313b4038835d260242ec8798df3221e1afc1c6925d224906de27692f5036e3664842c35b06f61ccc8f784930d1a4bcc2324d9989da421497a86d9089e4c549488d989e9715847a54d9989da11941e3802100564bd40db9299127a01c4227872d0d7e3cc4902810325b626344d88d9925514c5627692f5252a06de038835d260206dc88790f31fa1421649e844f167a2d2459a8b4509fe1b8c8428b2aa6273b5c49953118b4e4a54455530f83b224c2986cb4b261718b451045cb8b963ab2621c5430a8e310a984c4fd07be132a983cfa108ca124c95a53058a86151c4fa53038db642ec980c53f0ac24a226b5c559217522ae038846520e2008406388a71aea35ac04786c506ae22ac1a952ff90ba1f9297ec67111494bee25490faa5f3499c94452f784123a9a0dbd289036e23ca97ac5430a8e2cca979c02d04bd4bc6014825ea5df13fc5bd52e98db64a549744a9b8ce22a6a974c55908ca41c439192e90b4d4bb635f86c10c2d4bae249869ea5d3008445352e58ab2168a96bcfa1252a119295ec67525794b4600f8f92a50b029c17486a48c03102431584fb0c0136963778f2e8a5b1b2439844ed89da154c71c8675253224f4942844f14f22c8c5908ad30ce216cc375865710ea2174434852d163e4b445848b19081217e43178a148a5b24f459091e1142913b62a98e390d1a19d4958893d253e115c22d928500e214b436e92d10e4644042769299127a26dc58a8b2f15be2d2c27986ed08124b5c3239219219e0e3c1a28dc7016a1a9c064914f1b4a288296bcb4f1e9218ac44c886b0bfe4b2e10d8a20a1f31024300d2d70e0113b638785530db238e433a92b1253224f422790f9131a26d44d189a9135a19c42d986eb094e1024279865710ea20ac434887d09da0c1c30050f98a96154c36e8723127a440471c868d0cea4ac494c929f08ae116c038844f25ca19c438786d9110a222c44a882110ee195c2d685b3165a2c4c56e8ef125960f6487c8b4ca5cb4a6449e8a8314e229dc53d85b308124b9454386472432433c1c783451b8e02d435380cf019228246d2cd3f0c5e3692972c6eb259618ac96bc89910d617e2296c55325624a1429689b70aa638e433a92b1127a113c4d9898d136a4b742d8865710ea21748f089808a5b4a142964f898b5e1b8c7c44e398e661cb436486bf215e14e2296c52d253224f422b845b25ae2c145a38a8515be2d2c97286ef24321cb41c6841d165e4b9c326869d144208bc58a82cd0436102471c52e796962b7c5428b470d4e084c51091df041218a410d8dfe996f2a145a386730d3a084c5108209059a32dc75e52e58b5e1bac5428673169e189475392e38412288296bc54b0db224f422792d70df61bbc396867525c34b7495ec96b25794b76337867115014b5e296854b0aa64a6449e844f240a168c2779299127a4aa496b52db8e66453c35152a98ce21c3c36c887b110a224c42e92a916922d348f08a22a5533a7495452058e1e152c36c92db160e2bfc5809205160613fc43d8893254d4b6e2a592d70db21c3c2a58671110a217443d88930fc64b6c31192dca5bf2d243138b4ca5bb1a9c34f82c70cea0e844b581bf16794b6e2a592db16862d245a6921b037e444c13483a0a5b71bfc38186e325b313fc59f52d78e1e2a1c5408a8314e219bc96050cf8bd6179420090ce9e870da47a152d58c461a9a938d27118393ebe7d786a6a5a3154c1fb864925a2178c2f5835f02961b3c776510b8662442a969c4f50a022f8a968c3f7259f3de423c50fb8db243ea966c6f3258949ae041926aa11f3c2484752cb8a023a72964c63112694b1e32192c586621c22961c6ef0e594b0637586d70c4a3e4295fc5151e2914b61ad852ca57b1c3c5a28b490b66222c37788770e5a19d432b529b8dc64a6a916d22d0d3d4aee33a86a2a573191434f52b783ca16926abc3d31aad4ad6323869ea56713d427f8c309f4300b40108fa0a52b02cc0539294a5630d7c0a58539255f1b0c39152ad86b60bd41bc8352a52b0ba44b74fa187aa0f1c7d0528586ba4a1429f8df3221e42ec36186bf0a721cb41a69294a55713e44f1489f837e227a954cadb15ba4a9e3128938977b2ef45e052a589ea2ca2951c36907354a862da863d0bc94a7e25d81510a7114b61bd8df30e6214b494ec6cb1dcd4a6e31286fea5330e2c94bc6f70e6120fe321883ea51f18cc510521b9692486c5a7528986ba06dc9429289251e11ac233829705324a5c058846507aa4a6294bc1b706ba4a24947846708d60a5c14c929b252a4a5c34f529b86a21b3c94cc5e3252f1924761529580e2124c1629124a51306dc942835d00e2) (ReplayFast.packedGroup 6 0x13b243fc4a910fd4ce6973814307164a646bd92d38d161612913c6ad21f547ee388870f1831307e2b08089244d2f66166839a92432f648fd892126712fee17d835097b32f649698bfa97b3302c60f84fb17b14cee036802525512fee5fd84f3186d4ce660984f717c14cde27c8b0aa66b13e459353338922124c96153318e221c3c59c532f8dce4cb63728ad49beb1b546fa532b86a60d5403782faa65301b40378354a64f126476542fb85f60bf4017532580da01ac0c44f0f86aa0d4c03786cb1e1d4a7694e9314a6470dec1da4c4f8e221c3c6274f0f86f63c3c1aa9321857e1cba98fc6e50dce2dba98ec0b30b094c6e1a893198cc21b4a98bc0f31ed6071298ac37b0e614c46199870ca3d3157c8f453078abe03f428884dea60b076c1db53038c3a186424b8414a6031b7479851f98dce47e297dc1f904214be609c8528a3d3144c8f452e785ea0e2c1a952d785ea0e2c1a851cf8e224bea564c95b159142be01782fb239d3e3e274882b107922a6023808e836f06dc41f88a902ce06dc36f844f0aba3e3c8578b3916822d1c6f792d721762a1296bc5410e2219cc4518f1f1d2a2cba8f4c0fd09bd42be0db88a9250e157436f90bb25ad38e631890a0915306dc2a890b325ce06dc2a884b30a7247a40b386df250e49e449e92991c7242bc39190bb0cea1b844548b47169e2c545a58b2f0b5e1802908c549242137ae32786a691531b1c1fe85e30bd211e434e88a9066a2d0458289b7150a28840df82cd1bd54bce27c850317d14ba65038673133d059e0b381b725d23e3a94ac4ab0a453e3e36f855d252a11941e98f8ea5d3059c973c1b70dbe12cc2a885390dde42ba94ac93f21764a5294fc6f312d7144c79e4167836e20fc0db855d0dbe42ec4b58b4302ce1c3c5438671036e4a1c59d8541089e4b5c6f788a31e3e3a54598522da09a1192622c6f90b821b4a4fec9fd188a151450149fd8a8215244fe496b8daa059c38781b70dbe113c2ae9287107e3cc485d92d725124b7443d88a311263c7c94f896b0cea1cb4370922ca5c33be41a852db8dbe3cc2903c6cd0d92481a95ec55d011249da954c35706a60af412f529f966a2cf4948ce9516554a2694489b10a8a2cca944c5410a9226ba943c6df0aba24fa90dc6d52121483e2818be4a413157407e84dca40f089c31050a18daa428278ec1bf1e3939e62198431085639e25e6c6cf06a12756277870291573e34380483f8aba42ca0b3c1b70dbe154449f816682d73a9437e416782d6059c0db84b30aa214e409c929f23d201c4227845b08ae0ff426e84ed01da2c1c4dc8b4d241e16cc90d8a87107e2d0c33892110f0a21dc45549d38dee1b4a142cbcd0a9227520b5c167036e05ac259855107fa135c27784ed09ba47a429c927908ae116c38c929f00e2113c907921b050a15244d489b50b664822142cb3f251216cc4498873115505ae0b381b70e1e481c14291e90e1e0ff427684b30aa2135c27792790daa221444a816b13923d244e9416b8e1e1b54452878707fa12cc2a884dd01da14e409c816b00e611e2907c14f06ba483c9434285836e0ff427684b30aa2137407684d709de47a429c92790daa04e4142921b110a229444a8787251248444d48f4913694a2659f8f49161d481e9038166a15f42bc398521b8b4e05dc76452078ce206dc1fe84ed0966154426b84ef24f20a145418a770b661b8c7a4862b113238e443586750bf2102453d44ed8b6a18f42f143d580e63b22142c1b70966154429c845708b6053c94f807106ba0a149434167836e12cc2a8853923d213b41ea8166a24b3b5430d41678272113c54390b3107e26e45a48b07240e37bc3878b43110a229490d81bf10ba1e1c0b3816901da09b426e83d922750f5689283d4a50b16cc300526d89f630c2892c1b7096615448f49279224a26cc4d485b1241324f471c89b50cea1b8c30089aca24b06dc2a887190a92449490481b70966154493c85a30966154426b83d90b62113c58786311266216443888ab9156195a92ec4fb1651482625992790a1a16c42a88b0f127a38e459f92058cea1b8c3008b28a27b082450d499b8cde19c44cd4a9b8cde2a6a1eac4ed036e47a496e83d5136644f449e89b4a27b1c3c9609299134543ce059928487ab13b496e81b70aa2113c1ea8b010daa43ca1eac6d50aa2113c1ea90f3224b42cc59e43d58daa1c3c4528787110a225425985510a7204e494f86df00e2113c90880ed09b2137427783ff07ea3a741ea90f392d622ae33a8e3887ab2c4456d8f4905ea0f545a2483f968615244dc44eda4f606da1eac6f9239d06de0db8b2309da22ac41f930707a942161668ebc907f4c0c45543d5a10a06dc45586db1e6226ac2768b1b0a8a4a2458f86d71dca113c94a846507aa43cc948883ea1e706dc45586db1e6213b458d89ab0a8a4a2494a8b1f0cde1b5c37d844f257a43ca455d0851155443e55885411565305660a85410a8a279a60acc150a9227923a2c69f058e188c3a286fe9b330bd41ac4cb78cde44f44994c438956304a455c1b709da2c9457c88ab188606dc49e8b210b66113c337929b1126227443987eb0cae19d439983690ab249b42d348ab836e2c942768b1b089e2c7449e8b211156310e8928b1e91574a6c449883b1d2a2c620dbc4ed210a44940db9085253224f436c84ed1156)) (q (ReplayFast.packedGroup 6 0x1bcc198826e8e83014c3a04dad831e36b204fc053013d45b6029916ca83b010c3f0541b8dae48aa16dc2e105b602d2a01c54f280550662ac85a6a82f0dec1db82e11e1d16fe2df8414a82b1bbc39682c524311a6e37a869b0e5d504e2bf85a6a823078c85b50b5a16a1bfa85bc68b216d503e22b8536a81b15f4826540b8766502615c914aa80f0e141c180b4a80b079c1db52b78a1a4adaa01c5790b4d4c8e1ad9322a80306fc2a48594a7ff012c02781809cbb19a4754862085a7397470a8d6f05a639129fec06b00e211da9fdc06d00e214f29fcc6c90d9603aa9fbc5b907e6178a702c0a303aa38128e7c543239d4fd630986d2a7e70d8c0ef9064a7e31be430e53ef8d120a5a9dec6f91d364ef29f6c5bb041a1792344c67d0d1209929f5c02f028e4caa9f4c299053617a416e85bb0b6e09929f3cb1d23662cca9f2c29905360b7413253e389de4e6a9f0c68327ae1a8a9efc24104ed2ea65d484f50a022eaa9eec1af03014cfe0dc933ea7930fcc25a84dca4eb0ff427650f38cfa19a272ac49321e5394e036806f06ad24be729892f1c01383693a825c9c0b3d6c0c34d6d80e24f226b3c1b506a5357e6af8e551ada09b47064d5f9abe09a41388d669abf357c1358e04a7b7151c2cc53d9814202ac17453cf81664f3a9ebc2b3057219a29eac5b7254219f48a18668a7a7090419d53d180a2178a463c63d118d3db60578f6ca79f029c17453cd9f4211928fbc03723ed4d4e36781f726a54f2e0d68f5aa0f700a483d53c9878e00ba9e3c109001a21529e2c0d302114f0e171829aa76f4edc54353918da21b3c9c8417582ea1c8a6fbc2c10455310e2738df6985f116c2374c1b988630bc60d53c1828a14e29dfc6f9277b4ec436953bb83723e7a9dcc0e50da54ede57a8241169d2a8655384ff15414ed60b98722a7630bdc9d853b3955e2b0c27e8ab8a4c31b5493053b185f200ba9d7c2c304554eb63158a128393062c0c481c91eb54eae04683709cbf397c72e83991bd94ea617f83c8a74f15540a2853ca74b037406f86d2a747146c38350c78ac2431a937c1d524dd4e862b08476a73f06a483e4c5594d2086c62a539d8e4e1b4a9cdc55b27094e369c68ecca4ab4e3423a4c11a4aa2f7c27d8c1097532ea427d8bb6a7330f7c98953978c66284a718c23f1c614e560a5853c9c63113c32d4e2d9c0a38b432a8e30a727168c2d5857d03994e461eb82faa71316c432b526b983a460e2ad918298933124935493183b224c299dc2c70d4d24c62b18930a4d70d7c99d926b27164e2460e538f8c464ce29c4cf310d7e4e1c9c453658df218625dfc4a9094e2efa9a4d349114509f69b2827ca71b12448384f518a323d422bbc35f267630740a58f03016a115c2bb91f4a7170d7c1c7814306a54e2685c857d016a020c4b15387871a1a34397538583b216aa9c1c57d0e6542e62ad90b90e594e060ec8fe8988712a46215321871a4c841a8537f8b661962860c6d521814df678483baa39b16fc8e6537987ea11ba848c6e721214bde1f784dca5c3206c3c950918b6219bc84851f981821ce260ed2db183944de1c586f725c1362e3378d8aa10f13e484350918c664bda627c44f0a451ece3d987e2959719cc3378aca98931b147984c1d989e4c046248ac126f2307462986710e1e1b549358c410a8642b46184c49989e4c0454093792602313c58f835f24d62d1c62484ff0a8e1b54338913707161bdc97392d7027208fc85690910d561ab48fc8c28a26f1b542a3867109fe44dc56d5379989e4c047968b48a5fb3e6c24d51f9a5fa228c42088710a4a47e432c53458186127299cc6850d3d464e42f9192a417482c9b351f98ac619d439a47af853e1eba752c6250c66299a627cc4f163a47e436b835f16822ca4387866f1d4a4b9c0a592f521593a966278b1d1652129c8fc84f50dca2d042d8866f0e1e1b5c56c8e9d226e224c97a8ea5110d47e67968b42989f313c339866f1509313e8fc8c4f24d64ce4997926b266213fc2a39378989f47e4796835f24d6313c2a386d7150e2cc459d9201169e4bf42b28825108222f443f9111037204e42b09344a6f71a1495c4ea585d63a928fccf2d164a2adc935933926c647e2935cf310d8a3a9255bc6730cde2ada8fcc6d723f13a960a5926a9b171bf47528d8aa6f31b5c84848ed80e623b29bbc6f10c861c229bac68d1e124dce98280b4a5c30bd497091e6a6e348649ae8584a6df02248db492d925a2882988c64d26214db62d78886a58f1bc4963536b8a8e443a9b4c0fd0a2613629b3c5b10cb14c4e3879312a6cb1ee443153638a8e150458d536189fa0f7c8d94c498e221c3c6244ac58b662b128b9c88b0b6245ca9afc21b0bf54d76790849924314d6e1fa9306a4d715849ad835f26760d5c1a982bd071e49ac05a535b8b02115c29d5359892216129abc4931aae11927d4c55f02963ea2357c4fd0d5d4d5678f8858a51b1b5c946525fa4be17629a9c5e300a208429a8c51b0c96462a97ec70f25f9421e3729086a69f19d42b192c2a69b02cc15f83729b9b19d46e6534b889e0f6423753499e3e1492988c51b26214d1e2b1836924314296014802d097904ce09990a4a3f32c8c5698b190e1e47e2787c37b1e1d4d160768184a6871a2c34f50ad8dca42b299cc35f26714d062b1893ca67f04e40c0533d87b2) (q (ReplayFast.packedGroup 6 0x517636686c928b9133625384f50999545e038806f00da0d541ac87210da214f26c1ce9d1e363a626a2cd451b0525362a088bb129925b645d951312da15044b3551587f2441c47b55138aba0ff49fe502b80d601bc81555118ac6248a8b9c07100d60fdc2394db7848245ca6c4c2a90e8135de1ad8e529a971b2c3678616913f152444f4881910235da6a3cd471b6e058c6c448dd91ba028400d805f26a2246a69fcd3f1a9544be2a4912e815702ac0548075072925f668985cd1a3d2376311950f11ba4e3c4be550fa316543609a8e84aa1701bc036950987163662a83c07100de19b2a82c15f0389540e26a8404aa031ff42064fdb842a25e6037806d06b60d523dec7bd1fb635ca46ec9790c522372a7fc72107ee192423c85eb1efe1a9a93fc67f24fe50caa7ed10108e953ee016802b05fd53e62af94f786c631daa7ac55d07fa4662a79c02b097251b683b946d0a6d272e5dd8549139553c60b58932a9df18c487954ed8a92151c4f4537386ca4dcaa75c02f02a24caa91ac06f00e24062201c403246953a62dd820d21bd539e2a4887aa9a31b74a6854e585063de2a71c4590ccd5386362871f00de01ac729829700e9537e36d86df03ca1472a6ecb110c4a2c4a940c631250136e6362871f004a01bc00d806b1ca636e403a54d58db61b7ca6a8b18a9b7069c39854d98a663b2aa6bcce3299f11fc24e4c13a99e304c36d86df16322cc42638501161604bc670844919d553569008b28a9a7286c59e820914fd533ea6784ef0e3a1b6c90085ab1651403e028900f080953461468212a99f1b7c58c54cd8dba010c10b81f504261c7c64f8ec3052d532e38f84431fca327c14b54c98e3a16aaa63c6df1639531684d8c1ca6e70b6c9b954c3836a44b2a60c74f233d3406042829a995b13bc6588d01195952fe3fc87ee9dbf1c743618edf223a519429e4d018b16164468054bd833a4f12a5dc5af22e94c4e3379312a16b1b9c85a48a1808a2282a5cc6db1235439e38e90e69877502434f4c139826285c31186dd0db652dc61d8629267230f2a5bc62309de1c7436e84ff0c6630c44b090e78d4e439c2d54c138db61b7c60986dd0dbe30343198a46a96b078c2d5543b807650eaa59c72b0d4552c638e86c3015a52be9fd858499f313942718cf8a95b1be419554ab84820d029afc6eb26bd52a633f869ea94f517c8ef86a09cc339246da83091cc152960d481a325394c8e1bd935d24323c841ad9322a8170d3c780931aa647502c99154a381020a6aa50c7131d793cce36f83651e65527e104916aa93b0f4c2978464a9374e9401751d1a0ee474429b549985820c446bc54978c864ce2a4ac55d07fa135aa49c6850c7a1a7aa04c499281147d622f91f4a923126424890689acf06bc6b3548f8aa614da2fac21b0be9513ea2783811af60ee40f090b6a91b1b7c2a88722a62f034c0c89316a5931c8414b50f3a59214040b54f119cb2129c7884dbd84a60d541a886cf01ce46ec3364d978b7a43ca69ccd971b7a34e2a45c0db01be14e2a44c67d20d1370638f871d0309365e0b28d389b27064c06087609b230afc1324d878dd6086ca11474b9d320dac3a54d4fa80e1cc264ec55d09bd319636c854b10f5318e6328c9d02ca318a632c16302ba319269ecd3d02c605746a74d3d9a7a05946e04d4b9a9634826c1cd271b0e057c6cb4d819b02057c6c84d4b9b26057c6c14d399a96057469c4dbd82c636f2a43c2091691521656d820914e1520e02192faa903035c084547f81ae04fa7a6c5571e9951f61b1818684bb455c12e547b83f6181c1155479a2ae3beaa3bc3a50e4551d62728504a8e71b9c3728b58a8e306e4a34c55728d151be176833ca8db06bc0a9546b8e862232a34c50d0b5534d603380651a694ea6016802b275140363fb87549403010c2f182169387030480649879386261c10d8a00a8cf07ec15d82289843314461084ff18ad519624783cd083941fe83f840d0022005c2584ffb884e3feaa31c45f20ed51862a785790a71517e161822ea1ef159487b545d8d0a185aa2dc47d093951661138210a3db155c8f654578aba11e2a2ac5bd0c31514e4b794518d02199aa27c1cf06fe0ee2a0fc5b110be21dca0f85d29f7b0d847de544d85da1524844836b0f023e0419e47d780a235b2292c7d70a4945ce36b91729cd717dc2f88e6aa89709641258c1ca8933d5c1165447833e138c9e2544589163632a21c47f09ca3632a20c4850786102aa1fc26104ba080c333543d81c246ea7dfc19f1f7d50ee1df84232873131c1f154378b6e19a2a1ac67f0d4150ce33f8668a3a715448e954318a263b1a868c5bd214d423636586c9029643441af908c895b034c25684eaa85f0d7c1a950b18abe42c2a16c2410cb550ae2a985389f4b04ec7d245f585da0c2a182c5f5060a1cfaa14c5551f81509e1fc90eea84b140c7c68f489157151c27f88aaa8470bb41b5830aa84319bc42d88732226507e92b8207047e0a4a9d0c2e30d4d4a8e9518d7aa13f0d7484f5199a33217a2320c3f90c814e5615f91571b39491e30a93aea0e7156492342d9854a0b620ccc19920e54e2604693a0a6f319bc9c453698aaa4e529b3c55f26d1495e33793669be715749bc4c159be630528cac66324ad24ce3378932a03b06d480e40bb81764652836c0b920d9440e2a8910284df) (ReplayFast.packedGroup 6 0x11423c4c61826a06e438e805f1fd21104223844b0d3e32e46308ceb18c633942c68ce898c71b746488ce319c233a42738ffc98c340cc0da94b09873010c4444689824a09160dc871d0b560914344811914b2339a344c1b9048a000c08786df026e0104081808d11121c7435f86c50e3e0b94a958299030e3fb40fd94670d3e0c941a68688848b04a41228c850372302a122c1290db60b8c001833506220c4c0dc82671816325c61c8cef0322034c4418283051a327c3b7877519b232fc20f8f7d103607bc1228ca319fe03044478cfd19f23412605c71d0b5630da11ac2350063125c01848898dba3fe2018d2470c2a00b420e40038d7e1b1436d82e304ce000c0188ccd19860cd40948123065631ec6478c1320de13942718c69198e333c64f901d046b110c34f4031826a330a001c0030232048c63f81b900060494a6481230442339a001c267046a000c0188135192241bc095813518fd00c609a8c6a800700c411a810f05c6099c4448003181631846368c9320de3202630c0c107d220544098f730e9e32c444bc19109ca042a001c6df02520104081815b18d632446718ce503221644001902491131afc3628c99187204a419343e988fe3fea018c6c50d7e0b8c36d823507d20cd41958129026a099c61c81b90e3a1c7c0c586db0dbe16ac60585910062318463a81651826279c27a8a028063164406081b90e3a16ac02a82670322088462f88890d3a3f946458031055e225a444c1b90e3a16ac17282670d3e322424b88c3195a40cc0d68888987331c464b906f1909302e6378c8320de3252444c1b91112034c8378c631f3a31ca444cc89190e138c60543e98e3a0b941338c6b192241bc63f804100be10f423c4235846a1b14360828d05060814087806b0e3a00fc64f843d005e0f34237423591121b14360828d0506081408782e3046a01ac01f8c9f026a00bc1f4844c846b1afc360861d0d8a0c9ca948c39197208d4514488983723424141869d111200fca65488999b606e438e86dd0d821afc36d86210c9e3fa42258c371111362606987409113015466c8cf719fe325c033888908fe03040c88f669a131a7438e8c9f08963fa461b8d0899b70a9c1578cda99fb019c6c44047808e040a67dd45b0caa204c404845299f311ec0d78cac99eb013c0814ced8be632d2658cc7520da3182656c6dd0e3e0b947e88fd300d645c264cc6db23f9296663f822194d6304a087c01d004600a438e82e505ba0b8c02f82210d3a3f94322844b0456043c7e8847b1932296408e8fe919563394673859114d62ca264cc0d10e3a1b6c19a812f02460c047f48c3719fe33dc64b8d09199a32bc2fb82af018206444888740986f5354535c6db0dbe29ac27884f9164929ae36d9531298d043e35f86c50db61b0c0878a59066a04a467a832a94b333b46738c9119c6330c27285f716590886172801d00be0b8c36e91dd00461b0435f86db0dbe0b7434f82210d0e02d40878a6b186e187452c843d08820cd465c8ce119ce330c2e68235149a29b427a8a56986f007402f869f021e29ac343802300521afc36286151f2633e48738c37064a04a4097952f1942326467f8c971a0a32c42738b28993332b460584e509c2326261bc0291f26008c8198311229e339c6568c0b1922338c2738ce898171b6c36f8c0b14aa52dc61b4cf9821e1afc36286c3026a04ac1928cf5835a03aa535c18d0bda107c0688d032a52326c18081070eea200c52c861519f611fc207840d09ca0efc683844719e9296635f86c50d8652b419381ad025203aa110c2e305ba0b9434f802300521afc362822b044254a4088832b064e326c8198129026a342c6448d07130f138c609422185ba00a4115869f0dba47740158a59044232d42f98a671979088652c82dd005208ac17186bf0d8a29ac61c8221022204d4193422185c60b74014822b14b20b945358c390d3e008c35f86c521ce261c1958327206604a465085f3191e333463d8221182532866498cf7190233e46094c398db60cd467185f3198529ae34f802b14cd296634f802b14b2299e24b841c94b31b748ee8a6714b204d465c4a598dba47745338cbd05ba00a411580230db61b7c8738cbf1842261c64684e514b1299e172802314d6439c5334a6b803a017c36e8447026a0494095952f19c233a46488ce30b9a139c61c4a6785ba00a411582e50db61b7c4c38a6b19ee299c663498782320444091811d01c2373c6508cab198633946738c7f02ba16444c34a6b94d61b6c36f8a590442323c64b8a67846a293c53384ff14dd088634f802309ce13946828ccd1da240cc0d781ed046a33bc1108ca294b330f43198a5899a7334c2f885f319f9334e66985ef198d29ae36e86db0dbe29ac6108235199954ce27a8be4aa6313d45a1552f80461b143618ed1036606bc075449d9f361272a96c113065554ae8af915d053154a636d833519d5549e1e38404a8ab19f4a2a55258f8245b4a91c0150815548677181ad06a1547e0e885a88b4b07442d2551da6a6084aa8dc5470a922612744c0e702a525468f08a1291bb033446cc04500bd23362178e889187188c46688c326722362461c8dd0c6e23344618623267245cc4a848cd91ba18b4461862b22e62332461c8dd121e18cc46153818ab64e02474c06f0cde19cc4758d9711d15466038806b2195))))) (q (q (q (ReplayFast.packedGroup 6 0x34ac9238d2104520c042f6818d1a4e10ac0898d0d09ca042c3ba8803081e411623f8d2494170634158848d1416139c69481af1a1e44ac7bac0650e81282e8b68f7500ce25f60088d17082217b48af45e7860208a2012c61503f607cc16085c1005a009400f880700be41b4690860b191e104c21e8d2b208e179c4be813719264114505506d803e017c20f81fb1a2e34b41558227005217b4246906d081e41bc08b8d0ca0df201c688819122da0304692506d8052045c686905d89ca1f7a812c1fb1a2e00b401282ab1a5a40948198d2909ce348482dc61514cd409614f80cd1a31045e0d881169ffb0fa46884ffb856a4ce41154ff58182225c7f6c3e910361dd27f3c3190da60f240728e9b0979363623e83c108a5006601e83bf018211fc02b881510361ff4a218d8d081a343427085ed1a52457c0d98d1700ce07bc15580190ec203447bb81169f93007c1154fc38bda0aec68b82b51a320b0c6968053053a3f248a94f9d8732071a3afc2bb1a2e019c15a8d19058634b4029829d0186120c3af410d833a014c184800d0eb63e0c3cd801304490036006800f02193df616082d91a293dde0c881931a1a0c6c68e4c8780ce185469080570c0e34ac05b80a70146029405080cb19b634946888d1908fe0a7c13482391eca0b543e1881b190d3d9e3958d289df70c6c08b80e3277134ee2408fc29a73346c3be8d129a13033422186a699fb20544088f73278d33e6221860b2242105a674c01b00e202844618d231a56017c69284430cee348266dc0cd016933660c982a310a9335e03382a90eb5047e08f8d1a999f0f248944cb1818610846674677995a19dc6588d18990f064468683e9190119de06083c308fa03346438d290cee064c0c8818f1a3a3434687812500da349c8198ffb1a5a20543fe840d0bee447418d8d148cef03041e1847d0cee10343fe8ccf902a516a33bc7df01820f0c02b847d00d23fec40988111012215422986770d3a34b2643c0c108fa163424d88150ffa510427384e1190d32c66588191198f31a46864cb19946015c034847d01822154408879701820fa46934ca3853a0a7c15082a51a2e3454a3d8d2c98f70a8423f8057018612642498d291a4601a463d8d11032a163442a8811194632b621387de994711fc24d4c879a1a32060928d2698f701a423f8057190231ec3fe875b033e321a64cc1fb03e60a5401280cd26863f3264ac4970d3d324e0fd81f3052a3f9c64a423583e6007c6898c93046a017a64ac0310d3d282e68b8d131a320a541348a0a992707fc0fd8d17040e029c0668d19052a09a46498443087a34ac2f3897d141708e45054c93805a1052647c44119171054053805e98f7510463d8c87823a343263dc4e518f5320e06184a09903109c63dc1311a4d0c4e1898d1a98eb4b4402f4c7389225272638c3111a3531be21e88d898db019c7bb4c6b9a22201e0978d1a8c77349416cc5f7091a030c68d8135025e349c68883e9084e20543fe840d081e0f0c16c84e11a4618ec69447df9a4e1e5e09a8d1a896314cc77242338be208dc150823300ce01940078d171a1e1e5c111834d057a099c3d082610fbe194433c4233854201542588f8b04663d940f581f11092344c1338d170cf2417488c8efb0ca20d2495448019daa348a31dc18d037206440c78d0d1a1e0384299943d1eb60d7c8db42d980220a94061847f00ae1ce216bc2a5018611fc02b842918d618ec16c82370472346c68a8d13025e1df46888d1d03260b5c89180110e710b5e635863b05b208e46898d1b025e344411b8d150efa34740c980c3054a0b5c133847f00ae20043fe88490eb6416c03386511df2345a31dc63b046e08e468d8d151a2604bc3be8d110732347231dc5ef085211fc31d840d0ffa201a31dc42908fe18ec403c815268918ee1df8d1f002e0a940618c6b05aa099c2f7842908fe1e6c43782230c7634542e480451fea344c1348d171df2194482d880710224d12635c42908fe1f0c40d934498d3048c68d443b88764722630c3650102062a61cc4d921624422605d0b70d451a263878688973f34e469d4a5986ba548239dc55527811a263888713173d09162b0846e821f193c34f403980061b6c1718245066a32ac01c8131193100e617186db048a0cd40018cab023a324401c8c7f182613942718ce319d206a40874245800609140978135181632ba122c003195609140988ce6848b00e463f80031956304c08e800319561afc3628c91064a139427181a719c633a4087c495195900e60018129024e32aa001c10f0db61b7c17282e300060c0419a80390082046402f81030256324420f815b1932064467280c10b22270c110d0110f2500e617186db00060c0419a8c7f04ce00e463581b90e3a33941108c91024a32642d58a58844341b43aa881b0ea61e440b2803301721b6c19a86df032240944e1858719321474220841f29ad00e617186db00060c0419a8c7f03721c741728283051a327c01f8cd719723fa403381ef044200e464c81250882111c6488c6119ca338c67080530322034c66f80c108fe0efc154880c8007091409580031872091409a86890e3e31a4a338f93192232e463f829919ae07ac02980d3110600e464f80670ede1104223873b19c60efc6704c69800630e412281350d121c7435f86c505ca0c94630803f18c7) (ReplayFast.packedGroup 6 0x4c20984431a12349469580b50b160b1415b82c11a5a34641198d14991700ac00e8c8a9b3b029c20a475f86123454114875f1a4935fe68481b11a4a1204694410b820e31a46868d25090612046968d29021634546b9c3091a931cac68e4897805610746348d0d0136034423d8495091e34a46918d25033e01a42c587c118d2343424a8d290056138c44b8418820f041c24a8d2918d2343423d819f1a4a162c068809b091e348c0348740820f00ac08384148217120c0858d2c820f041c3ba881b100e11046888d250f42349a083cc691a1a041c0c88c6a820f31a468680d1020d1e763ce8d489ae30ad469cc0290bcd195669186550cf133e67c18c8f860208b2012c013046e0092643d0451a410c7e39286d281cb162c692409d84ca366c12f409b81ca34b404e868f01360a74014822a81cb026c14e802904520ac40728d1c821700ac82d40e598e2026a04ec09b053a00a4114809b013a34b4158810a813b026c14e80d10052027424b8499092634946908d291a46321c1188301195a039468684e71f7e3b6ca2040e58052026c14e8c870462317c07080e5063e0c6c68e9395191d321e34c809d81360a740118029002602d404e82651a2e0aa468e822b190e34e204ec023053a026c015801d0052317c17d809d04561ef630793f4813b00ac011801d05f60cdc04d829d01a200a407284bb01d234342328d0f1a4602742f686151a420abc3de8f66855f366c77c8358813b08c41c58d9d1b31026e68a82a11a32004c011829d19b634541578d2d0926348c24c8d291a4a0a9c68b82ad1a3a027404d829d01a200a434a8265066e0d3468785211ae61dfc42585730b1a31aa663c72d0d8e199a08fc19f032a343408f8d109927065469d4c8f8552345a00ccd21083e323c2f685ef0bee34ac68a844b22ba349c6898019111d323e69083bf08fe107c516c40d0ffa205444748019a3e34841df847f00ae01c420f858b002612444008d2d100e34440668cdb1f9a3f4c15b8d151a2e34742fb81932a02335a400c49100261fc615c8cda8f43107c2c8858b09451e7e23e849a8f33125c00982b919b6006c4618fe51a5508d615080bf03da088c3cc879f0fe208d469484811ae20aae0348800846b125c80d91f1082a181468f83bd238e34aa112cd250fbe162c68a8d2103da35fc3d0881b100e3ff20fdd16d081506c680981a5879a0f14239418d80260a74152802599b63462009c013083e34940518d1b026a349c46c842d1a3d004e692801308fa348c0fd8d21004a349c04bc4411da900960128d151a4a004c2408d29036a34740d98d0d035234440d7912b0b16164482a90110ee9004e692818d034a34440098d1d036206b40da8d0d225634a43cb8d2709c604241558774802734942c58235012e069468880251a2a01540c682ad002634340d98d3b1a51004e0128d1500aa34942c58097031a0ab43ad879b061208940098740812f34942c581fb1a42009468a80b100d2019404b8d231a1e0f340d581ad035e343468e8d29021a138c20a88978882349a155c81b111d0696692858b004a34540c681a50346069c1558d0c8b17030463542358bda07ec6908d25100e34442c58443087a11046958d1f1a4e164411a81fb1a42519469280251a2a01540c680af1a460f0424d8815102620443f9880910aa471c22982a70542344c3288d171a3207d413f825e8b1707ec69080b1083508d6034823483f707ec686858b024a225a505c421205d225e69281fb1a1a069468881b31a52163469385a9084e13845f1458b9a4a07ec68681ab1a1e01940c680251a2a01540d28d11018206c468e82ad036634a420f8d3a85573474687912b055a0c247ba41fb8fbe31ac69280c11fda009468a889703f60aaa18ad15704c90c4e2de86630c310aae1848d1c846b519469141fd817e31aa0fdc18d036206b40da8d0d225646946944025804a0c4c0fe410b98e23472012c79703fa201c62f8137061e0c540128235079e042c67c8ffb0d49009640381371a4e343468880251a4213940fd8d290b16547c52a41fb9a4207f418a830f0622009405781af055607ec8af8d9d021617b42de8d2d1416185a155c1af1a1e34745168d1683fb0094057822928ce07f411a8d171a420aac6868d1b026a349c2728c8f036a06bc68e8d0f145b0d6419c8a2c991f0094a3380af045207f411a8d210556343468d81351a4e13944038d111a52162c2d48a548557345c0d881ab0366049468e8d0f06b234a4693833909c228b2012ccc71926519c68b8067015e08a4016801f045e014c051880700be344420f8ff50c2a323c0128d2d1a4e349468e82ab090603042c890431b253fd60578229003e028c02f841f100e3444a338d1700ce08bc2f6818d1a42346c09a8d2709ca3494060847f081e54943ff82a91db2347408481ad2255324e64985ed01463fd4303860b1a5a3484505c0a31d82347c18088071a22349424683bf01821084505840d1a3a1ffc0d681b51db244ac7df8d289feb089c18088071a2234ac7fd8d190472346c68980431fe6085c09a85b51a4e280421e8ff49927201c68880a3015e4544115822f1a26007c016830100be41b469582391a36346409a832d05d2349c6498ff59a423fd4692506d900e34442258ec119f2349c68f8d211a4a225c76d944282171e5c057822b0c0e)) (q (ReplayFast.packedGroup 6 0x347c691842f28b5003e15d8d17036234b43cc8d19003234ac30a8d15046e0a842f682331a4a07f44038d1118d20b5468682671a120b5c68982351a4e164400742d780863eca15dc1b11a5a1e6468c80191a56185468a8237054217b411981fd100e34446348d0d032235fc6364233836234b43cc8d19092e006469588c3100e344400980b5053a0b0c15f82c51a2a345c68e823703e208cc2f6822305571e6c3df888c8467201c68881b11a5a0b1468e8193057e345c03387991a32006469582c31a2a08dc02a829d03fa349444687bb10aa11f469183cd14cd06c633a80190d3d0696150847f085217cc64188150ffa1e6c810400f801e201c68881910542015400c8d2b03fa230c2198d3b1a5206c468481a5090634b481987a11a3a51ac40c41a58542015475f400f8542006469580690132003c69183cd091e06946938433190620543cd8ea10445069603480971a4500661198d2d0032348422181a52391006600c8d19194631a46868d25100e34442c587df021b11fc0c8842709ca043400895248467006468c8ca31a4a162c4038d1118d234340c88053090608cc69087971a4e0fa42728cfc821b109c086423388860aac22182331a4a162c2418c691a1a014c00c8d191946201c688819124990636221860b2242106a00cc8071a2233a40c68d2d0032346a0c6cd25100e34440098799044a348433b8d228033201c6888ce9031a415c68f8d25100e34442218d21003219dc69488011a45063682b8d1f18d2343409a8d27031a13942718d21046706c4694418d9a4a349c21688071a221644241858b18d234340c88be30b5206c46908677077e07ec69184910319089624987f0823f201c6888591190104360c884e503f5042e23f84211159041e4038d1108fe12646948cad0b1a320a072cd211a2a03946898c7b044a34b2072c2a100ae162c23d80a705b234b424984991a4634a403483c3195a047c83f875b0be61ff4695840b09c2414469340d18b6e17a204dc3c50875003662f802b020e34840858d0f01ce03a4006847b091a122c2428d2d1a52348c29984650cbe0c7a006cc6b021a0034696823301ca0b5c6348d0d013603440c887c0801b0034694810d01ca0b5c6348d0d013603440118013057634644038d110322336c2488d2300d21f0215dc1071a420aec31d8d14821b0b5c15d8d15020e34846348d0d0136039418e8d2d0bee043468e82b71a323df4692431d85ae0aec68a8c691a1a026c06882c5057e347468b819d06123f7216bcc691a1a041c82e8d2085770b5c15d82b51a3207f46348d0d058234740ce8fc28577003469482d70576345c1618d2d00ce026c15a8d1903fa31a46868053058234740ce8761101e0ce442a878b0166004c18e8d11073206747f885848673042c68781071a42147c29984551a450c7616b82bb1a2e019c04d82b51a3207f46348d0d00a60b0468e819d0ec2203c1618d2d01660034694810b1a1e041c690831d09ca349c2cf81991d96348c28f8454863b0b5c15a8d1903fa31a468682c11a3a067415d8d1700ce026c068802919f10b5e69280e50216343c07480e718d2343404d80d10052317c4038d1103220b5c69687bd046608c4180874085af042c68780e9020e3484015801d004600a462f822904564efc3018d2b1ff60b5c68c419989225362006c029001a34540cc82c10bce003468a8199058231a4686819f020e3484273810b1a1e03a4073809b01a200a462f8fbf0eea200c0728f8300ce01a40088d171a4610441a685ed243a08c4332831d0da5066668e81071a4203446348d0d03323efc3ba88031ee6003468a819f09ce014c04d80e51f06335c4be4199801a34546b88d1903fa0c046348d0d033e00a41168fc30451003619c8d19020e34841ba8d2d0bee104c6348d0d033e139c0858d0f0136004c0cc80670122003468b810d0602347468d83a7069a0e52209c1071a4231a468680d105660adc68b8d1d06121e747df419981ca06621bac3391a3231a4686819f020e3484273809b01a20ae407287c10467042c687802b0052019c0348d170466348a19ccc691a1a067c0838d2109ce026c06881fd100e34441ba8d2d0f8200a403380691a2e348c19c83778cc636421bac1070c76348219cc10b1a1e041c6908c691a1a034419b834d1a3a0c247df856f06e908ce249866304ca0544232419998d2343404d819f020e348427380d10f81042e0cc8d2d021634546348d0d032e01940838d21013603440728d2508fe310c3a08d731a5106660728c691a1a042c68a81071a4212340cb809b00ca014c7c588490cf5042e014810b033207f48de8d188333042c0cc8029191e08ca0ccc107190d042e014810b058231c4114410b81ca17b468e810b1a56180c3038199020e3484696848d046731a46868065032e034404d87408333041c6908d2d091a31a4686819700ca014c04d80d1005600a41808d711a3207f411494671f623e2c0598d170ef2212419c81410a3e19a42328654821734740838d21208a31a408381390c46042c16180e50bda34340cb80651a42014c04d8f8b0ec21f744018d391a4a10a420683c31a4606641bb8d17066e198c90e410ba7f2352c30b86cd01d5041e44b85ed020e0c046348d0d0052201c688819102161d7c68e410b991631a468688071a22064408588970046) (q (ReplayFast.packedGroup 6 0x1b8456f84ab09d20c142754d098b362d3c414869f0c4633e444e87eb0d46245c2bf857d1e123f445828a8514422f641b489551af62d2c56f833523be086c72548298ab2342427784990b362d3c2b185790d0a2ce4597882916962c8c985854319f2224c40f883b1cb24a541ec844f0f51342648b85ab03521c9434682d6905b245c61d8623035206e42cd8b4f0dca078c0f28b050dfe22743f583a1058e302a414c50d0aae16ac414846f293a135a414c91707fe15e40d485570dbe4954391907d114e1a34931459ba92e2cbc684850b1646129c28a8b1509de158c5a586e908123cfc414882d10b6207c435859b256a1a7c5a386230b5e0f7c74087190ba1166e5a58515162a166c48b86751a1e2d1c32386a70af215fc85b80c924a9343e2d786270bf1342659789171e322d2c37485790afe1bbc8c592bf0c46191c58a8a21168e10242d78d090cea42dc2fc886710b647845428d0d810a4e32684c57d0afe245c79086a3056e336a67ec62f0436393a0b5d2e302d533e68f28b2e99d315fc2be8f090e5642dc0f383b899af1b743248c87101e1b343639482861f0d841874cc798d23a5c1a84cb18aa6116c1f88476953f19bc3398a9e995b160c6634ca3816a160434a8cc6993316048204c8f8dae1b645ed4c8b85360a541ae8d90990f0fdc8774c3b98761a9a641c55d09ad32060338f8698f7013ca814c718ab616aa636c4831f2931ae19283270582003a634c2c1046120064008730873f151c36c8713073e4d1c45e4c5f8dce310e36a8f90945b1c4c176888692fb00dc1f1900d00f1247e78481b0915f3e9c33642d39cbe0b4a456c191038908ce3379398844b16dc11980d1123e07d402482870449225e303945e911b1bd42be86990e59203e1fb85ea900f1ba44138865230920061da83b328121cba3f8c6e922b617f23efc07304d624ba3eec3cf08291f0e16090348f7f00a401690cf08091ef6138826b1bf11eee23c855308ca11ca3d0c32d22cd1e7633f91e28f371bd43984799915e1cc23cbc9c31ed63ee23bfc48722691d8644286b10ba11d7e27d90f88d0f19648bb833a8d070d84a46467b81b6055233bc3cf083108e63368469053105ae11c863102d5199637a86ef0c9d195636f855d0e4611e42378f4b02fe124426e86c90d9a527484c94c3286518ee22f903c8c2f19fc22f8cc68c2b13fc8504613869a14c213ec27d0ba5182e389921a86273b941898d968c0706d44aa45e784a60d7414c45d98aba3f022cfcb35143229f48f08b368b170dec9ae45758cfa43422b7c6832059125e3588ea688f719f495c44558b7a49fa21dc6e5164d10ce14a829b0e420d748ca8474882711e423a83c708c910463548df4881f152c4ec440d80e212448a443d386b60ed21bac72107690ce60d79358863f1b243688324863b0d8c86a430f85c60eca16cc36306b6054a16bd40d05ab52d405a42c587ea327215dc3f909b61b3487742ab8ece03ca11cc6310bb108de129866c846b00bc2e2825b0467117c3364225811e029477a825e84471b3c363832283fb0b148a641eb9dfa0ba20e3cf7f0ac23bf47cc41b186c60eda0d2c481017a148409f877f0ee6203c3a98451000e01e208fc0c12091041e22c906881cb029411440258b1a15d200cc4f909fe2eda009c41f1da9003e7ab822a801b004c00c8d2b118606c469681c7001a003c68c82b90d0e02d2007cd25001a071c2f6800f1a4206c469680191a56230c009847f0852039416180b50926041c691881507865402006c1c70bda003c69081b11a5a006469588c3001a317c05280cd1a32349423f8429004a3454309811f0472344c68d80431ec207cc187802f0f7a333c1de83d31a3e103469187fd1961047e0e381b11a5a009468a86130c1e006469580cd1a3234940078d21085211fc4038d110026317c0d28d0d023e320c40c8743111a3bec68e41a5804a345400c8d2b019a3464692800f1a4210a423f80b7038e17b402b88071a2200340c881a51906205440c88110ffa1d0c206810b081e223400883c31a3e347442a8d23008a40946b641a5838e06c46968d25019a346405b85ed001e348400c8d2b100e34442c68d29034a0a8c6a441a5832210a423f8057034a1fe442a801108190696214847f1e8100960078d21003234ac692842908fe033468c80b7014e02940e385ed1186201c6888025054207f40d241c7801e348400c8d2b1186201c68881c71a2a17cc0f580a5014e02dc06680251a3234940d282a108fe10a40fec11f1eb241fa0f5c00f1a42006469581c71a2a17cc0d88d2d1186201c688801301ca346415c82251a4a02d4691847f085212641e18a2d1a51039668a800f003234ac4618013046e07ac05a80e51a4907ae00c8d2b046e003c69085f3036234b44038d11057e0b1468b8d1d055636c20e3c1b11a5a006469588c3100e344400982c328be457c9d791511eee345c00f8d1303d602d402f841f1932201c68881b11a5a349424c8d290b1a162c23d8067001e348402b84a11a76205c14f87911a32071c1cb93ce83d7019c0078d2100ae006469580b7019a3464692829f04d208e423f8f64801f003c0d88d2d0466125c684841a801f006469581b11a5a1e6468c8d2503fa230c00685ed0c2a34541508237001e1efc3e1879b1036088c0f581ed1a26010c01783c5079a) (ReplayFast.packedGroup 6 0xc145a081bf136e0f2c5a784bf01e2159459c855518ee0d9466b862b165e201c40f83051682151c72c83d909da2d2c2fd8899100a087c1e58b4f097e03c42c68b151a4a102421b482d8a46113c12248078c56224c2fd9493169518ae1828b41079620b45a745fb87962d3c3718700875b0eb438143cb860a2d041e585fb164618ac2a08b3909664d9a315c8070c562d1c36b86db07963cc4901888b10be17ec59194971e6633e45a548078bf62c8c1e5862b168e19cc5428ebb26cd17ee3158b4707961b6c2fd86731d722a122fdc62b168e369458a83df060a2d042a386db07963cc490186d70bf6222c87d885f0d6e174431a8a208fe324dc36490968ebf0fdc2f186c727450f2e1e58b470c57191c9668adf165e1bbc7979497162a2d2c2048a21294e4ad48a38cfc879726dc3778b2f060a2d042a485fb043e2c147978b15292e2d2c1e58563280218ac51043cb88121ba410f8b05060a2d040df92c3243219d41b48d0f079621b2315c84f10a2207c4348e810bfe2c8c4b58ade8bff18d437684090b5e086c2fe45fb965e13bc1828b4109ee386c58a459986b6505a274c6eb0be9087e10f8b47060a2d04a498b4b09d24ad48f18b4f15be2884371821b0c5a1bfc44c889110d61f144138599162a140c2fd8733165e158c20487f08bf70da41bd85f515e5166610f8b4709d2192434f456b85ce0dba274c21f168e13a42b582e319ad15ae10f8b4706de13a610f8b4729262d2c59786e91a3a19d458a9147081213a45a7862b1e922264448886b100e17fc2b1892325962b7a274c21f168e524c5a586471e262884a538cfd15bd0dbe32486a6843f087c68e8b2e843f13a45a78b2f060a2d0468c8913122a245c4418923127a2b7c5a585af0c4a4a9c4498899113621ac4298d210ad615b42b28b3906de166410f8a85213619d49af8a20843f18942d786e52836480c1bd929d0e66053c33a90b70ebe17ec05b821f0e710dbe2748b4f110624f45a592a71126216c2d7892315be2cbc37286d706dd34861828b4109d22d3c441893d16964a9c44d88531126216c2d7892315be2cbc37286d71a3216541b7c1b906de33e667c8a8486df0dbc7de8a2d06f62bca441cb2f09d22d3c68c83051682245c6908883150a349c0dc8fbd0e56426a693c563060a2d0468c84e9169e12b45974d218ac64cc490185830b020d6c1bd8f09076e06e425648838ce613a45a78b2f0dca346494790a089d313a448b873786664c8a274c4e90a1f190c199892489d32d2c27486e9165d13a65a584e915be3c4c3268b15240634642878b2307be2cbc20495111e21143e51086d71a3217641b08a850ce63b5c8f044e9965e2bcc1768b4b0b5e480c36b84e9136e0c145a0850f06c23f041b7887d107a3e942a98b3886df129c1b7450f95e60bb41808b4b0b5e480c36d86d70b922a143778a210426086c104862923c22164432873f094a129ca248b231bfa143c2fe8409162913a61828b4106c613a42b18b2f1a3a159459c893d124615545a58adf18ee2d1c2d786d70dd61554a14948d25622d3c591920315e6129c176917f254d13a62748b2e8cab1a148f145938c8a19245a58b470dc613aa274c36302b60e5c1828b4109d2249c5a7837b24061cdc2c98f330caa2c8a39bc305168234648604593950a19cc2b08c77168d13ae3128673214113a61b181d7076a0ccc1828d1d03ae3ef460e9203150a056c68c839716822d3c372921b0caa19cc59194f9168d12b67c6918c86df2c8c255868316710bbe0fa8d90843b160482641c1a22a30720dec549110903c65918b2f094e1b941828b4109fe151c4898915160a1c0445588931122226c0df81c1037a207c3e2882710a6133472c84eb09d212b42c9803b077e03c423f87630ff21db439b88550216220c10e82ef06dd195625386e509fe151c38088ab1126224444d881f104e214c2668e5909d612b42c9803b032203c40608767200d05ae8e9816b165e16042c185630aa212cc36f948d0caa26dc6908b151a4714448824d21860a2d0427c86e5122e349437e8d231122226c4298d2128022a1458286731e122d1c35194930cea2d2c20488069a4b188c31593391695348e1828b4121421bf4901889b127e214ca008b048cab0c145a08b2f09f21b9436f8f311e6619549018a85162a48241fe8b470ce638e20b5d1d309660c145a087190a92345c4db8365150a19540b58b148cab0fd432a416b860a2d0459784f90dca48241ec83fd02d62d1a690c721060a2d0476e8365160a50044db4d1f827214f268ec305168213e427b8b4f26222c5268dc36329191e861b187a09a330c145a085491a2e0d8c4db4d17860a2d042a385411646523459c4d15844e08121f5c3eb09ad344e2a2813b269134464968b4692ef0daca37815d24710c164bb8305122e012ea0c81d103c642dc39687330d461afc37b82b7072a50642ac90bb036e1ea423a804b018e35d2684d17b236525de48b83051a121564972941912ee074c85b94df075e1a8a684c517060a4b9267cd1e1144120b627c8b2e9053155c95b459b872235ea182c59b169e0c1441491ff164520a618284ef0aae16ac4168b2e860b15f42bf8d090b362d3c414869f0c4633e444e87eb11221a8c16389171e122c141cd8369104e166c5a786d50ac615e44aa872f1af64cc459c8b2f1696)))) (q (q (ReplayFast.packedGroup 6 0x29b63178629180129165228a6d0c4e29ba7c1c6670cda0afc12e4c45857a3112747c44f1d293a361768ad89d0f0ff42ae919a886b18d421a4e4f8c5208ea6cec55f09bd1d2637b8d9c8577144415d41f38b7607cc2f245f586d617d43a487469b3b30741c590989b2b24cc6acd0ff26f1354e020805e919b327c2394881919a22026a3cd4702c6057c6ca4d47801a05746a94d3180da48a2466cd4702ca057469848898e3a168a3bec0a100bd183e38f83ba884b1ee459c43f3887a3d7a18cc2691ab106361e2843d1b39039602181f31f06017c05280a722a203940c68fe31401085e21288cc83f73a1c74684211d1d03967c1804300be02948a881f301ca4b1c02181f311123e0c072805f014202948a881fb0c1e3b0c10b860714020fcc37c8319042234ac64f83f1276200bc77e93bf01d23e643be8e4e9f330c9409b872b28321472727cd9b1c9d0fce1f993bc9c9f393c9f7431986323fb47f341fb80863e0c02f80a522a207cc0728f9900863e0c02f80a522a207cc7e24011aa4a00440fd4d4180c601a46a04f9b86ba0d4203dc47d09363e6c03d45098a12155c26f4f919d3613727c1cf831f2207cc50081f31f853e0e3248f82977312ac5dc4fed8da63f7625d84b9005d280602182170b6a28027e1d1bd275e1a927dfc4f509fe29527ccc1f323aa085a7cac48309413e460f9804307ee085a7c6c1c300f93e1e02182169f07010c7fc4dc78b5606a42d14cf5824e16aa402cdc719ea17a221ac80508690a9e0248216848f07c415382469efb171412886689eef0d74129829681d712ec0754f7580de47ca7b5c1ad06963a227b3c72120020eec0f081fc9ecb170c2e28c2e91631b7c4584f5986f63d261ad83509e8306dc5424f0f8a0213fc55340e581ca017a77ec04129353bee73b8e6b1c913b6e39794090e613b5e76d85fa9a331564353847501922b2a1f6c6491a324fb41f64ebf84a650da75dc673059a082413e4ea18d961b3c30c4acb88ea46e42374ac795962b1c3388c589cbf1c8438f900b051611e42f086a69c9f4a8431e8e3985161a9a70dd4910b09383622f90689bfb0e4434d4df98fba18826ded00b08f136c6a4a86cd21bd35fe17c8ff69aeb0d944dc4d738a220b126b8c67f0e591f3e0df813b0f9d352e388871315d5352657e89a702762b8a3e3cd110f8e361a69dc6d72625104e39084129a7306bc0ab47cf86d61f3c6884d3588661a8a696d157052921fe39888530ac65002426c87f109a5002695c0cb1fe5349e6938b130c6e287a694d33916251d1e371862d0dfd18c63188747169d349e31693ac9a4b069c3cc4d199a32178a690c02b0042040a68ec23f1b2d3466861820f0bd5345e2a5813b09521496292946e9a230daca374cf98a8e26c24e7ce891e1a054a4e5c9cb0a96151c4e74c75967a26cc0df8b009797492c5e542a9855a0aa471a42d39bc235bc0af82d298c304e486d4c458d961b143688314822f038c08b4c2f81ee03fc017462b831e18aa086c0c102190fa606083e8969f151c9844b4b88b653ca5a3c35d1b792d061b19304967319c49ef4b2f89064d124b5c0af12d52c8e2a49088962b121480b421f8d82087a505c47f14152c160668c7495e7157497b418385c6060a56fc4e128892a162a890bc8357018c69a415983560562510c6d9215926de1af93ea8d5f151c35746018dca18024b5c383269924de20f9248925b154c617491786c24f0a48ac5591fd1244e2c3936a910719bc905486d86b63c3a428c2f71889059e32881668ae315c49e248078426085c0fa92c88fc31b5459d43398a660ce233bc04d0fc118ae05c95048bf7065ca404593839e0ee2267c34d014602949e58e0d01b6318221bc5331da50eb636491d6867b155c28585a2843f1b1c367867681f3040407c91cc83830fdc2374171858208ba0b5c93d0f862552001c0030c460f2c5a793392619000e1828b4107962d3c59784f900061b9437e889b10a643dc59c889310b607042a385491a2e2c8c4db8365096605ac5428171236a0f641fe8d1083830f2c5a78b2f0dca0c145a084f90006087c5828ef30ac60704579897f043e2c141b4836b24b107061828b41043e2c141e58b4f00062cbc27c86e51de6158c37e889b10a643dc59c9299036e2b7c85a83690e621b24a4740f18d760cf2001c0f1168e0f2c5a7928f0006133c58a8305168210dc591854701e22d1c315821f160a06fc4db83cb169e0eb41ec911503822a1490185930c2a4ce43718b4a800703c45a3821f160a0c145a081bf136e06e43398a851b9e023475c836501f6000c7db829a875b151c1d644cf860a2d0421b8b2301e22d1c315821f160a06fc4db83cb169e133c0788b47086e2c8c1ef83cb169e18c4315821f160a0c145a081bf136e2a1460e8673240617ea267c3df0c62151c0dc83651b9e023475c80ed0006133c14d8823104a081c42f889b24d217522fdc547244e185221bc0f1168e18ac10f8b05060a2d040df89b707962d3c36f80fd165e1b9421b8b150c621bf4449885b1e623ccc9018a852836150459c84b3232e0f644964437843e2c141828b41037e4d6c4db40f1860a2d0410f8b0501e22c8c0df89b70abe03f421b8b15165e18aca498b4b0bf62244413880707fa465a403c305168212942598f3f0aca2ce221bc51121d103c6597821f160a) (ReplayFast.packedGroup 6 0x2fb45f98bad154a2fac4ec867329ce06fc4498f651179213664781bb09522abc4268bb5152e2ebc4e4867329ce344c44985631e692136757867313222a9c09d884d0aca2a8a757cb17095206ec44288a5112a214c9538e9d20da3abc83f8563280226a283fc1bb127a41bc5558c030cea36da757c1bb114a214c33f906f0ac6500475789df089e5222837c93d0e5a1bdc5b0506d8376276c5fb8c01a682344a557cbb117ea277409d884d0aca2f92498cb0d031222246478921180241b43398aaf154e24c4551506d962e41762a184a90376473c451888507b23c7c44a92a716264d044164c0198022fd45f289318a8612a48c685651126207c41d91b307b220b20c4c88915ca2c445868921191e062433780030cfe52a449886a2a0b721342b28b0a9e173ae435f80391ba623cc0fa8f0b20ab09946c882bd0e5d3c2e75c803922c506260c485611e1506262a184a90376473c45190c907b23c7c0768f0b06ca02349c48189089e4be27b2c563254e24f45f74f35927a4a9c5d9493185ca193c49e89552912365c24894c291132b946478f65204a41544448931161922262ac83671e6a3a8c27788890b564e340638acb20a3414404749318ab224c427793849263410c0dd8543095243ec1ec8245089e24c4757505583762fb46008aa917fe150c3388a2117c9229e2ac92e50b564e3406388a7159641460108ed2a08719cc3378aaca04b156433f91c50d3e1a8c812857d082a193c3328e5d8b7a3972812c67f0b4e400c39686f722813d965728c8f1622335479184551e69103e2a1840e9e6b000c3378f0b1619115633f869f0d4600e432784551d453c8e45d855909de4b946e385ab0afa3f44a0886a29e1712a40dd8b171352319468988930ac64a9c49e8b1299ab3ae404693ab007225bc8b1907099973b5472e4425884a45aa664c6e517c933168f08209059a10962128862995350349314ca385d23176064818698730bb4373887c980b12ac5ea4be98c5a29025e6c35d180922bea31815121a6117c1a688af0cd640cc03f90ca846b094c5e6823683771c3c0dd83cb0469197e2a990ba837730e411a86ef0db606ec20dc67f083511861af8f28846b1c3c11a8002868f16f43479116846b0d1c11a8921068e08d428e8460868725541a18d9688c330e433f8c5d03761184363841b88364262230c67f222e06ea1a3c1bb068e153c2bc86cd0d8e14dc32f8460868f06ec61c854f0af219fc399943308c20d0c8714235837612cc6eb8c390d6a2fa41a3946302a208d21a3c1bb096615441a392f697d306ec1a384b30aa20ffc26e4a3d9f4e1b4a4a4c55121d9251e793940106d2158c80147598b6e50ca1a5c6ef0aa212cc6eb86df1eca117c369834b0a791d162a8850b09191c5e2a8857921650d1e3a281bb1bae1ad47b28551096630e438b853d068e19b238bcc390376375c35a8f650e2d0d2e1a590988e8b52340dd471788c630bc12d94328d6b1c3c001448d8af2168a230c5790e59106e2a9845f0cd60d0c391430b88c2328a0ddc30b08361f941d481ba8837106c3118711061630e435a86a9112a1f2437f8bf31e42525c1b4838b147a2fbc7918b5a83771c443878bf1061606ec5f58717175a30e41cd83a106d206fc84c900313b21b2c3638ef3285d106e34f830b8e221c3c33f8bf083771c443878bf10cfe0c2c36387110e1e2fc461c81bb04b219a20ddcbe90e22252c3a287330afe02d405b830b0dea106c3878bf118721b1c5f786f716b61afc2c38717175a25244a3918328661a8c4ec8e97229628f410d8cd5199232a46628ccb091a06ec15887588e8b1c441858717175a1bbc5f986a90e892fa6388870f17e230e418586c7214e1c5c05382e928a51a5e1c686970e5d0c2e3888be917e61c5c5d6870f17e230e435a86a90cfe4264a4b8a3d06d20e2c5f78b5b04361a8c18582c71e692fa63888717175a1c3c5f886a90cfe42643a2c3690e8a1a8a38bcc390e1e1c441bd90430e2e15e45f8909920861c5c2bc87110e1e2fc42be857f18720dec4bc835b0d963d6412c80b503ce3c2a38bc7110e2e1c3c5f8904318722fa436586c70e4a3b9c779c3390ccd2fa638887170e1e2fc484e8c388e2f30e41bd87170cfe409484c471797d2410c2c185810ac630e41bd897906b61c5c38786a917f2414460392f3211e3bca828cc3906f625e439b4be998720dec4bc87370c46410c2c1858118720dec4bc870f17d2301c824cf0928692fa631190430b0616042b18c3906f625e41ad8f09076e06e4a1a87170e1e2fe45f492f30959410e61c837b208630e494e814f18720dec399897906b642dc17381e1076d410e387871120062fc264ccc99208541162a9845f21a614ec75a84bb02a5410e84c9041a80e40b617386a2a04b1b1c88b4c398e262b922d2c57928c2169461c50218dea1e6c39683690cea0cec35c8658a02f15149a44eaf8e223aba806c3ef1905401e1a68156883b1be420e5001844e4d92739ce671c8a17dc7394ffd894e28b270bcde71c2e16347094ffb8e22310a48ac1e512293fe62a890f09fef0d7c8c34ff588fe102a7f8c67f07513f9e1ec910298af152c62b4fc58a96133270cce111bf617dc70c4f99894e460262bc4f51cb1301686b90dc94df4a246a590a084bb1b4c1a7825c94db501c4004a45948a29b462b86351809)) (q (ReplayFast.packedGroup 6 0x1efe1b28fa28eef2fdc27c8be68e6f53ec3ee431d8d9a1b446fc42f18abe14349c2415385e2054c1bd89790e6e0c72238c0510f75106e2bf839f280a42da18ec15305e20c741bd895506b6193c20d81cf1f7a084c2388d67035e1b2c84c886c88e3028c057837b12f20d6c80191ef036e097c00f87bf011e11ca20dc35b06f625e420d82e705c63c2485b872f0e661b2c363858109223d2477381550052451220dc3b703c20f8685b86a0873f0b9c1f042df85ce0b7c0e990b7270602d218ec37b12aa0c741cf82e3183a193ca54439f86f625e40d88b41073e072c84690b70e5d0e7e1bd897903622d040e590b707960dcc363945329890c761bd897906b6077c2ad831d076e0b9c16f839f0266050c1f0cf09216e4e0a1e5c37b07c24c521d6cf0102aa0bf498d439f8ab64e4a178cb0915ee0e7c17883ad0db6054c1cf8f310dde323c58883cb0aa642ec238841b208511c62a9877703761c6c3dc8a7714720f6423c88ed14250f2e2e584710cde0f2a238c6db1e621ddc0dd887b109e2c3c5858b0d08e226a22e5c6ef0cfe363c25d909925860e3c2c280a7279e302a1d6c39f02a62c445f18b17075a19cc337800314ee12ee33f90a704a61b3c363903d1dc60ce43964471837e43da207c6f707164a647fb83e1a5a61cba1cfc153073e1bbc9c385190ab222ec6e382d687bb219c9af439f962e0e7c45d83dd117a103a1eecb11075a19cc3378a7708aa000a1d6c1bb14422c2a1cfc15306be45941cf835f1d46335436286bf0d8231249c59387281a4264a1980b5069a3c0a1cfc579211a42e2178d221161d0b460dc90b4831315942564153961206242a98b1117ba054c5728189191e143c90982f116160b4458942f19e260cbc79d91e308e22aba168c6e9094e284c2d781bb14ee2b448f082ed1ed1054e58481890aa62c4457285cb03122f746478be102a61ddc587949716162a8c57b8a1300062c4c0dd88a310e2424c2d884f1094e43ec1f083dd114a214c3748ead05e20bcc27881bb135223f40df912f28020e7c240856d05960b4440641538dde087436d85791a6e12343989415127a054ca3084b928322544090914f034e1a9c83e870508f20eb47e4840482a706b40a984bb139d2f8618581888b972c245ee892717ba06242aa90fd191e2f845888b0f0a8e172a5f0c5791a6e28fc4a84bdd961206245ee818917d62ebc7858931191e2f825f5c18917d62f761858bef191e24845888b170eee06ec001866f17b90c2e33f8d8f08be0c2c5eb8cad24c52fbe2bc8d37127a50640f181d1216e043a5f5c189191e3c2c30b8bd717c32c4458b892117c22f8e2a38b0e97c3410c0dd8bdd910a22549538bdd161606ec372861517bf188c6944bdda31a2f8a5ebc67f08be18ec88b943f0d8e2ed615e90988c2f15e469b86168c433b543104baf86c6155433f8d8f0e461afc64c430b8166029c058830a96c319fc801872d06d21bdc91c8b5e96b343045f24a3f8dee42e251cc673037643ec2538b0a8eef152c2a389da8d0f09043434161a0a614ea09fc2ed1a220dac1868dad073a035c0b0813f0eee15324c1d0fb0d5a486a4acc3331d0924c62bc9230917b15e430bc6170095062664781bb031224c44938959292e2b9445e8bd717b628e44eb8b5717ba301442248bd95ca06244988959191e22f458849598f3a3c4c19783811246478c9ae868d0d3a0ecc1dc939f082522f6a4b8b0d124e2a2445e8959095206ec4d48845162525662548a3f1306525c52185af0dd62ebc4ac48bd924e26ec512949716c20ccc45e4a898dde3d4245ecb5d117a2d645448fa526aa4782557c69d289d24c65848931155e2b945868af713522c3c09d922120b52d6e2d78b5a975f159451d48458b5e0bb4375821b0c5225649a7884493bf2fdc5b087cf13bd2d6e17686eb1f763442557c93103121bbc36d85590e4650341b38a6f2586505490c941912a219fc1c9907d082529be45d857f1fa21a8c33f8d0d216d254637792191a4a5062498c1890db6323c75c8b11161a150c2e5c1bb14ee525c3398b13110a21744a84189961206242e5892109de15647cb460b8ac2020c70245cb8c16062464781bb155e2ebc60a85cb17da2fcc5528673110a22549538bef0d0a478c74e8b5a8b972c5c64781890c162b945578baf182a12a458889a90b962ed43ce90431261172e25481bb05da1b9c53b867314de172c8e74bb583762a24339941b1262344c449867f0ac64a9c8374baf961a2c5c0c48ae5155e2c442548c8f13522ebc56886e703ca50642b18d1712b20da42d7895516252ebe45d892323c60cb46744aaf961a182c6478b17162241743398a76909b22ec42649d987021e82426c3630ac21c8c35f940d03be47ac2bf8f092966247a305c189191e3c2c4e4884d13b22f7c5eb8b8f17b62f844eb866f0a8a24c4356860a93b3062442689c91e160b8c64781bb15ca2abc5f68bf313b22fc42a5866f110a22549538bef175b1a143514aaf962e2c4464789a90a8612a44e48931154719bc0014931837624c4a888d1293930b8c8b149318376221468988950ac64a9c49e8b61180616c461c48bd9b560b8c1878f37070a078460548898d0a193a078c54511463e0409d893d12aa158c1b480f1202d06260c48b08909b3c8c490418995ca22240c489311242305464781bb109a) (q (ReplayFast.packedGroup 6 0x157425a8e9b185e0ffc26f46198abe1b3407c84d88b7f186c30c84950b7d0a9e14982a7052d289601c8f6c93c34b7400149df8d4e03249c649db9186188c4ed49dd9e2e16aa4edd2e5187646a24abc55b039a16aa4a7c1bf1359252e2278a849203152c67c48ed924612648f141898a820622473c2f506f2493c95648e58e26506a16ac5171b8e0b52246c54f09190f4e1bc83d2908b152c2a189f69053089c9f840eb829203aa3f2c49926e51f261c08bee8e8b13e452b471b8e1e2e9238bc37f01691a4e6e993ab222a0144a934687aa662f6a341c66f283d19de1b2808d0ac2061a30fd4672249172e0ef81b083771a4434980b482a7188483440f182a603c47aa81ba869742641c2867f0dbe157481694771815098e8ab826286870bd40d981af055e0caa19ed23d065506ee078815306861b7c19e855121761d1496d851321ea0d2c0dd43a98dae45d21a1c0f102a60cf41d4834325b6172c0ddcb1120862c3c4d48af70a921b5c0dd81bf0e361fac1d08a13059a29da1a1c0f102a6144c19e86ef0aae24041a143a9867a49ec0a9433d81e2054c94f833d02a603c41d484b326ce187a1d4caf7067a0ea407886770d0e410c3418ad10dae0dac5868a1314ee2c3c166854129411a1e377867f21322f8c96146838dae06ec5c38b9316a228ac5488b910ce6082416685410e363af43d283691c9e25545cb4677867a252a30fc3670bb10ea619e815301e22ec45ca8aa914820ea4166836b07361d2c3f2823f04821f245ff8d871b2e2ff2275c36b0d0d0cf60a980f116220cf46eb86ef043a13ac7e885511e66525c25986df06162d2c4e7853d0a26440c87a846901ee30bc33b8d2c89d7160c90c81ad23a50cf694f833d1e66525c57289a915a22c3409d86830c3e13aa35ec5850f311a0e4ef8bb28c3f04ec36b81bb0f8e21142558baa89d71b5c0dd8a33144a28ec52184ab16b50cf63a28a6f067912b633f8a6f25850ea694f8b5e84870dec1ad86f71246090c8f143058cfe426480186cb0d8e3bcc1a940f181e22c5a121d40b12bd03c6078824306b61c5a121cb110486239c821867f12ae043a121c0f102a6090c1828b0d1bae1692182c243060a2c4436a80f102a606ec1d484ad15ca2c3c2a488a31f022b441768a77161a12cc2a884eb000616c412090e50682113c68f44eb83761b9c4ab884f09d62c4a256c1530d062c32121c30516221b5407881bb15ca1af43ce83811246478c4aa85630cea20a4256813b0a8a228c4458d131e3e3e0442f86b70d76149c1a08069048645e400142438d6e23945568aab0486189430f84af007a174a256c0f11052478c33a879d037612b44c889db13c215046db4829870225544918dab1f7a193c61d46bd95ca2c4436a81bb075204ec2a28ad111463e04a37836912aa4b0458943a9935212b40784305962203c457283a9060a248c5f888ec860b054c35e8ad105da20a4182894f1619255e33f86f50b7a332ca44482986162c3235ec6df0aae3b74552857910510ea607883a9117623b21d4cb1107522b940a986df01e2155c76e947314ee2b444ab89a913ba04ec17686d503761af4001495795ca0ea407882151352255c4eec4ab1615255e0a985570daa03c40dd8c01105214346e3857d0c9e41224a7c241096615e4a308a850272113c1a0917721051af62d882410d7923b637b8381124650344aa857f1e1237aa473c15308aa03c22d2c6f712460cb410e85831e12513a256c8b502a511561b088b087532134078cb1701e22bda1a1cdc708a903c607881530b4a4b6c38b835d095a19cc82188e7132219fc4768aa707520d0c55543a98cfe189437183a91e3912b607885a50e2e0d740a992db0e32253c4ee8aa90ce22ffc33f88ed17ea06fc5fa8be509f22d842b184ac91db1c8428692e50b561a8c34f857d229e45a238bc8b102a5169607885a50e2e1b544ab88ed037618943718b0f16b31524621495782a64b6c4d448ed83762c3c4ab8b128e2f1694078815303762fd496d8b5913b916960a985a505e21c5c0dd8b0b161a26a43728545272e310a2d2c15301e2155c4a787170a1a2fb417889dd0a8a2f9c6e38be917fa1bd422ad38705ad03c60a98b1101e219cc22a8a770cde1692406c93d0c06386a0c4c4f9031116967998ae5000626a41858b0d027623b222acb1101e2054c5f9850d0b4a22ec22a40f19622054c0788c050dbe20340ad83671bca300a406c80d18052f7e1b38722901b26a440680fd09662f5c585919700061b941ec895b17be32da602c0f11297054c36f82f106ce3a8a078c15301e2252c5ae8c0383762c3c8608b0a92af255c44f494b9e6626a2078c153162214342d280f11296115622a804b14df15f453740f183761b5443d889302a614342d28f33253626a45728b0d01e22c4a5acc54916b12fde4538ea2895b2fd42568be4907320e429446bda44a1af24a6c24124ad252e6eb894d1295166e85b859b01692fce812904297e315e44a54bef8dee0cb44004beb90b221c492b4be78376332462145a58aae12cc2d24b5d8a922c3a4ddc9bb0a922d725f1c1b5263a0e525f0c0a51d892f7639981a707a11cd637a868f0e692d061c080ab280d2abe9e58f5b147315fc39849518e624c9c39748fd9eb651f2476cb0f1616421c58648bd88be3ea2427d337161d203658785411619) (ReplayFast.packedGroup 6 0x2c0a6b6d1151ada4eaa6d6c5491be935e6580916b1a8328441048a749a6f1b5454681bc9a5b151c56c4d2b85da2b8a693c66f1a4d23de25386e711ed34a62048d549a4f362c2d894f11a4b081c1ec87be9a3f19bc6324b4181824c5a47bc5b324c210242fe83071aa915ee47b907918e647b20dec9a3037a2b622a7c32d289d0536011814c8713153c2bd434387120d0a572c37b168129be2bc8a6e948b2b945224d1781863e522fac6e30be9125e3548496804b120401243f98c920fe2689c5c12001300e0d69006846b0d7411a4b4b8aa62d2a2dcc5b9180531160328d40862f0d246224117862e045a579c4b515e520b62a0882c903b151c40e4cfb8e1e42aa3b0c6d70ec133e623e8cfa99d30d8c9ba427d8ce609f230ac5470c2931b61528c6c892f1c5424b47df858e1f7a66cc0bf19b1047e0ca811e804b065401241a583360692604d51729d525b66eb896c95432a849d946af8cde1aba5fdd32917f51efe3df8e3127112ace7f3928895432a847878503156527be4f784ff25551ab687986ad1269130636a85b1196e130439f4bf993c6151460449f78a8215244fb49bd937a152c2a189c0937b2d942a289bc97072e0c6294bef96ce151c5bd4bb9871e0e3489c4bb797722eda5d5c1df0ab64fcc06d947c974746cc72c8b269707152450349c7938e15245d04ac1967e151c590479b86f61e6a55dcabb15812e06388870f13f52df656c84ff15a52d8627f92a4953f2dec2a489c493131b943738b7080b7016c5fc86230a222fba1fcc3f90bd5136636886cb1af23a821f5c51109b214441f58c2e80b7016c4c48f0b00b6262496a80391e612a1637386e3170129362d98ffc9313016c4c480a3014e2a124c4c9890c464d0a29ec14f0a7a14ec3688d668a7b053c29e498997f2188c536805b07c22fe45d589890afe074482c49898c464ce44c44a3580723a8a0a6c35d005600745fd932b0496053405a4a1f836e14ea1f0c8c30c463f441f049898c46293454f8a35143e18b431286e316c2262250fca1f16892da69ee858486df000c57d8ae914f6464456a405b80b62fe4311836f16d20fd43538faf1e960ba25b4c05b116a0dbe5fc8a3700b72fe402d8b7d16d20dbc06490c696fb188c02d8b690dba15843538faf03d52da63118bf900b62aa69a18a6d901e0fdc64386a71efe28be2dc87ba80b7016c3119343145d016e02d81d706c6230c31185610d4e4d0c39182e71e121afc5368d4f035e04a46e04a29a56649c202dca2900b528be46186230d4e3ebc4c1441b8e56106a514c8c30c46156467486a726860b9c784857b1551016e31186a71f5e4d0c461805b13073db466d405ba71e28a43118bf926861a9c54f8b69149a2d7c461886d05ce3c240d7814f036e28c402d808f08e60f644f087011126207c90d898323f528a69c78a2f153e2da45268b5f16fa1b9c3718cf914512df63898b7393c2486a5b4d4ed0c66546a518c6e316e528be5b48a2f0c4a28c25b4c6330c5a2e8a51bc55d07ea4b3a51aca350c4a18cc51b4b11a5b22c82527cb7d09fe2da2526ca4f0df6293454fcea5162115ee0e9857a951b2a7c545866f15192a7e338867317052a6e54f8a9b17a12ade026802e9337266c9744aa99a32074c8388aa928312ad655b8ab50ce2308a686c70f0ce222125f7c3f51be644145f74a65963e13d459547458e8a299267ccb5f0c662b6a674c69f0d1a1a9c78b82e92832500c4ef4b738dca1b9c5b94bd397a619c454e43ad835e0eb266ac1f304212abe55781450af21e624c1ccc91305332e001867114f1332635984ca995b13ec2808c0c993309046c14c8f87660ed40e78f08987302bc98e482f895620ba610cbf30dee155c51c850d05ad134636e85df09a12a56389870f15292af637286e31659244e489910f0a862af2607ca67203e1cb2602cb29099a2c72601c3f10bc52fb68af8bec98030124026818a97ff49bc0c54bf58b6a36fc1e2930296bf2d7c5fa83f717f12fd65af8bff17e62e4c36e86230bc616e49a18bf497ff2d7c5fec623101e2fe65af94931a4d240648089ab0a922c725f1cc8707ee16e45f14bf58c461a9c0e387ba97e70e443468d7a97e316b49284bef9dca11325f6c22b056a0a4a51dcfbf14752fa62db8c86875f0ebc2d3457b8af6169a5f3c25f0566487a5f2c3f9260d0dfe196837f0227044c190401980322f0427a8bba93df27bc4f34be388e639543dd44d189a21b4a5d9c6cf17652f6e1fe910729292f269758472978b17ac1f890ce97674d4c2f24bb19a5604da5d5c62327412e969fb83fd1d0e178c2dd8c2e972f029c05881e894731bdc1c98a38972b19d46bd4b938c4652a25b0c1bf16c12e4627f8c0e970f2f2427c8bc496c34cec7d64b5f96be28749c7862d16892d7e9c78625143f18cc50f4a4d89fe29346104a4f8c4a18cc75284ff149d28d65e7862d14692d6e8af9151052529363168a4c96a307947f4471b8e261c6a588cb1114c90c7e18f800e962318b46284ae5a5025372568d43f0cd52ab69798bf8955712cc2a891d09553414468c4aa7a3861524a694aa58dbe12cc3694a9187ea1132542c8c30c46292e7e886a694871b7c9de4a418cfa1a7a191cfeb064528ee52384f9149528ce1c880b4870f0e1c1c480b4864f0c8c1938387208d28ae2ae861b09b2135c1f78c2e8c37)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e0c36a86870d2629fc59f8b330b6612ac51686208d2750040df856524fa29f485d8aea8d0f0ff4276855d1a4612cc7fc80ed0ca62c3c59f8de51435194ea008c612421180636e86e70e1e26b44da85b318ee53fc62189a90ce218044c686532176360c4d244c587fa15745f28167993e11e209fc05b027e059c53286e70e1e19bc65b8687098a310a343c66f0e1e1a1c62f89ab0a8a2c6c2c784ef09191a1e58c84fb16124e042c7cb61163213e458e44c1995a1a1a0b3c13f0dce006402d86ff11261c3c0b384c10b1e26cc4878b1f18ca272c96e458f8dce1bfc44994f1134e0f6429f866f10e61c3c37387a9089e4de433a86a3058e3eb40dc8fe90b1e3194a7789a88b1f26ac2a294031635137e45d89ca8983059c09f84c109be4b72260c13f09822c7c0b381d900b61c3c62f854328062cd226fc365270228d434944c182ce04fc00c93810dce016c37f889310e6349c62480f129de29e464c8ae682cf04fc373801900b61bfc44d88531126207c2608901134e26cc59e8b2b18ea2c7c62b940124fa06241ec856315de2cd40b3855308dd1306260813f00b62cf45958b1f094e137c40e92dc89bf2cf42a38e84898304fc373801900b61c3c3378c430dce016c37f889310e622443878d2718920b441768c99098229e2168cae70a8e2bb20b5c0fd151d04fe373801900b61bfc44e87eb027e05ac27784df05e22acc16844df8dce016c37f889d0fd61c3c26f8abb0e8a19c47cf8c5f0b1e2cf226fc4ef0e1e1b9c33785b1196e3a9c62f83d929a61504881933482d704fc373801900b61bfc44e87eb02d614341788af705a32a0450e93bb235105ae09f86e70032016c37f88930e1e1b540b582d113c22cf4a7389b285a31c3c373866f1b162a9c62f416b80b630740b58a8119322bba0b5c70f0cde251462f413f8dbe006402d813f09de05ac2ab90bb09be2bbc8d4836b05a1137e2ab84ef0dce32dc1ec83f909bd05ae02d813f1e6613bc54b8a98827f04fc2868a6f25c904fe00c8f33027e1b7c63a855d24fa42ec577413f80b6006479986df0dce1bfc44c886b29e20f644d3853f25124ff469184b31ff22a7407b80ff027e15240b589ac827f147c29f86df097e1b9c02d86ff113a1fac44987d1027e188685d8aec82d714fc2a489810bfe42ec4da91d1239a05ac34286f50c412ace28686df0dce016c5598cb695ef143436f86e700b653c4559c3d922062fda54ecb5d13512a6637384ef139a32dc55989a6939b27349078c30939b13ec07849a78e1e19bc62f494581fa1b9c37f88930daa16c4a7883d924123fe42528a2d15da150457548cb87b23fe2416c54313991906a8994e90c36525215dcf6d27b24f3c66d401985760064416870f0dce016c37f88930c82232c53a867115f231944d348cb905a016c00c82bb0c82143454c84b3114e3d32320c6fb066a2bec4658af909ea2514320854b134d251628b86491ce1232e7278af7119613ec57d48cb91961434738863d15321294366926108062514a748e9a95331434a4a44c9977e2eda15dc2bb105a016c26449cb94de012a264c70f0dce1bfc4498b01139632dc3378afb15f2132451049cb903e269c57d8fc515f10aee00c882d0575232e2ab86df217634aa1fcc5570a1a33d215dc05b0a1a1b9c37f88930e1e1b54580866f196e269c43d83d90a8a440c57e4019803220b402d8e9305760fe44e586418dce1bf44488827113221ac449881f15f62bdc57c8a991de10fe615d805b0dce3a4c37e889910d62bec57b83fd09da2c0c6f28a108577016c373870f134e2bfc580854914990066416870f0dce016c37d86d51752192415d80190dfa224c4e59253190e53fc36785bb15f62be45818a9d1a56331c19a88c914210aee3248511057619041fc942701fe04a407b91d91ce2430c7248b870436232a5d4c82d0e1e1b9c02d8b8b00321bf444989a71602347c57c4b8b8a222a5e69187cd1be61b2425a8ed3245929363378c4293bf277c768482d905a293454b82f103b24e0402d86e717521bf444986dd0e1e1b54a4991831a5650642bc8bbf110e16cc5814a9d903e129c72c8bf1110d2a661ec88f709da2c0a54bc2f115f12936526870f0dce016c36a86ff11262a5c57d8b01094e16c46248d2b110d2a5e373887316022bec27a8d26949b016c4169381149a0bc45d44a4d8dce293454786fd1126216c6bc4a8f83b2373a526c0fd15f120b657f8a4d17161b7402d86e7105a00643878af90c2a19c42b08a8f1d6e2a62547c6710dce1bf44488827113221ac253881d152e524c47b8a9c949b2bfc5c5805b0dce20b400c86fd11261c3c36a925315f21854939867117a6307454c8a4d151d2e2e4168e9d00b61b9c00c86fd112621cc42d86d517762f045e38bcb094e16c4499916b145a0f641038b8b0f7e312274ec82d1d392076046881c9d3b016c58086e70e1e19bc30a8af8905b20b49ad8e92905b3a7457f805b0dce1bf4449883b01fa0ff49048ff9094a2bf457d856510593a7602d86e70dfa224c42d805b1e6635e22bdc3f50af622c2743c3d91a753a1602d86e71cab1c3c6214e4f8c925452718c6ff112621cc33785b1196e34947534e1b841a17a2496c3f1125906f638188950e1e1b540de4e058ac231da6fcced3036d37962d98dc1843636fe20485fc901f19244074db78436) (ReplayFast.packedGroup 6 0x1b8c3738a4e861b0bb41b5830c9327264c2a18996946b151c5d049ff8dae52ea4e5d2a9137a19ea4e0cfa7154926fe1fa9456937b02bc12f89bb86a206b41ab49a9a28e1a7a349c4f313d510a62a1854b13d90f5e36883d6842f317c34941fb83f639e44d48e83084e39f20fdc1fb042e39fc2148e7a935310b42118e8a929f1b5c945446380561544231946c928b1c443898b9c924b1174336490f8bc2193a30ac6e70c29069606a81a491ef00ac202461f8cfa522430f8d9691df19f472e48cb8b7617a2464cc832a263a6a2f8c5571db917be2f785f10be639b22f7ce3f0bde392a445cd97286e193a42fc6690cd601c47d3484f809e1012422c1e7216d20b66088c3f184e13cc603479594624282304c6090fb91d866ac916a87af1b3c1eb4745a036451c96147418412109235bc63f124908ce36b82328ca739b472585f31ced18861ef925f1d0115b636c888b10be0f7c2e886b721f5137e26f94f48a9b29bc2d344dfaa260ff42ae93c908f201247c894e9011e029c2328ef685af156451c86f711762fcc16b448d891a26bc2a189aa891b152c2a28b1a8877216c439893326964de2183c845182e15144f44211a71a4b920dec54d0fda11420bbc2f516964ec20b5c6e5250903be37284f921410066001816b01de05dc00c81bd0c2e26f20b5c0ef042205aa0dec05b00321c3c183867114e2137c077417781de14340bb816b82d6006456d416b8032016c0b586011126216c310916a82d705ac0de801900b603bc21d8ad30a96268a21dc53f03b238c40468dcf06ca1b84372818701ea2d8c557854302962db20b5c1bd01de0064286816b0ada1b944df848d0a8a10ea2b6c05b01de143465b83d9221a440c25a92e51da61ea21f2c2c30e5d0c1e9978c42837b006402d80ef0e1e06f43378a8d003224ac4e541bda65a310a077c0ef003206f42668019060e2b642a489a286df544ca7a90df01ee03fc861430787fa03f47fc83e515ad06f60778019060e06f407780190e1e016c3818893112a34dc1f2836f099b34b4569436f81fa0dba1f2c54115b10dbe56d885b1266232c56b41bd81de006402d81bd060f2df456c85030a82152418389c11a4626ea183d35b1d2106f638c81bd0e324cbc1838ada81df0dbc32980190e1e016c5be8df507ca03bc56c43e58ce2006453840ef96fa1c0c44e87eb1136214c44888271126207c567926711de23c45698ad51346133472c81bf280203bc1ec83e512fe0e84240856d09da0a8c0618add0e8234a439c473f8aa631da329c36f00322df400c870f00b61b54381889310f619bc56d436f80321cfc1b784ef1d2219245ed436f80322b6402d80190e1e1cfc6fa867114e2016c00c87031136214c44987832a260ff42ae94e90c821d143b0836f0ca62b521b7c36f2331194e2ae80ed09a6268c0df865303122b5a3b0c019159d1d161fe91148e7f0064387805b0e7e1d145bd866f263e310a3a2c4f915a91cfe00c870f00b637d43378a8d16aa2dec5b88703113a1fac37d86e51e6627140df8f271e3a06241b482c716ee348c4aa8dea8d274bbc5b34621a90a2832300d32f0dfd17f637f8893112a216c3b044c3993e0a6a1f2c4ff27b50efea7a83fd29d20dbe1078f90860707641819381011a3b246e791a927560f1c63d40198032000a18bc54b10590c1e37f889310e6216c2d88cb71a4a45aa181c6dd2345087e8158fd1294602d209fc6cb1b220c5c3974105988215144ff4019827e0064277821f02ee4f8c082421f89de163c10f8bdb0c92213a10fc50324b9082e28184fb1865006609f86010032087c082c4df020a524c373805b0dfe226443588930e1e082c1b78c650ce21d1453d420b9642082c1f285b30bf9087e00c813f042307642ac9381283231dc2be8579193e104a0f6c5b31b7d0066300813f0422006408286e700b61bfc449881f0e1e240462f8671199629ec3a2933d1cb104163248c87101e16ec7b18be280330844300813f0dba1b9c00c805b0dfe226c4298891104e1f14449881f0e1e1bec1338901060e147419a8e710c7a087c73181ed041e476472283bf01da2ec408283e509860c0c59f89b5165a2c4c0df8d5508424f6a181d26104360c0c50d923b13010f9650a821b16410efe37d851d120230146d08d210206036420c8db31cce0c2410592392222253a10fc3d91ebe399c1058e5917462cb450b85531b0e1a4a105cb191612102459041ed9c2a18f436e85c90bd2398c36686c7043e00f4a248e671c8a0efc0f6820b0f2a1fdc1f284211cdd0c1e373805b0dfe224437d86d50c92494c64383f7101e0cd42d68e6523b239c4724812b1b461884261873f060e04946da4621942a2324590436f8c4226a2108c601027e1b74373801900b61bfc44987d10e1e15841088c7729263cc41b2836f0e8a310c1688c99103b29e42a38a7e8e8b1b9c02d86ff1122209c44c886b0ce2332c54188f714ed0846643880f0b76307c93382108d0f327c82b829a8c031804286813f02ef0ff48d48ec9193a19040bb4601827e1b9c00c805b0dfe226c429889910d6224c3c183fd09da131430092891a462a7431085490d0e2ca2310c9ad136a37944c0460187fa13b42ae86dd0e1e1b9c3008c430ce218845948a7b037e49f4349d0bb15d118861fe84ed0aba1b7437386ff1136214c44c886b1126)) (q (ReplayFast.packedGroup 6 0x207c0de8019061619fc208937b11061a8c163854a910728c44a544118f4606f400c830b0df61724078841115421c0c449881f14f22ed453e4411982a1bec339888312421042185cd8f0cfe0c2c88b86cd0d8e22bc84c47a3837a006433f86a30d56363c2e489dd0a2e173e9e78559134d152e99786ff11321e8c2a58a7914e2263453e8a7b1506282462b87111442173c11d49dd8cfe0f6c34f49a7a35227748a786c70e5d252e33986ff091a224ca0d8c490e222862441c6730dfe1234449941b0bfa1c4430ac3df163515e612d8bfa87b71bec32741bd837a0d2e5c9805a837b185436f855d1dba1854943932f069619bc0de861507b61574337870f18861bfc65b928911260f642598873236a420c22791d087b71c3c1ed8b5918f629fa1edc9a5048226320dec6150aba1b7c76e81bc87130f6444141bd8c2a4a1c1a58615265e1bfc44988730b9219442bd80f1196e0f6c33785b107b2161c25f870f00ea310c2bc81bd0a8a0e243d48aeb14fa113ca1641bd90e616c433786d7134a26344d68241145a12ac32c9083091206f22bcc9a3159a29c42a2824115ae420c2bc894a8c2b283430a834b1202269c5744b19830632b448b4ae996fa1c0c3418898941b0d2c387866f0c2a2ba450686e71202310a574c34b1346263484889808c2b185420dc35b06f64ca475186bf262a106c3974ad58cea10ea30ac615069619bc387890118be268c506cb7d1b5a2b6230acc6106962834337870f0c2a240462f8d14941b0d2c38785b100ea31a499786d7141a0e245748a7915ce2c6458d82ed027612ac56a4ae98b621b5c5f282ed14e62ba427a86fd112634745074be58e1e31045748a7b164e2f942548ad59f762d82506d32f14e22b4c56a84f50dfa224c5068d1d90b6527a634d32f134a268c4d589ad05da3102630c55922fa1534422909a96132454078434b86960eae4e48002873f352c36b89a5134626bc4da89ad05da2c221a5c3ab250e000c1cf830b0696352c94486c90dc249e45e586fd1126506c4c68a7314fa04ec634439fa50e0e7a0f3c35b0ab21c8c35f86c506f63b9c7ac9321262a1cbc831866303ce3b3423791ad076d0eae1d58c6117e2000a630c8bb03a6000a1d5c3ab0c2a000c4808d150dce0c2c6a58c3f18c219cc5894d1594e22df45668ad90ce61c4c6d64615931a26944d189ab136219cc38986148757000c1cfc07503a734548b181d307560e7a68ad4190ab219fc8b194130afa40b4783438987122114a01468386c20b8c3414cf98fda3f521c4c3891176156481686a31596115c784423588be08dc11a86cd115d2ed61ef8bb499eb00ac0aa4ccb89f2251a654c6f7147219fc6c78ca8973b0e2c5d547358b7a4efa355cd9728ce2e72354c56306d21cd22fec6d50bfa1aac3549174924b347400144638966118a2a6c5590a9923261fe88c8827f080409f411585f2045218ec5c10639170e2e18924896b12d480642d385a637b2025c8bb00952ffe9928bfe9073151441c4c938182324a664c3c119f1090e12192ac8697363c1a5463189fe18c2267c4cf1805071ea6881c6998f07841dc4217842e37d25a3c253168e47ba656c37b04963ef4a52907d19331a2c84d4c7b84822bb2634ca7f14f6421c53e4c6194e229cc5418a7b14f20bb42d78c4098b73fec50c4c49892e310c104871114f9310636a84f51f3130fe5ce8ea91b2d30f61968379061d1a0e84d86750d050f4e19683d28be31b7c2f849938cea4dfa24bc4971326310a61aced511dd309e970888e983f53ec6ab4c1180da01c429d4c0d9dc23dd2603c2c7236101ee05e807a955b30d45564c05985e3fe25ddc6d51776224c37e86a9244d2eee40f8bba975719fc6bd41c992be4ab48af8baa8203157c00e8101039120169d28804975748f4190431d85ee3452131c6f91df20984755826301660c7247ec1df0ab62eac47e480187021bdc4004b538e221c4c5a94bf785da0d025f8c35b06f60c1253bca770a0629fa5f5d413073d2f96593813b135921160e9884497c7158c79f4bcb9796140c99b423986ba094c11c4bdb993e415c14a4bd38e420a6a5e5cb2909f62c3a4eed3d713b92efe222851c9777332443d433d867a366a5dbd3d71f552ed628091b28ae3067c2b841158dee04525d8d0a51ead2ea67e89162974f0a340428c0a94670e4c5194115872604541954ba3825e16aa5cec67f0dea4dec0a9c5bd02a51ece22c80b484ef09dc3d98bd897132fac8b54b878e521cac6544b8594b205525b3ceff01692d8617694aa96272c4c6fa4b5da2ae415234dc3830d352c4e4cb8c4293c72c4c4f184ab13c90f7631485b128420f72589c4a9094e27b2584c4ab26d925264a48b750dd22e124a4c6eb0dda30f226fc94909bd07fe116946703fe50ca57bca3b14d2296c2788a50958719fc81e86670d8e2aca554c40919f9280e89888da93ef192455449f3940627ac27889f2820b27dc0824abb934215245614ab3953a2ed454b4ab1803e023a54bc67f152e4262557c7110e262e222ebcd3d1b0200321f2c5d7227616bc62d4231846231a41f24aa78e261c3c5d34a9d9d5608643974a9982ae06b40d787308e77160c39d4a97a06a1cb2547c3c923552a362b7866894cb01c40508aca9383375c4e049938d56253a2a5c9930a9615145584a4f8a464a542548c0c932f) (q (ReplayFast.packedGroup 6 0x13ae33884ea912f223451c8dfd0169208e0658ec08f87083c106802e8e6b27bc4f9464585f60d6230cc3672a3a0d621d4d1430d41098e32482630bd2415c35142639d861a8a130c7050d4d089e6a08b0081d7225c3e140878696021c07c86f901d5054e60e826081f302ac00c40eb810e1b7c0a984b31a36375c862801901d6089c9df40eb82a6375c0438d1b003212cc86286cf239a03e40754153810e17b40a986cd0b5a098c30c80f9236a0f6404384ef232624cc00142638abe22ec9fe897b07b20d941af88e90d1228241d4422787de48220a9c55f1fae054c86280f50dbe4efc1f78af308f205fc3914153810e157c36f85c90da24af47eb80f51d36089c1318df302a5098e9ab8fd882a74af42af8fd71d361b7c9d5926b04c6084c18e4087a5b603d42de95070cfa52246cb911708ba208c0438ea90e6a19140a947358dbe431439a40878b7a3df40434823a91211742de867d222e541c4118d13010f0d940438a4282a71b240a94a59989a2de410d8a62917b265c7d9469784822ce48709256846f43743678236877f08342ae8697185e0efa3d1c35f0aaa117c3d191f50a7a1b3445e45c386ba1b7411a85b71d7e094c91b85c317f60bec86e8a591d3e4e7256ac5590d4e1a8c3118ad48e6f1cdc20a4145828a4112656c05b0dfd329605280a30729328e302914698f71084a67448b8eda1fe4273848b2a46469a634d0a503f1318e28d8c9e981f069c0d49218879f0f3c6074277859a09da3e1cf210f864b0a630d1df112e1a8a62dd46723be0a5247bc01d11ed315e05280a3072a4dc2624c2b71e4131060b8945f1e4130d680d91470e5930ce17c8f0c982b113c3b04bf5a06e488c2f14be58b0a1cb25f1cd471b8a351c6a18d849773175c6a284231a7d2ed683e829a9753457c6fb835096fb20ec29145bb8b76386a201c6cd08063a6a5acd3570e592d1e36d8eb89637023c00e804917892bee32486dd101e321c2dc907b0d9a1b1ca0e452f8a5e1612574c6f909da18f49508bf500a25162565c6e50dc630ca559c5b7222d2a8611590a5001d0fc61f88401276129a636c8b1e900320043908b5093170d7497348e794d215244c541c983921be44734a5194d2151c52848238df2365c7549454886b1024740843510451bce2e494d30a8e20741048a14864328641048a7c863f1bcc36d831f06412a3609d8b3a94ef23b42c28922947b029c22c8aca8d670f7c3594a2d9686151c5924a21894e13cc49a49b7a0fa0a5a359c4090dd2396478888230ac621ac4db872c8ba31acc2e8494b894e2f8a359c6b312962182506cb4324022c922e7c6f70b9d04462ae846e81d704440754a099216150448449ed8a92150427c89ec9407116456849dd81064e324dbc6751a1d269e61a9488837706ec3344777993e318c02f420b84161dda4a5c825169d04063628eb8810f021c08048db889e0f646ca40278036009c20293fc8d2f15742e183ef08ba0a1c23b41138726044a2f3d28d0005173e1c591e681eb03d40de85c90b9e02341b28dd3132e3eda2e7c0391d7103ee36486cd0bcd03d60558019037a172407d80f50b921bec0558019037a03ec45d91630cfe52a461f8f6d279e173c3279133088a42647a586c71fa62a3207dc1bd015600642b091631eda4f3c07d835f1e62438c18286c1209650cc34b911b194503ee5eb913311b503d698781d905e24e0445d856106be460c07a80fb12961b14360884d0106359c2b749978ac2022491f498d8376041a4a5c5611d9a11e4832845d109d22f676686670cda020c7ba41498dbe12cc45e845f218a518c86981491f4e445c3928f82927715841af92af0f4522be97a9363163902ae1a580aa910712cc3f240f5828e03d40c247e58b02503a3edc56106c646dca3e80f52795186e74d8a3c815706f445a81bd0ac20d8c0558edd22fa438c3628f0b06c60dec9c59321262a1f9439740ab837a075c37d85c90fb60e141bd80ab0c36302c35186a700ba222234cc5810d3224ea30dc5c904261f6c30d81bd0ac20d8c37d83a70e4633ac6558cb929a60b9c1b1856121c61c8c1d38ae5209a124467282450b222efc67347db837a15841b1839702b60edc441806b01061c8c87187310e5e126415c869d016a4ce4a538cb319a233c40d981af1a06326c65280c10fb5220e0de83630c3615848db947d01ea220c60e90e30e6206bc6e18f5a9107438c84c484da38a19a412d802e81f703ec9b747b388be020c86547a388be4da229dc6690cce512c3d941458ac2117c0a2853a8c3721340de4601805a49022bcc579136d179e559943287d715bca71439f8aba144430d83ea837b0e7c31181bd29520062208c35d04a6179c04580850b8601ac17d8bfb13762ee42b784590cd50e7e0de80190822363c1cf835d04a62d1c81e838f08b22ea21cfc1bd00320c2c2088601101a28c43d188830dfe224c44e839f0fd606fc7f883a091072bf46a4908715f51e8e5998ad913622bfc57686e702761bfc78d8d108c0315345379003227e458a2a5c67d1b2e1a8c01c82811d4510460de80190f460c2c208854b115e220c30048af8cfe37cc4df86a308b203247b68a02910706f400c889d0fd6226c4298a75131a29fc53b89468a9706f400c87a30616203433992891462312462d44118f4610449bd854b0e06265c37f454b9126) (ReplayFast.packedGroup 6 0x5072005c165001501f600386cf0d961b440528cc304ce09ac12e8e34801713346cf400780fa391400583471c8602dc05180c5019635846f48591000e38f40c6815b02ca057c6cf8dd5099a19ec1bbce410a3e11f467c91ca831b03146b08e43000e38f403e8e45019637a42c88347016e47dc8088754800f001c0c68e3e800f390c23f80cb1bd203146b0807d1c8a002c1a383e9102a204c3fe88090e9e467c6cf8377000e102c21fc4e5085f04646d74377818a35840658de9233e367c05b80a300f20ddc0ad815f0a3e0b4633d8dd480fb002c03e8e3f018a358472180cb1bd2033471b834705a2392c2178b2e85a3015c721847f05a2032c6f480cd1c6e018c1a38e43016e0a8c0c98738885f204c3a784ea86ef02dc051919f00f22c54217429f86d20e6466c83b9128102ee3958e4a80fb19b40058cc3014e01f4163844120361f7430886a480fb10fc304901a8017390c723800b0b1a047a005ce47001638fc0628d61023e018c02b8e43068e324c2908e4309020d1c0668e3705460a7c71d8e3509e6205440987fd10121d3c03e8e41078651043bf845109ce375428f8daf069a056203ec0b7014a198c05d8dfb03ea42541bb8267069a1a6403e45219c9619b403180571c860d1c1528c93023d002e2418e471c8612040058755103613ca005ce470016148472083cd014203340658e371bd20a9414f8e4b1c6a198c77280bb233e154c6fd8d9f291607d455b469982be3752290ce43090213cc40988090e9e1484336c0cd1c6d148672182a3053e38ec71a80c51ac214840c68e3c8a43472c8fb851f0a42056c6018dd489e70d1c72180b70935002e0058483818a3582005c00b023f032c6f4400b80c6390c7238481068e029424187ed023e000400580cd1c6e13cc720807b08a6099c138826b0ca237ec84a8e3489e7017476a4483868e390c05b8fd4868f390c053841f068e391421684271c7a3f8c71f442f9b3e133472043479c86029c1a384831c9210bc2794483868e107c65184831c9513ce83a8e3c8907390c2418347083e02dc76a8e4100d204c406680c5024a37a471b8d611b5e13ac152805303223dea1a3ce43016e38fc06680c50196015c23f8e371ac237a403184eb0e9e0d1c72582a50cd90d1e0668e3700ae390c23f80cb1bd203146b0806309d61d3466c8e3b09e60d1a336cfb10322174e0928dae89e703146b08e43019637a42758755103611fc05b8fe089d7467c0958d9e899b056c0af8dd501b646ba244d1bb1ba90d1e3958e4685a31cac71d42c98dde4b0c81a872e828f3224391414585920b442798147091209043a582cd028a133416382ed0c8e1a8433a84eb0b661a14560414585920c040a2834700322942266c2d10592051c24482410e960b1c8c887d510ee1f4c42e87190f4216c492b86750d42188c33685d289130d1c00142d19202051c1338347183a0b421a3c14704ce240445788f317ad0b2616484cc85e73d7483d84bc859f4bfc8f042c98592188c5af92cd14590b2616782c9221628b2164ca2d0db6240479882c9028e099c45784f305a21e841a382f314350d1e51682c90a8e1e8436d89011e620b4427988af028e099c50a82f3998a0bca164cac10f42051c13388af0de60d1c001916b10b2218c43882c8859f1a640a38267120222bc47982cf05e72f5c00142cf859e224c44e887305910b3e51d870285931f643f58901028e099c45788f305a2090428f84f302b61c643d9836907360e7419d833f0592063c35c82f30cb2196c24482cf0e791ece480814704ce22bc47982d104821c643d94699828e099c4808719115e23cc16884f3059a1a64449889d10e61fac1cd836917ae000c12087b392aa35ec4c98ac08d33163c38144f3828a13ca336c14704ce1bcc48f94d2828b244c48088af028e099c47989270e3225ec0a2805b13b201d4055881d17de24ec37382ed0482455434c869b0fa221cc81083410b0604e45b3414588be1ecc0a28eb31d6a199c33693a71ee9244e4c58901115e051c13388f3124e0d8c29f90e31d6a4fec4cb8a090702244a504c53f115e4fec4938147120202ac40e8bef150a0bb437f8baf1226224c49d83690fa24f4a4cbcbaf00b5262e480853f29ed249e5168927120124ee62985471845244e10e872f0e7633a240eca3517311e8648f8b3c8d03052c5e641478d022074489814701ea28b20a3c81d12023c2c17a89011276093c798898b0072051c3d08dd2927724041b28357029622ba489c9131202499c59e491f8a8e2c7a489c5471202499c58f48f3927630723d0c9971ad90bbe6e982ef11e51a0636d89010a7e1a0487e89011e52244a340c90106ca2072279caf90a8e2bfa1fbc4f31e9d0f4e6d48fdc860b1b3c182834928650c0e1b2830286f3157c63b413fa43a2fcc09f88ed1246415454e832b036607d47de907d122d096e32483f714da2c6c5e442238dae29a20a7d2ad12be09640a7866304461a8c1738d3107a5088e22c814e8393247c0ed80b4829f0de43d0835b12be096c17a948917520de40a7832d0445053e1ad895f05ea09646bb92ad06f2199c34081c9029e3c241db907d219507261bc832d03910146028847293e7084c66089ef9446521c543497b86c6381211cc5b70472034231fcf5d058716d431f86f126063d8405982c3082a4022474c4ef05ad)))) (q (q (ReplayFast.packedGroup 6 0x35840ad844f08d238f421680251b3e00ec7bc8589090204e404980910182030c6f48e37023a0a0c7bf8daf1c6a37ec27181ef0ae212bc41c4011804a367c00880151bd100460088079091e01cc72280251b3e390c00581631baa04746d780351c8e14cc7648eca806b02f424084e3009d00467228e3f1c86109c71f8e45004a367c721800b017a056c0b18dd5023a36bc00881991c8e162401a401189ca11fc0008cc30b0e00d47238533081a167469c829d0022067439183451c7500d623f848b1fa900ce0128d9f002b05940054013884e004c71f400b9c8602f40128d9f0066002c72280351c7a10b426391f712fa1d4400a82aa806b00d403cc00118dd00d60058e451c8600946cf80331c7e109c01a400b9c8602f40128d9f006601cc0058e3f08823b54720847d00f21d5440d849f017604c48f88de90b1a391a05dc4411daa11ca005ce43004a367c019847f017638f4210800a8177000422388d8809f018c0128d9f0002034c0cf87c1278a0a743b78d310e9e467c6f44047817e3f7a020c4e109ce174c722403d8d4e3b0c2f24037800231bc01b84411daa1ea201bd1a9007a00dc6d78e3d1c86391421680251b3e131c76a8bd509c6391c2ce846e807b110c4ed8e48806f047463885a91bd238f47218e45085a00946cf84c7006e275c2218e490e1a26144f5863300b640fc4f44037804a367c0ae8dd50ab250f42374025885e00dc02080db1baa0094095804f005600a40238e3f1c7a391466181271bd2390c2d480c10176110c724860d203e392c2f68a01065237ec40a803d0b9a3dcc3f9886f07ce17ec27a86388177011c71f80250256049c2d48495204d01060278e3d025639142168e42806f00dc0128127008251a40814047809e38f40958e45006e00942c38423008e12fc2ab84d701be04646d784e528ea20c43fc876d091651042fd8e4709123902023c0370176358408b80471b5d045e01b80250ab204ac722804f1c7a108c2728b0b1c8611bc0af8dd5024e036c8dd9058817700941ea804f9c86013c71f812b1c8a11fc2138117102204640938daf1bd213940c880ba822f013c71f812b1c8a049c1f48de8809f04ac72283c5087a04646d781171c86013c585407d9986402a01bc0371ac200940bf8cc31d4501de2348076806f01f47218025006e38f409e812b1c8a056c2c381b90b5205bc71f842708fe10bc0c888ad09ca02ec3c5416f887a405209ec0b903b237a201bc037017201f201bc42f006e056c0128587198601e43a98791115a37a40bc8ea281b3163c506404781b2011a08fc43d1c7d009609380251c7a04ac7228e43023e107c6f4843d023238fc6d784e508fe064405d881107d102ee3fc876d0816005408440778f3e3902012c12b1c8a390c08f841f0176391c0938de9085e12042c484e3004a030403b40bb80fa10bc721812b1c8a1644060811f083e02ec09e8dd501b606bc8dd837702a904f6721812b1c8a1644060811f083e04f440a84a2827b000405d813d1c8604ac72285910c56358445481390182462408f87fd1ee6510c7b88e3f092a110c724816f036a0f820b7ce4907b238ec1b583991c6e3dfca72904f1bf617ac1aa85cd174104f6721811f025639142c880c1083e088205dc1911c8604ac72285910176056c4e1878f0f1a1ff47b987790e9e510c8fb8e3f1ac212540b78dd501ae3dc409e947f1d8e147c2c281b51c7646fc1b58bbc82bf3b5c505411f825602ec7228ec71241045e27190131c8d02ee05d80011aa5013e000842d1c7a013c02f40bb8256391405d84431c7e10fc05d8117088638fa08bc3f51c7a107c0958e451c8612fc50587ff106e14142c8807c817704ac548812b07ea440c05d855d0f9a1b24189846e817751946f9409d8b2216246f48ee91c8d01f60938de880f737a40bd817d19861c8a01ac47f001702f424e8078800f455c04e40018906000472380cb1bd20654721858d09020d1c05b849b102e1e440e2800b1b3e032c6f480070146056c0af82d08017390c0008e47019637a42c68481068e02dc019816525fa01e2003c001000e1b44a15866d000e00d40ad8f6b1c76000472381a11c8602dc0658de90b1a002c7ce4035806a047a03bc847102e1282002c84b000900d60008e47032a390c2c680b7038a002e0008e471c860d1c61340058f260712000c0050002032c6f48007014603146b0800b02be05946ea8d9f01ce055402081030256440a005c0011c7a390c0628d61019a38dc1a391f70eaa206c5978e4b0e56033400280cb068e017400540059e96000600380cb1bd206341a38e43016e033406280451c6e358403180011c8a47c42238e3f00ae11fc00280350256367c0c0803300fa01dc3a6829f10aa38ec15280ba806b032c6f48045018a35840008e45000a111c0668007068e02dc05180a50016045c7b58daf1baa070c275400b9c6e37a471d83b91f9500160ad815f02ca37546cf84d5242d00060628d61019a38dc00380cb1bd206341a38e43016e028c2c8803502b6057c0058dd51c8201f4744847d00f60cdc1a78001000a1ebc71a4035800e032c6f4818d1c86270c3c9881b04ba00d41e283e91c7d097672180cb1bd2001c0c689c30f1a1d3c0628d61016e01e20c6c193032238ec08b8dae806b03146b080070d961b440508cc3006a00cc6fd8d9f01ba) (ReplayFast.packedGroup 6 0xf0c0048e430b1a0304243849b102a00443fe8ff480230104004c00b1c82002423e8e42801300447238077006e392c01a8e3b0022391c0dc80250002013c004803305523dd40d98136801300447228e47004a367c029800900ae36bc71f816f1c7a131c04940339c8e00dc7258499006a38ec0c980111c8a002c7208069004a367c0008f8b0e8600cc6b0806b007e01ec0ad815d011e375413381af016a0ae43b88e3680f7064c0058e4100d221543c589c31c8500de01b80331ac100de0088e47006e01de03d8e42806f00dc71e80351c760ac40088e451c8e05bc71f80571c86002c7208069018216446c9881b00ed00de0088e45004a367c263803700a600246d78d511ac201f4049c00b1c820f040128d9f00760f8c3f787f50fda1da422880f30a3e056c0ae923d1ba900de0058e4100d200d471d8193056200946cf803700fa358405c94c11f6101f620f8c9e806f004472280351c7600dc027c0c11c8500de0058e4100d2064c15883c1004a367c263803b0eb61fcc1f14035806635840088e451c8616440608e47004a367c03d80371c7e00d471e804f287500d60088e451c86000472380331ac201ac8198e4b00f603042c880371c7e002c72083c3006a39242248014806b448c3fe8034806f000403590331c9606d40058e41092a00dc05a912d053a0adc71a8e371a2e206466488491c7a19e41e2843d205101ee722841f085a109c71e90151c7d00467238011002b00cc00a40378016000480e81b5225a235a00acc9f1ac100462238011088e002c3d440118022112c71e800b1c82390c0608e3f1c9200546ea81af18f6205440987fd1012042c8e585ef0a3e4b4a00ace43018200946cf8c7b02ba035401d91a1102900462208495082a00948f8800b08e62bcc01b8c630a39002e0128d9f00f637a400580151ac1002e0058e3f012e0042005c07b1bd2390c0058e3d01763754032818f017a037c03e809300e2000414e80b5036a38ec15882a90546392c71b866305062ac412f40df804a01ec6f480bb1baa063c032807d0126390c235800b1c7a01c40009115030a0d7c05e829d016a06d471d82b10552392c3318eaa817b108423f805723f102ee2358cc3276a024c000807100fa06bc05a8533237634e400e808f071a053203ece43001638f4210847f00f637a40608e470b1a126c40a87fd00f9024e721800b1c7a108423f807b1bd203040128d9f0922115c7238093032a16340e2849b02b605744088dd5091648f46d740938022024c04b8e3e8127002c71e878f0ffa391c03ec041141501ee0988010802f108423f91a709ce1dd4401902e801700440128d9f08d235840058165002704c46f440118022358405d807b02b6004c6ea80171c8e066c0128d9f01aa39147dc87630eda511c6d78e430f2e00aa03dc07d0022358400b8e470026375472280251b3e11a464e8e431c7a10b42c484c700f6141428384e30df600dc6d78735023a05746f4407b804a367c06a883310621d943b68fb9288e057403d407d8022358400b8e471c8a00946cf8e3f09c211a47218e3d141652fca1d4017802235842348e3d1c8639140128d9f002e38fca1d87ef0fe61fe440a944307d201ee6d7802b823a37a200bc0111ac200ac045808d004a367c72284691c7a131c01d8e43085a327400b80131baa03541e6807b1bf601f47dc89d70ed6110c3fb8e490b9a0f9a03ece3d1c8a390c2168065004a367c0ae8de9023a36bc029819700fa110c7f291c91c6e31b4725407d804a367c6fd8e451c7a131c64e8e490bd61c342e68c251732016c09d8ef5182d01ee0088d61005611ac03e402b802235842348e3d000200fc047815b00f600946cf8e450026375406a818f0f2e390a00bc0111ac239140128d9f0056005c26380ba805700446b080251b3e00ec05d4017866e00946cf80131baa00446b0802b1bd2024c3bd8767002e02ee2348e3c802f00042068017004a367c0098dd501aa00446b08e451f72056c038803f1ef2092c22d82fb1dc5024e00b851f066e00946cf80131baa03540a081970125005e19b80131baa00446b08e45004a367c00084691c7a00ec263802b1bd2103400b8ee51c7e390ca1d87ef0ff2510c049c11d1b5d00ae06a815d233a401200bc01300223584038845d002e00fc17d401784b20e341ac40138022358403880010026391c2488533035e02d400b815b2376055c014801d0056039c0478437213e092c1ae9033056e247415340179c8639140088d610026391c248853308d238f421680251b3e131c01d81af000201c405a80931b5e034c7dc87630ed61e9c3fc87f7288638fc25883e3002e02ec69c816d1bd216445a040bb8ca20a7419b8259049238d2049c0111ac2004c723943d02da37a40b9853302b2038424884691c7a06bc0008071016a390c722803f012610dc12c85792066217a049c42d004a367c263803b077a0f341f18e3f009f1fcc01ac81507d1004e72180111ac239142c48035009e05b46f48195018207143c9881b0026223a027c035002235847218e450b12158c0128d9f08d238f464e84c725ca279a01ac0111ac2390c01f8e450b12120403880251b3e00040ad84691c7a00ec263842d006a126c40a87fd1ee61fcc41a8adf288e0f8c1f385071c7e36bc1de81bd091e417c20e93b1064d00d67218e450022)) (q (ReplayFast.packedGroup 6 0x6840e180370005070e2db8759117a2ff40cc80d121be0f645dd8b1c8343067c59f8b3d0c4a534c24b418d831a2cf20cfd493167a067c35580f8833f2d7ca498b3d14fe286ca6986730caa255457f836907160b3413b8aed084a24920bec05b14fe000c338870f02fa05149448b3d000616c453f8aed048219c42a884b3033e21d432d844f1556137459483d90dca024a0cfc05b0006225442e893307b22754881419d983a0024944419b95da009453f91e30cea1b8c5af890b0f3a000c12085b30cb221d443c88950f721bf40cc820716720b1c2a7419989de1bec4078db11241063e5768b5f0b92478c33a802514fe1e74001824129a62e220c6d4d31f110046008818d259a004600883311d8e13bc008864d161e191c59e9497167e1bbc594929f028a1acc58e40119436525c59f8ad90022086c0c78000832b2ca40a286211639063e50d9497167e2b6410d86eb0c9a2c3c3238b3d00122bb43828e5715fe508c3e5886b0bfe2ca20c6c6ef2746004450d9497167e1bbc10e800915b21b6c5878b290e6e2aa20c2ccfd03031024594417d98861b9459441799f8e00020b7cf310d8214ea0b6c6dd1db9058e4a68d4d27a5057e9af8dcd09d10576289918a82b324c430b415198e62d620a6c0091bf105063888df4827f1a2c85b85831a9d04f64a68002826f4a6400c8dcb06f61a74399411fa7a2179208bc5e107ae1f0a06fc2f50679023e2be857f1e11012e02580df0c92023ca0c9403193e4e32085c0c92261040e7d08ed281bf012ca0185592826506445d808f13bd03560048366809707440f180d50d3e012c39786c704c5012e0f181d10096035435181e514de44c206ac8bb216d012e0f2804b011f458c2db93e10dba156439180d5051e071c06481eb0bd2100404740d59d92458c2db8c8711b902ee2d0859d25c902e61d4943680df4f54463406d80fe11e2005c5ef1df5002605c8553000e084c63b830b001206dc50f8537068a14b2004c553000e02e4037821318ee002483c85e11f9e1a9a004c553000e02e4037821318ee1b7449f830b1eba10dc639806d0bba18f4323800905ea274a004c01923b2002419a8b4d0176086c005406d80da40c430c406f8aa623cc0a5835f0f461c8c3628eec80db07d45f340078616154c03786dd127e03540038151254200640368bc50c8e2d3419a80090176086c63080008177006457040098032288a003c06f0aa6287c003924301be4ad2003c553143e02ec0378cb10aa61b7449f80d5066a00242f285e90802098c395868d0e4a3f5c865864505f631cc0034009901e4a842a994fd0dba24fc00c8b4d0d9a1b1c06f9449000200242ed8478817701bc98080ba81bf1cac8ed40d58aa601bc98080b901aa01bc06f8401125a154c7eb86dd017206dc21b8c7305ea0e2c37b872f2632191206fc06f125a154c7eb8c77017241e42f488cb08ae06dc21b86c70686037c052825f2a11037e1c380b523b61d5c6cc40bd880a11e2037c10b0aa601bc31d80df036e116c21b80b9017a040c23c81170e56011432241178aa6042c23c86a320ae1a7a085c0b900de18ec05e8f788207154c53240f393de32e2070d4d3037e089a06fc0b900de18ec05e855301ab3de423a40bd829649ac38f86c506ad01be05e845f036e160c06a871f017a117c0db8c730172115c03782b31b4d01be037825f22ae1c9466d86a281ab02f422f855301c206dc63980df0c4602e47e088b10e46438c36292a91ace09542bb946110da4b9c19a80d51971038629981b681bf02e405e845f17ce080c10081b718e61a7c395872506a61c7c36940bda19602f423080ba81ab470c4f794d3044e036403b40bda1961b0c9b480bb9ef202e62a9835d017602e429e8723007202f414d8293010a3dd435140bd8172154c1ae872318ee02ec05e8287219502f601c86c506ba34cc14b8f9b010a40cc35140b981760d742a9853308ae02f4391835d0d8a00e46b38d9b06ae44b404280b8817b02ec22d84570a6601c41ae8029003a0bf46048d6706ae44b47e880850536154c63b91dc8177154c6088235036e154c1ae92af0a6d02e61ae8297053611e412787d6813b081c5c44097827650040df8b230ace15a41ce83a106da09cc83340938006016c65b407b89be0ff42ae850d01fe12d4320807988f2023c941811080ef06fc4bf870306d221fc44d404f84360002020c4c1122a28a201fd4a71bfd00ee2dc82c2806f016c72a40359f7a07840e78033a16e426a015c63d274100961718361070223b449186f717e61e747de81a9027e26da009c6f12542004c31f40158aaa1a02009cf150c964a8427685b507f610e466a861c8023525c62040099cd6194a000c00100f200247228e430002002c72080251b3e38f401d83c1085a131c1f1880b0fde1fd428f87ed106e363432880110886392402d85070b0e0272008c00b11990026004801280030004004802a800338fc0048de91b5e000427281311c8900066d7800b1c8238fc0009441001237a40988e43084e3912000c0251b3e034c0058e41078612140008cc30ff61ffc4048ed908a6469c2fd94bd0ca2391c6ea8e3b00da40cc46b8613069a1ca45ae4009802a0024721858d0182002c7208487004a367c20f80111c7e00cc71e803b0782126c40a84410fe650e47224033823e004620f800b1c82) (q (ReplayFast.packedGroup 6 0x1bfa110c2cf17b1087e5f88c1c840704d4384420181fe03dc23193b11381011e0c9804683df476462d41eb815a26320ecc559147907461fc8508838f056425641c580122f5a0e1c5c11051065e0cb947e8343544c5d2419f8aa6220a0cec5530fc9066e5188948820f1a440834199875a34e20cac06b174d063e2bf8b86831b1124343418588922f6a0afc365043d04ee8ee8154817302e4851411598aa2dfa06ac03700572d0c009803b01aa0454055802b16790456009803b05c6242c2a740d5806e2d0c009803b05c603543538649167a02ac61e818e81ab00dc009803b05c60d8448588b1124214742a78b0f167e2ca42048a1b006e2d0c316803b00262b6406a821b1ca23934651909a81ab476474b8182806f00ec98880130076525c59f8a1b161e25643238b3d06c2176401b403b81aa2cfc01d85bd0cfa445c406406f8aea01ba01dc03b1686006402d81150006035459f890b0276057c93a8b3d179619bc36f870f0e0637d4449928910b600245a584b3126621441ec8c0482bf1be45a18b0f0026242c0a28b1d124208cc3818b3d11261b742da84ed2542207c91b83d907e208347f693e682772c3c009926717962cf404381450d5a2c7201dc0d5167e3c6428980d5167e04545878003028a2c749638a1b00762cf431a82328077190c01d92a0822b03549bd8b3e81ab004406a8b430c46286c3178629161e1d7c59e40d58c5a286a01bcb1d07be051459489370869004601b86ef00223cbc5874011806e004c5a389b100224a2459986ef15fe2ca406a8b3d022a2c742ec835d15da04ec50d929f0f8e2b6208ac9370d65035601b8647259a17b401b86ef0026191c9f68231083e2b6450d821b16521d146e440d187da0454525403796861b8c37f889310b6004c485803724ce0d9475c8561011a2cf401c829b0b5e03d4103815e806f2bfc06a814516861b8c009890b0dfe224c44e87eb030a2cf40c685b7006e49fc068418d95fe2d0c06a81450dc61bfc449889d0fd6061459e8891104e2c7400189f7003216cc5878921031a4814351418d858e46c41b492971652158c1fb41858daa06f437b81630303000c387929281ab2d0c37186d515fe004c4858f3301aa2cf42d781bd25361bdc449889d10e61fac458855d06ba2bb40b18003012619bc1ec91592512220c7fc8aab089e195c33a817d8d4635ec1c98fd082c742647a1916282bf1bdc2ea916b07b2000c84c916308de0e4c22c8fd081ab004c36f855d07fa36f41b74037a4ce170a009c0d5167e004c0038b4314fe058c323864d167a2c3c50d85af23c221644328181006e199c33a815f165100de0038b4302c6191c59e8a7f0ce6534c3268b0f0c461b1c01b817c830305f406a80071686058c32691010c8e084ca698b0f167e0ccc0c08e1082fb001c5a181630c8e2cf406a8b3f14fe286c8f088630f4a534c3118aff059a08f20b1d4a90025035600980071686190c52040379ea60652009c003000e2d0c01b8b3f01aa2bb40be81630dae004c59e417d82fa524c59e417d94fe286c0038b430c861bc4384832f15fe0b3489e87410d2e18d433a8f2b161d058e01b8b3f000e2d0c78c81630a262c720b1c0d515da3a3456c8003006e2cfc53f800716861bc43878b29094e1bb40098b3d0b6221f43e9887502c5035601b8b3f01aa2cf427683d9000e2d0c32185b5023e242c9508f1909de1bc453f80030ce21c3c36d907b2a3a3d7485784d1094a051487d8b1c81ab30740038b43006e2cfc78c8a7f000619c40049289143644f428d8513161e2ca458e86350c4100de06a8a1b02fa2c3c3178003167a534c01b928d033a2bb20beca1b0006001c5a1817d167a534c314928d0fe205120bec90b15f5057e374862f248903560038b430c8e462c95a868b0dde286c00185ed14fe16e428d8417161e18bc06a8aed153a09040c08e5a81ab4ad434586472316146c58785ed0b72105c00886ef01aa4a641a1858481ab286c2f68ad9294e061201bca7f048217242d980071686286ca69862923c233145c4885915fe19d43e2886502be478c56c400794fe067c59f803701aa2cf4339818d000605f438786250dc63e246218207000e4a220c6c03701aa2cf40de8a7f0ce6067c59f86250dc62e7457687131886256c94483d91de9035606a85b7031a19fc3ac8bf1061603444b58eeb04c6428a0c6c0d5033e1bec0c68b3f0eb22e7474b8ad914360cd4027418d81aa00dc1b380d18cfe1d6463b90d908ce458c8a180d081ab00dc0cf8b3f0dc629fc001805b0e1e19c40c68c430a7e4a2406a8c76831b067c59f80030b66016c36e803713621b8c53f89f703362c3c0cc86fd112622640c6886b04862b6450d8dc11651066e02d8003006e26c40cf8b3f0dc629fc4fb819b031a224c5e586fc83372c3c36e8037033e2cfc37d8243250e2b6450d8f5d23b22484594851d0832086c8c7418d90e61f442d986710e1e1b8c36a8aed03363a341208341110e196c09c813b094a113c83b8b32806f067c59f86e314fe00dc3398671167a000c33f8759156616dc45e8b3321be17a45fe8199163a0f646844037833e2cfc0c68037028a06842db90df117a1d620d0c0370a7e067c59f86e314fe000c02d8c1d0b661bfc5768893113a090443987eb0cb219d4a7b8aff003235ec1b48bd9143500de0cf8b3f0dc6) (ReplayFast.packedGroup 6 0x1e1c3f48f9e82e7001448c81bf006e05cc104804b121905ce166806300ce09d40b981ab8f6a1f9c7cf4173800a0b34031806704ea1edc3c3908b0f623c7c0328069037203540ac8907210251a44814005800a22ca04cc5651d2a12ac374840909ee3e3a04ac0051166025404c823700ca01a4031890711f2035448281bf095620e204ac099000a025448385451165025648c809900ca01a404a85570a16168c2b181731086149c4834173812a246436d85572176001411b80650f121f6447c81731a2209bc478417380ca018c45b947102d1025604c8095120e01940348173210214a4255895282e7246413788430fb2246436d806711e23a646b588f48133026448c8005046e056445988f511f200dc1ae908b037e52343c389030fd242a40b94175a5ce14ac94c4099800a22cc04c815901a9026604a891900ca018c033908b289a1e047c0833f06d202644818173a1161e2442b92190ac6241427894008133246494f88f0812b08dc47c4005800a2462048d38b081d001611b81dd1e5a2d1c36d815b0122026404a806100ca019c3778173266605d41349219258650541538ddf0356329460f81fd1b7619fc2328ddd0a3e1634002857283570e4c0d542a78cc62a720d5c061016a03140d5426982ea05cc5a386ef0db601940338269054e3c8484c82bd0662376215ec1ab00c20af42c18083216d0af69ab94fb1da50a9e0ba8b4702e609a40d581b526661bbc030808304ed09a699986ef0db62a743318f21036a14bca3c417582e61bbc5a386db02ea2a7433192c31e42184ca3c417582e605d419c9219282a06b4134839482e72d1c36d82a702e60ccc5a386ef00ca01a40338ddb153a0af4568806900ca019c6ed8b470dde19fc54e4333968e1bbc032806900ce0ccc6ed909915390cce5a382a702eb1b6c0b9c17302e90a9e37786db00d2018c0338d65188a2a7415392191e4214c43308f82854f1bbc031806900ce359454e8c450db651e415e81ad0c2619fc1e8426980c6019c1988d6283bb156c87e823704d214542ad8061235241cc6e381dd0c9a3b42134c51911f223fc46f80630096243478c89110b5e189c75d88c0846f08dc5448918846f09a411b8919120e395c289851b06660a9c41e882b1042241447f8903095615945a783f7121a1adc48842a780ca01a48408e9512a509a611b89190db6382445985491cae1bbc1998f530a362414384890311fe188c1858647000628844864237806e25c20a0d0871d2a04e4227823681df0d2c15387031126227442d88730fd603bc0a0853f06ee03d437b816301ea000c12a893307b211bc227908326f209a433a92a286ef03542a0814506ee099c47d8afd09660524001893307b248220a0c2a70e06224c47286731bea1c44387800302822bac5ce80f4828319cc1538df50e1e000c13381c481df0a9c1bb80ef0ce6099c0a0837d1bea1c3c0e2800286fb099c29f81450dbe00245ef4141a51205044d742a781aa03bc27c89ad01aa0a9c2c7437781562d7c8f1867501de1e74001870f05561c0c449887324ae253411f895f2836269445a814485571e7415540ef82b606f45af867306fa08241bb85fd07b22d7c1bb80d501de28ec6fa87110e2628640048a0e81df0e3450c871101de285a1c6d10309de37d43878ef500050df60ad81bd16be19cc24b83778a9203520e4c32903910dd61be871686db154c76e4359a11622ca1a9cbfb19ea0d521a7ca8d15e90d1e7da829a868b08ac8a888ca8683109c6a2433d962226d403b8b02865f0b9c8b14329839606c2193cc7f0e4507de0d48ece83eb07dc0fa8b851ddd0c4e85b8f208467151c11943079c4e38842108e2e85f74ca41d142cf8086201a162c04f14ad0ace0b891df07650ac68a78eda83cb193c33e888a81f340cc1db407b89de0aac03d82d101f213ec0f285f1056107966d88b0881f313bc03d82cf01f207946d88b2a83cb0b440f2836105560ac6025821283cb01ec7a682aa83c7078ca34407b85a20acc02082ab03ca13d416186e500f6016c52682ab0df60ac20f2c2ab0df60b440f282b1922a20b20f2c2b305a20bec15582d103ca0ac4159807b09de016c16280f9065a0e041ba8f96858b13044b082c518be2dc217dc66f00810b4600c82cf91d20aaa162c32d10010ac615587110e1e056415842c382b247ea159c04b05570aac2c740798aba12d426f83fd01fe440c03c42ab97960aac2779105096a37cc45889bf08ca413c4b742ab89de01ec02d82c5056635cc55682ab1a760f6464e42b3858a0acc16142c58a0613e46b98b0a858701ec277805b058a327426f8aad07b234ec15542b389de0ff46ce42a98dee0d74973838b25ae4a640d78c0d0e5d01ee15484ef273601ea158cc2d09ea306203dc2b1091a01ec2e482a9056613ec16142b3856226b42a28b2680f70ac415482b3059e0b4403d89f085a30b3c2a2807b18510b3e2148bf885670ac415484fb056601ec161c57b01e10ace025830685630564154c4ef0552035428184f913da2c2c8828144855749b407842a9828a0354153c50309f24d6c58542a5814a50340ac895713ba0a7ea549163088a0324764429d8afe536ca094277a16e02d439782b70d4509ce15c8c4884bb1bbc35e42558006016c8b5424b8b721802011c029004628ac47b4249852205fc454424396be))))) (q (q (q (ReplayFast.packedGroup 6 0x8ee002875c835706ac67342298096193a0e3c3ff1d350576025835d18ee05d4154407da2de40aa027c093083e01f40e3815d0642013a0aec6ef0db625543219377056e09b4a4c831102ba4294114404f838e0b1c027807d0126242459b8a7d0c4e19cc88988630f4a4f3c7b68a1904762b5c119cbf319b5071e027807d012617240e382330c4e2bf453e83210b3e286443182cd0f4a08f2119cb37038f190c6ad40698c0624f2027ce57009e303c1c28f2100d204d41dc40698d3a5432027c0930a1e09d403e83210db62a2453b8c41038e0974059868b26664d742c5826900d208cc1d2947715a214fc1378861104a3a044588b211492013c5b2423380fa2a2453b81c704ba4d74134823304f20eea0e3ca89038e08cc17380a701424df413cc2331b961bbc1b18a990a1e2a2453b8c41012609d403e83210b92084c72b841f22c63d4c034814504de21844128c9f02563a0444089e484df45ac6258abf23c22982130ce5704c20ee212ecae51fb60c4a119c1311cad071e134937080fb172403e82e31b562724351868b0d1a09bc60783851f7901f60e38b470dde097403e82330cfe42640da92c28467024c20f8c9f046509d631a862714bd08ce5a381c704ba01f40d68c0f0162525c049827504f208cc15286150bad0a965a382791a421eea119c233012509e620985d884eb2d1c0e3825d00fa028c049841f11b108ce4fc89f513f627943138232835b06b40d7921884bb172403580711186363c4b28d33117225a439085491d0e11da03ec5c901260974345869f014e4ccc03e8ec108e509767e8825d22c609ba12ec1c70dde4e1c5f9825c84df3f4405a86a3010a10cc20980431f6d071e377940d0a9a29bc0e380071176303ca0a80b484db1bbc49e86850c8616fa132c315214a0992134ce570e0a0e9c35341c187be1ac438a85d08127024c0e080f11b4a2cea0ffd4a51b95070658693511675063e34682dd0d41024e0498b0c81bf30f401240938126037c4bd809304b6037e0c781c1166a02ac37b838117e6195413a836105c600945ad80de838327640558b34831f012c58440b98cfe02e2049c1ff038203c41a5890915fa2cd46a58aeb26f609a459b86f70dc64a6c449889d10b61fac0b180030126095433783d9188614fc21d846f0cea35ec3968321036a063c9ac4269803203d45bb847b188e17d452e423597e61bdc2b08fd7147228fca0682a5016907061348561161a192464381c1268652a493241ff84da07fc933826883ff09b407881ff003208d4154426d84da03c40ff8019166a09bc13ac0ef14f909be1c58d7b0d162fcca8582378ab20b520ffc6fb08f62e740ff80f5066a08da136c6dd1e6209a6586825b97d227da11bcb77188e013c52e423586ba1bdc1c592d726f6457c9c080de8413198c23941dd925e1f7c1368e068357304c63f4189868e3e1a0b9c15505b205020abc5810b063c22009c01302831afc79241158b02452a009c6f707660ed47ed82df0dee004c2b187331fb61a2c6474095969a296408a85650281004e377815714461bd437b86ef056600040ab83b503720c3c36386e1012a004c10d8ae082af0ed40dc86f50dee0acc18786c70dc21bbc04a80130002055c10d80d5115606244588b6482af1bdc36386e10dea1bbc1da81b9012a0354455818911622922009c6ef0dea2d340098189166d02561598069165a00040a080ab012a055c52a88ab1162291a0abc21b16de22ac2a0942516c6509c585414196ea013c52d4095858a2dc2034cc2b16da013c52940679cea17cc734406580c6164c605406385ce331a030c13f0e5d00560ab8155003a0d4a003c08512c5001600280071126005403088c5000a001c44986e70dfe188ca54806280c3018c002800711261d1c11b401584861b944824007802a019403086df0f06018c00280072306012c4868b9d0379001e46f81ab000a001c077835900ce243200ac06500c220ec3c1806303560e5c002806900760d6400a89050282241a034c35d1e99019e1af837880c301a4104806300c208d4032c7d100c606ac032806711ea344419f88f106d22eaa034c83b00c607140b9406380d2001402d8003212621d444a806280d306ac04a8893113a21cc3f5825b122207741b4800300d219d47a241dd84b6244404a889310e600140d583970032000c5ca806980d2019c0ee425ba92624320d5c25b035508de3558910835708dc00288f904ea02ac49486e7035632b212dc237000a23e413a80ab12521b9c0d58b930dfd08de0d58005046e012c12d800500ca23444699087119d096e13a825b03560014137804b04f20a9c3738268854f06ac00286ff0e8e188c02d861f122109e60028a13118a234c37390ea84df001447c80ab04b606ac07889290dce09bc31b88d484b723e400280610aa6096c13a80ab121909d60028b5f035623e43ce865500f624e4488425b8ad6192464394f7274216dc12d426f8dfe0012134c1ab11f200140558929046f524c3a38910835723e40d5800906b622c44498209907605ca0fecfa1029906ae44981ab10e601a403391e30f3a195433a8003122207762d9865c82e70194034817283571f44032806711e22fdc47a4173920642044834095800a016c031c07b0e05001611b88f9012a237c460800500ca018c03382cd02e606ac13c871902d2) (ReplayFast.packedGroup 6 0x24f411c400ba926002c04b804b02ba037439f400b812e032c9f68fc301ba31dc0688035015202c42c181b5040a496c00c80e302a2002c2ef84728017025c9f6803500961b742f18f850016333c9d2819304b600f20a8c097051a1a9a071d3ed0bd611b49f240dd812e397c2f286c700961c8436693430d4e0b9414780dd0b06104a06ed343295e07ca068c0970d9e179471c809701c630ec04b93ed0d9e063ca49822b268600d4a87803d01a20cd406e40e3812e4d0c02586dd01523c942c240dd8d9e0fb406e80e317e9032e1ae80970196054436786c71ca64d0c0c68731071e292a0c6c35d009606320aed3430b09054604b803502ba0064065815126860e3c3538fd122e604420a8c0970bc6179401a804b12aa054439987310d163e14005415186ba4ca404b811f0bca012c770811704964caa08bc1af1da1032e36e865e812f045c04b80cb0bc2054413f828704121a8a0a8c0970196177436e866920321a74391846b052d045e06585e10e420a4423c4097812e499c01a80cb0bc2177431e804b0dba045c0df803b0dee2fcc1a2819502a2154c5a5821d20161eea0cac0cb0bc21b742ae8dbc82a30b4437b862302a20bac001833d24c2132403b89e282a31bdc3698205032a054423942058dee0af20dfc15d012d045e04b815d0c8e032c3248b1724ce012c06a891b0c7a2d3404b85dd041a083c37b8c35166210240df82f902ee045c59d844f013106fe0df92671372246c36e8fed0da62a641a784030a3a378a0dfc4ef1192248204bc647006a032c31e91d9066a000412e82d324ce00d406585e10c7a012c11280971606035456e8b3715e21f3c4da4097819600d431e91d90c8e0cd40008097040a284204bc0350c92032c107820d05a60b5432392670096188c37186ff1126035416c889d0fd6226c42987d10f06178411292350c7a476419a800100aa06fc1df8b5301aa207c3c186d5028a21ec5668ad31346025c56b41bf843628644c08a0f037e25dc7a342d989de13fc28188c915f2284c5ab85f5171d0b5606580350c7a4764323833504720002169d26705a648d42e142d3819618f48ec8647006a0cd4000825d803208e65a681ef95c2086c511418d9ace1612065c0cb06ba08e432486470c7a00d402586dd031a16ec2f48bed0d9e1b1c0ae825d079e22c419a82df0032248416a8e7316990636065835d031906161728d0081970b7c323825d1b6219240258185124200d419a92670c7a07bc16c82e5019632948b18295241a0b4a16cc64905b21c84760847885bf192464f425d8c92191c025825c830b1924323804b030a09761b7851c830b012c37b92670c92191c36e8db1028a248416f87211fae327c23c83d907e2176c7608823030a1b4c12e927f241a12946a28d750402224c40f84cb13550c3e2c1929685bf192416cc18d193e4fa216ac69d1915025e04b91b2854f327c48b42a586c21cfa01ac6dd06da115402586dd1392090c1718dab0d461a2c01a940706f61c9c13291268547000c54186710546000c387805b00f637d2151c04b012a051213cc6f716be01da06fc0df016d098e388903a8477191c0d942059b6e2b3a0f9d343016a42dc35082b70e5d064e398895116d1011e0c982a3008e1e4411d41b383e6178c36381b283e71a9c66b88dc83671b742f585e30d9a520a074c1350e0d02de885827919ae0a9c05b8cd7193e06cc13782c5014e28bc0d982c5014e02dc66b8c9f04de17a47ae87ba816f335c64f82d5036607cc13786f7054a2a740258ae9012a24845f986dd121e176c760905710461b4c05080b71abe153c07490a5040a3c94865836718e614d40ad873106220c6c6d98d6f1bda3e346f040e983e6176c131867519ae012c574890f193e0254490826f0dee0a9454e90571abe3b0405380a10dba0b54369804510460f247f68efd005e4f3407483711a8a26744cf8995134205ac4c842d599ae1bdc36e86d10d9e520c15985e901420fc2162cbf3016a302c47693ce83671bdc66b8ae9012a2fcc36e80a307264a5c2c181b315420cac36782b39fe623642f441f38dee07cc5d982b3057b0e4ca9642b399ae0a9c9a182ab97e6336c35342a780361df2152c04b0dee09bca85929907160d0c6bd90b700123b820f9c1f329263f0a13cc04b012a335c28e41fd9bae3012088cec311ba17aa04ac3fd0aba11bc45883fd00ce040c13781fd06ce48242598c73209a4f32033c10304de1b241fe88b1241204440fe836680171bd43778b4d0dee0cd48ec800b00021c9404a806682070ff408142758e5e254413a4103916a1b740818dd70aa2440c2598ff9127e47447d08c0506de04b40fc8479115240b43938062809b013497d410384de040c34593cd1ded09d634e83b682071a8c0818733074a22c2081c26f02060442137c04b0cfe09bc5f880b90b6e098a137c5b704de4f5c15d426f8cfe16dc1319434848702bc05983830d1a0dca105c503163908061008b5f0e0609bc3ce807a840308045af82ab0e05080612186e30dca2d7c38186fb040224849bd8b91159508065af870305a2363c5ce84ef04861b8c37082750416269c4068f33040243d213ac24326f62af2137c6f7281a13bc168867f1b1e4264351914f2351070627e81c10ad909a60aa92f10029097636e8804800b00146c4423d800a336204fc005013d)) (q (ReplayFast.packedGroup 6 0x19fc34f86a3053a09dc15891a90d560a7c11440a9911a0564003889680f322ec03c8bf3009a50346548a3902b2001c05a4079809a018433f8a6f0e59013637786f5009a00f4363867f0cce1a7c22c93e10452363c11b404d80f2013401e86f50dde02a445d810f0e4a2114a0c40a980f2245401e40798dde1bdc37a8061169a0cd40f7817880c3004c00c404d809600f637b803d01ea004c00c804d0dc21b1c03c80610e02224c41d867f0cce113c948803a80c300f437b801300c2006203cc6f70026006403c806184de018403340798dee004c00c8079166901d636386cb00e901f62d785b318b101e636386c9222e1c94869403d828a1bbc91786f700f201f45a48097007a018405c407d8dde288c37b86f5169a07bc5708fc700020cd41b089c905c6426c001867507b901e63778a870dee1bd45a681ef14462cc437086c700f2217443491e1169209bc0d98c870006188c0f68b1680f31bbc54380d5107a01e4686800280f31bbc59886c70cfe445c3338e8f167501d684f8727214d01c633f826f1d7e019e13780970171018637b86ef097600f2026c6ef01b101065d882308067095c42f4015925e077418c8d688027004c01a8014804b124c03e4015806601ec03080410d12004c4bd805b002a0dbc05b848d2926044200ac033002625ec00a86dd004a137c02684d300f100960208013002a1b740308067004a17740d9406781be004a020c033002625ec00a86dd00c20d6c1bd931510da0664397403384de004a012d07b18d20bcc47040158026012c009826f00c2090c3658013002a00941ad886d1eb206cc12f802902e652946b38136804b1b8402d807b0dfa224c0098067028a1bdc37a80610d12040c589401592f6004e00a83630ac2438c00a856106c61c8c0098385213200940558013070a010436f8a29002a072c2b08363014602a40588d4f035e0ed4030805b04ea04cc6834013802a0d8c2b090e3002a0d8c4588061002a01040098033183a01c42b0802500ea0d8c37d82430e4642dc34f8c0b016a1cbc396807b074e12446738bbf048901c61b181db1dfe020c4b991b680670104012801506c601842b087231d661afc6dc803303b63bfc04191b701b60f2c30540338ade0fac5f240138082018403880d112a201c400a802501a2076c1b1801307660bec01940138762004a068c0711f79023e39884990e5d01c6038837b004a00540ed808f042a501a047c01500e2076c056803280e300540478071014e00ca047c3631a6501c600a9407010200541bd80610fb5010600a897500c20104038838306f623f48f5808320c101c600a81df0ab625d45f585ca8083077c2ad8975070a2fac194402593b2005600a879d0049005600a808f00ea018405580d1020a0094038841f01262034542834b0cfe0cbc1218ad11406113c06e8ae50d92400c2b1927900821bf4449883b149d023e4e48025804a115451b8070804b034400a806100e2107c04987110daa05140478201004a224c4f0887a811f0184068808f00e200540558a85083e024c02d807b0dfa0354449883b136604e457740d1922a01c2047d37b00e10056030835b06f6023c00a86f50d361e6c397868f10da06bc1344015811e0dec1ad807100c2034443680e3002a0554014825f122a25aa071c061011e034403d886d00b601c420f80930e22068c0d78923283202ac08289e10f2903460f38bf0811f0dec03082e321362c647de841b03fe1a2c76583cb23ba05cc94e407180e203449d0407181c6106c071807101a201d40a0808f0d4d0506038807501c603440a088450d4244fc3994141a832038e03080f101c601c405580d115b62d14121822f143a26a45548b2a82733e94595407180e2153c09c801f05ce017a09cd1e300e223b40718f09275e0dfa038c07100c202a453b407181a204e40388d188273248c04780d10d4d038e99c80d187b61bd4068868512aa0dec10a80dd111a018406880ab020a0f6c4aa837b128a085434286f50c46037484d8107139a27846fa40d18caa0f6a03ecc1f08c9018637d806101a201f46eb815701c61a143538d230c9d038e068807d1bae055c351407d81a2154c03e8061001216042c1830b01c6299403d86b502b205142d280ab13122dca071c3611a66438c06e90b70d1a449c7b7818481bb4104397407d81a2160c2c0800900c2276406e807d00ea055a03ec07d05b5037606889d903ae0d8c2c0800903620eec39583a3208103460688d7101a21b2486940d1801203442a98edd18221b0c35f819d0a721cc4396940705c2449c177920c81a301844f080dd1246002405580610e36016c0ac88b501a103762a980dd01c619d4399872d205a1b240ce8ae481bb002449180ab00c21c6c02d81590a72278406e40e3927a248c00480ab00c2056409c855313c2016c03d8a850dfa224c43987d10e3603743ca8537153e2e0c4e3844f16c22b1432b40dd896603460a2821680c3038c06e86dd01a20d6c1bd9517127e0504398852b00c207842cc40d180f6188c0ac80d1028a1ad41529493016e044651887950dfa224c081ca310daa000c15186710b6629c45398a7b1ffa29e2071c2a504dd037615281b281a315440b68102814308ec04b935102221a9a00dc01b014245cc02f403d8016025c9f6803d127a08b201ec035066a000401a80190016) (q (ReplayFast.packedGroup 6 0xcc05a400d8dce0c040de8019001a2e4c37f889d0fd6226c42980790cfe26cc5958ccb00221a8c16394710741003618081bd00321aac5a240058182015c0068123026a04a400280310886112465080ab0136325c67f8cf31a0a034c00b40318072001402b871f025204d4091871d028e341c64d89871a15001602b871f000a1b74109804320d604a40188347024603148b7812f01ca003435f86c520660cac02e4005801a00c4002844b0d4d001605880050186304a002c039027202c4a5c80ed001a015c01886dd0e3e1b6c65f8d070886112467f8cf719e627bc14d8293018a04bc09182bf195e325c0c880d3002e341481980050c0e2d6a061c00d00ae1c740978fe914d500e631180388163015c055809b826a026a055c4ef00ae1c745d18c36801b00c438f94cd0986327c02b8129026a02c406f81390e3a1c7c36d86df0316030c00680ab194e319c65f81650d26304a006c03118f231f4138800c81871b6c54340b1825e015a02ec05d00ae048c09a80310e3e1b6c90a94e101f1026e0948c8480af00c402b809b0d4e1124670844b19ce110c6718ce50062337438e871f0db61b7c0588cab0c1e164458e84c7064e04646488af7021a13941658bc08137026c67580c31946338a061cce501be030c2108ce081871c7436e86df008a10141e38c9f08e9026e02b86db01be1b7c04d8ce30856030a04dc0570db6037c36f809b19c210c4061c51d19cd026e36e86df1141015e018871d0d4e026c225805719c6181480d81310b4d015e01886a70136112c06f8cdd19ca030c2c3871d0dba1b7c02b847f084233840988045080a169c65583c7093e11d4408901d047a337a04dcce500621a9c38e85ab19ce026c0648ce28137026c2218ce1085a037a064c03119ca1a9c21380b101bd030601886a281571b7436d86df022900e635380318062033409b403180621c747eb4031819200c438e844b16a200e406080ab019200c434e86bf074e1cba055c6dd0dbe03cc67380ab145103061968c3719cd001664b8caf19fe33346778cf7190a0c2406082ad08fe0012064c0c9056a0442064c0c9022300e415d40c98d7e1b1415b8039064604ca058c11d0886112c0938c9119c6339c27281aa8063033409c8111028204e401886dd0db600e410989ef197a052c05880c926f61b6c5a694a719d9052e35f81f2828304e401886db144a044401c93cf20723f349768cd31699044601c811082731b7c03c40c98e3e0cb407982e105b60dd40e783b480631b7c03c871d0dba1afc38f86db019200e41738b51042627bc9a187c915ca1a7c99c87311dbe32ec0188c8d196a0c2457040c9827203240a0937b28c9050638e84748273325451286bf016a0adc15c872e81e71b7436d821301e504de38e877682671b6c19a86dd0dbe084c65c811580f227ba067c0cf03d1044636e86db13e503c60958131193e2e7a06fc0df014203c206fc11101e202dc58b80df00c104460788097034201e458b410381fa2ffa06fc07101e101e606f86b500f2040c06f80610402224c0a286d5154621ea081c0df0206006e03080b7012e002c00d9343252e0e4c5254103810226cc06f808100f2013408180d509fe0452081c01301be016c03c804d163a2be403d807681bf004c37d808100e2037c03c804d01aa19fc84c8d8f0d3e1cb41b486230c9e158c19e86e30dfe224c44e881f0fd6044407781bd173a458c163839b15f229d427f817d043a1164a288a990205044606a8b1f18ea22aa081c6cd083e024c0818fff011603b46bf8fa6820711cc86583d92366024a06fd493010201e4026937b01e2037c0818111022b004c02d80d5136601dc580411182060184100889300f2051436a818082074dec07881030222080444e87eb1136214c03c80df0102004c02680d5022a2be44a389aa822b080444e87eb11261f4400986310d76365c84c8b9d047e0da419d816315c504460818201113a1fac44d885300f24dec07880df0102004c06a89b3128e2c02081c013010206f403c937b01e2037c06a8c7515b62c7c58086e724721aa4455408181020184009804d0cfe426439681b5020644cc8b14103809a0204030867f0e5a42640da8d8f270e0d7c081814b043a02d48b18555022a3172081c08100c20d7c026867f0e5a42640da8d8f00f21584798916302de020c36080cf2866133c0c3408181022e74785807901022e740269099072619fc3968bf30cfe2b442488101838a1612071c6951405037e280820a81231c6c43d4081810201e408080911e15020636a8079028a08044498c1d0101036e4aa868506d2301c35140d9952a03bc38d4081a40621ec05b89e080f301e402680db01b22fcc51c804d281a012c2ad836502be47046998039039a02d460080811f6d036ea0686fb00c2363c05c40d991762fcc51c804d281a01e437d90b9016a03460ac823513ba2e74a548c3f045101e60ac80130daa013403c80d10402224c44e87eb0096036457c8163091a2ad4161887a81b3012c068807902b2036410088930daa013406d899b091a2e0443d40db840222743f5889300261b540b18b9d062e2abc4e8922b131d036600980d1009a012c100889d0fd6224c03c81590daa036c0b18b9d14ea2c0433980d881b727849988c6481b312346a5887a81a3013437d8061117601e40ec80b98ab2) (ReplayFast.packedGroup 6 0x16f437c867d11de38348e286a3029e12f45db88f708f1016e00881070df203b42de95070036026c25b867d11de1a8c943884d176e01aa00dc0110a96004447185bd0df2026c2528201112620ec00980070df6041c00d8079096e0034552855d01da00c402d810500c204640e3806f0116313c23b406f8022158c6b8406184a207940e1405b8aba0d940468102803716f4a8380a5015e09340dd4013802216f4950863d1b2e047c0378fb2802301dc06a807900223ccc0ad80608023006c03086f700f2004c008805b0aae28e403dd40d02b202c445d841306ce021413b405b8036004c003807700f2016c37d8c53178e01ec618800d01b6037c0618c5080ef006c03c809100f6018410088931076004c02d80070df63ccc5f98011015201dc4e88943171a2f0c7d28031001a067c05580d994660c3c05a4077800e1bdc03c86fb00ee27c400680df01b62814061c64f219a05aa055c2e50d4e222435140a9800e004c0308a0704f22f42048c0a90156278403c8587183a01845f982011126225437b80070daa098c048803112da12cc39d819f02ca431405a83ef2762020c45f8aa5089e16b454080610402224c439800715de50b400140ab812a01e2054c079012a01e4009855d028d021e29f80c28077327c01d8479193e1c845e993e5019a447a01dc167193e3b0c1674007800e0c2c003803b0b921bec03c880d009f19fc006810e8077013c0038ca901e9001e00388b100f1001e07a8b5f0402224c42d800312660f6412a820710e619bc02785b10f7e0d740038b4b00f21bdc7fc84b3220607f408682f7063a04b408d80f2800f013c1b080f516be0804449885b000624cc1ec866f010e22542e486fb006200ec03c86f7015228e4006864f03e650340034087809e1724699872127f900ee36a8263007501ae2ae9276809f004c03c804f02960d9c458404f82ba03d45af815110b601e42af804f00d622ec23c80ef07b224cc475404f829605742e486fb01ea02ac06c815113c21bec05580ef00f2021c5af885b0daa21ec0af83d9009e05962af80b11ff205fc23c415f92662b220aec5c90df601e433f800d010e043a0adc6fb02af22ec05541519126080407a414b82961724008414b80f20bc43a480f48293069c8a78bb481fb037c6be81fa81a71bbc321937704da255449e868505820c4406980fd28ba125407641478022027a07fc0ff06ca071456341438c0e044209cc519027105065f183411a7d04e6763812f235104de18381371c3e108c7124137884e10b470e401d803e0074010804305fe12f404d4025801a01e2002c005004901060028040826700147924127800a099208ec0051d610466002861a822b0014619400f800a003a088c005154104360028b5c8213001454740ff800a3ca207ec00509b103ee00283ae81f300140cc40f7800a273a079c00518d503b600287dc81cb00149d440d7800a51e2069c005293103460029022819300147ab40c5800a3a8a061c0051db9030600281f881370014369400d8fe20032040c0d513722bd47d28b30801b0204002855d07ea4ff41cf851109ae1294060935b00a6348c04d85bb1dba00344fe803101aa26e45838af515c22cc41a7836b0aca1492006c0f5001a2b6a060c3f503a1014e28884b500a615741fa851109ae1b346b980ff01ee541c33f884c81630014391409f800a2f7a04dc9bf07ea4c1c7bc8b8b1ae60fd42ae846f08b226fc28884d70d9a541c36486d1010a04a408c8a33064902061fa9307146d014e0a68df2809f00c42a080d48087007c01085c68033004c0278bc30026013c5aa86e701be010c5e385030e02224441388931076003403c801900a600c479981c480a7140c2b284ab1d2a3cfc2279489179d010e009804f00862d52027cadb0026006432880df001a1b9c0ad804f0102026c1b589cd0e02360c186927d1126224444e805303221f443e287eb28de508c1cd80d7054207c412380bf0f561eb46408f730ee6065c084809f080e20ba04dc081002601e40068f3325b62a4a040c04f0dce004c00680790032099c07e89cd0e02224c3e8883b1b1e4b6c56180fb089e4824234808117362bb474a8149006102061b5927d267e51ba027c013008700341788078806700147044031808600c40194043809e00ce59d809b0066020479984c500862b5c48480ab947228fc2be80d10b35026e59d830101ea00cc59d8081098a2cd2049c0051d71019e0028f3080af0d7c17a838706a250bc12c8143016900ce019804b166a015c0278b3a80af01e402b81bd0066143416b40578066012c019809b12ce308201cc005217500ce019803915fa035459d80670fc200e49448aeb0126006400193310402224c43d80570cde032c59a409380ce2bac5ce80710135019e4d78b3b0156019c04d82011136227442987eb0126140c4a34067866e019a055c03900324cd413c409b807200340de8b7680bb00146b54057800619c453e404394fa03bc59a40398066004c59d40338142013c59a403181422cd200bc673113d004603c80110dee2e741c592970686542c6bd868b001230842c2401180f200340de8019138a24ac5aa8017001210445c98a8b144e0b340088b7b101a2a1478e4017800a01e42ae90bb0425003618081bd001a2c02008c50d14561714014801f0ab2371c0f183eb0ade)))) (q (q (ReplayFast.packedGroup 6 0x7c1b3806d181e06b439d83d327fe022423c406d826601ac1b3800d014201ec377806d0d461a342a98fd70616087405a87991e96020c072847518e649bc9b3884f22c101ee2a98fd7001a1bbc10e827300de1a7406e82c880df543c006406d9b4a0032035c00d1b4a00342a992130dde007c185821d014201247eb806b18821a34036806f016a1e64042847508f20a5463991dd01821f5a037c553014606b42c185391fe60a5404583d280db1bbc34e82030e0d01ae006909b0d460b74164401f86160034377810d09662a7482a801f097202842a9813305020a2485f80bc80b72a5c61c8d70807f14fc313808d14421574035400d80923f1c024800d002601ea006c049020600d401f826f0cfe084c07a805b0d8e00f4333800d220229143278e2b1bfe17dc719405b9b1e19fc6b89099036a458c15b913301c6037201fc0490206000c06b85b30122043c037807100b603cc37582ed0ce2000419a803f009a48bc036809d0cea196443a887d094e01e201fc05b009e0124081810f001a025452280a90426193c01f409d8e5a1cbc81681b5074e302a043c04900f7040c034c335010d01467018d5d04d6382a024c955175a0adc024937b00d224f401a80d300a24e3c172807b11620514a4980071a6602d424881eb08e63a1c001407b8e420a2c950807b092211d203dcfd10b0a375c013405192aa2eb415b8051074a0aea028d37b01a625545d682b7127a1a1401a88b100a240b41bd8ae501c60864248949300061474490821301ea38b2028c035026625545d682b7127a3b84174404b81ea253a024c6851fde1a7a01ac15900a200d445d80c50092223434289550dea104c35180dd0215012604e80df02b200c409c80790956014402484ef018a1564001804b000e041405c806d00f602ec7648ecd08264e341f7814d01661a2ca0c80fb17b902ee0258139013a037c082807b058e01440038003006a016c2d8807301ea09f203dc13900f201ec35340b98a8624d204ec15900a2145c024407b82b2014402480350272012c00380030b622b5435188670cea1a1408186e90bf2102406f84450f5203d460a405d81f21cba01ac1390a9a29bc01a883f00af01343984051827219fc02880130d4601742a68a6f05ba2f72028c0570cfe012c006869f00a219946c78139281a02e2028cd8f03a6015c7a6813900a1015e6c78139009a503406281d3017201465ce815706cd012697280c523520844537817b114d009693d809300920094017c35d019634cc00491dd0c0207d40a6802f01160142012c0490006032c003866f06ba004c00480310e2201740128293058e48bc0a283691d7a01da024c41106ba0124012805d060a0d745f48009137604ec1ab4049804a012400387590195012606f80090062009402e80490006365c08186270b5e015c0368411040e1754430882526c2035202bc3df00d9012602e83690ca2015a012c05d006a0da4009834d04a6000c3878677001200c493d80cb245e001c33780250952012406f807b0d5e0352012c025163901260098049049e0e2c9bd83351f26040c043c10f000101ee20f938f1489015e0048031014a004c001870f019649ec0038def0cde221441080d51bde001c9b0802595f2227c012404984a6000c1a6823f00ba00d406580071bde19bc2d886770012029495d8cfa806b069c01a8057002601740244057806a069c00991330dee015ca0680911fa1015e00981a7006a012604980ce806b1a9c04b80070026069c02480570d4e188c01a91631e160e44351800303d22e5c33a872b018e01ec14a8bd3047e0e2423c407b840e3dbc3b082972592113c0b084128043007c01084711915015e1ca868d0d45012601a81a700260d74697804917c207a45cb80c702920a5c7bb8207047e000c06580070b6219bc6f7870f00ae253c67d86231e71015e93d81448093069c0ea83651a5e302a01ac013034e0c0c01a86a322c61c9c05d807a806b02ec01c401380920d8401a8013054d01261d58035000e0d8417186a70d46188c33a8049224e02740c2404999320b8c351800d1b56501c7de8049057e07dc0268d4e809300d40038361023a0b8c35386231b56501c7de81b90d061e140c18297009218040398bfb0162021c2a98057020e05a204ec23f0139001e0038b4881ff001c07f4081800e020203ec00700f9043e00381ee820f001c1a74105800e4b7a081c007169903d600389ee81e7001c9db40ef800e239a076c0071575036e0038c1a81af001c55340c3800e0f92057c007050902ae0038ac68153001ca4340a5800e27f2048c007123502360038b7480f3001c5984077800e2c1a038c00715e901be0038ae080db001c592406b800e2daa030c0071571016e0038a8680af001c4dc404f800e288a012c00713d5006e37b838b252e0d0c4aa82f506ba366c06580391e0205d408a81548023001c05b8ac6800f001c00886fb00f201c40274019801a193a009cc9f1d860622003c01b0026001c008847b0031006e00881070b7a541c33e817d002219f400d8d9705ea1b4437c80d71af5006e0128011020e16f400d86f901360804449883b0026001c076805b00f22a9403780310aba12dc08385bd2a0e129437c867d291223bc903844f109a071c291806d00ae041202dc011020e1be4076801b0b7a026c009805b0ab2) (ReplayFast.packedGroup 6 0x199c227802700a6037a013c0d5013201e2000c01b0016188c01a8001007a1bbc00fc095003d0006012800f001a002c024872f23b6009c05181a90056010400080290c920aca000c00b0d3a006c02480a10c9a1d147638213000201540178de71c1e384c7038e1101e202fc23f8046805f03c48e1402b80360254a1880298036002c3118035003f000c052801e804f023c0154025803a003c0248f01035e00940138059006602840434027804a003c00681af02aa0bf4014867b1e02006c0058035007a1c9461c825f06a21c84351905709b9009601a867f21321b1c7794021803a003c0508334803b00d4007800d17e2006c436837b06b60024458804d00ba4c52007c01b0016012405b802f00721a7400783810c9e395c13081210041003e0058027016200bc00d80b700920d9c327929905ea0e2c005802f003a006c05b8bf30dee012401287050b9e0abc780800e8073009c00d8d7b23c60e2c04f402f803a006c05b800b0c46012401a864d0206000c00380f5005e35ec8f1928d06d203b4057822101dd00be005801b016e193407a8007003a000c01386f70c46012433a80b1171208fc017836707164a646cc834300120162017c00b0c9a1a74048854e804f007400d80b70016188c29f80270c9a000c00fc01f000d009e390801b0dee009c6bd872d072604cc016c0350b0a3b8405682c4804f1c84099800b0092006c05b864f253e1a7434586f7003a1c840138705226e2a745f9803502862a640898585002b084c7bc813101e200544cc91c31c2d009e024801b016e002c012c6f71e7a193a010cbf300160124382831e803b006c5f986f70cfe363c5ce90991ae22b440da8491016a03348b1401b803600746b89099036a19fc00580350616458c2c284590cd60a0c82b8472803b1bdc03a800c8037012400d86cb0dee1bbc00680250206004c7cd8e9700d1006e00d800d003a00e41ae800b012e012401a800911620084397872d071e009402c864d0d4600bc1c78c350b0a4ccc0138ee3050611cc47b80d100860422013c35d069200b414c808b272100860058097003600341ae88b10446002400e8039009219d434e802f052634d40c2823f08da022c235806f27220bac61a864d00c5006e0018021003608740058097000e02442a9800b0c46016c0be80850cea11e446d8474803700d40108003014a00c400580971bde001c00d803500c9008601d801b253e002c3268097004e015c10e803f00b62d2c0be808500421eec0bb80d080af002c94f864d012e009c7e0833117e60124088811300ae02141478c0a80af11d499984128077006c94f800b0c9a2fcc04b87210266049c01d802d8e4211b48078298805700d42c2400b8d4e52a4016800d0056028405b800b26860b9494b8091146500ae016800d0dee4b1402b803500560514a5480490206000c00380f500be4a3202bc0352952015c016800d0dee0b949a1950f01223f4451982b1252e06bc33b806a805752a4015802d001a1bdc01a8f3300ae4b14035c031000e37bc00180a500cb19bc38888a510820202015d50f000e01240818057006200d407a802b0a82179c02fc629009d016e37b821d17e6036202bc02d001a1bdc3539519043a015c2c1823280af1a9c016800d17e61bdc10e9519252e0e4c66d403f85ca1bdc10e8a33061e3f42016c02d0072007434f86a70d163f441c7803f0aa2160c02b403f806a00b400e869f0d161a9c7e882a9071e0b9433a94a901960d749d08049007e0134111806f00da01ac17581170e120d54001823f00bd00fe93d802da952012401a806500f61b2401e86ef012a040c0018007005a01f4288805b01be189c09a81250256137401f869f0d4e1c9c5828e6080fb00d403d803d29523d04392869e80b701ec377803507b20124081803d012a001c06f86272952000c38780ab183a02944ff402d80f61bbc0488faf0d3e1a9c3458cdb005a0d6c7b6402d80f61c9c33a805b295200d401e80950dde02ac00380030d9601244de8351005a08fc92b887510ba01f41ec80f5018501f622680fc80b700d403d803d0d961b24a548c1d00920fcc02d910309b61c844e5869f005a299a03dd38726861a9c03d93d9130501ee35394a906f621b498a82e712f2045a037c06d1ace42da036c72d0e620e3c85b406b81d20cd2032c6f70716023ca5492990686542c15540638006017e01887110206001c03e819b01b648cc92b405b8d92135c01e405982aa3a7c0738058803f03d4946401d9b1e032c1ae8d32801b01bc002c00d0dde00d4002801f00920284031805b003a315c326805e80c70034289800d0dde007c01a806324323b8484b80050e0e03ac46c806b1905016e002801f001a1bbc01a805a80c7003437780630e0e00140758ca5212e019446c806ba3d217642ae93fd193a11e41b38a2b04920a246d4406580c6320c00686ef000a329484b88d880c7144c0064005801a395c289800d00c6193400280a7266623644664005801a1bbc10a80631cae1c14326801f0142037433f80050d3a01947b3940708ea11bc03f80e50809018e4ac800c80b33c1404d4033819208c200fc07b0d46003437785531fae01b409f80a30d4e395c3828049006601ac05082131882007c185805901ee14e4395806280b301641e9406d80d600340508213009231042a98fd70266)) (q (ReplayFast.packedGroup 5 0x143778623006a0b343a0800321324a7c1b481451d79004e0038005253e2852008c007000a005c006929f15cd001e00080930016001432680df006a003c05084bf028a003406a84fd0c46070436c804915de00545408b450e26228c842882706d248644a58b2a800b002c3118049006a040c0098005002e02dc00385af003212fc0a280110036012a008c035003212fc0a2800b001e004c0028017016e2fcc37b8001002203fc33f81631ae200c456887e30ac612a42278b7c8033002c0098005002e02dc0038049003a19cc00c8060803b005c009800b000a02dc07a800b0c4601240818013000a005c05b801b006a001c2d7894f0032051200dc71300e1004e0338000801f003c03b8001001600d4009821f000a2fcc1c091e311da024434e81c8801f003c00bc0930001003e01a804900160004050864d00122fcc0068017001e006c00e86ef1ae20e4c0e2802c803b089c109862302a62a6c580911310b2218c43887b915c629d40018241129a1094700827b058e0c4403987bd0e8a17dc028401b8012005c0508b010012003400b80a10dde426454d8d7b0cea003c00582270c46444c42c887115c604f453a401793b20002007c0491605003600080350e910026000806700190006007800d0012000200ac04f01422872000c015003e0284000836900621c4400e801b009200d45a286d7006e2a0c4da801716050056005801f0c9a01243778c350092007c37780a1001e0034000838f004619fc02c872b036e002c34e864d003600d40108705004a144c02280d106920052012cf7908e50086024801f0dde0284007800d00020e3c011867f00b2002c32680df0036084c3858025026e00848e14025803e1bbc007870b009202840068001071e008c33f80590e5606dc005864d01be006c1098f79104604a40918141135a470c204895d1aba37447128e29034a388a011c01f0dde1cb42b1800b0c9a037c050800f001a00041c78369003600740248035004a534c11391c301c215241ce87e910a616542cb84ef084e10b43858745004e008c0aa80291ef204a40a04029803e1bbc007801d0e5a0034000838f006a2e5c2c24027825e37c2012c01f0dde002c3268049186a007c377872d0016193400d80a1042601240078c411c321c1406f800b006a3b84014401f8002012400e800f02e2021a000c01b0016188c01a800120061cc490c801f007900867bc812f02522ee2000c0010042009400d800b009200d477080270c9a1d149b88705181e084c06f802923863de40948ec1177100a67608136804f00740078334800300c4007800d009200d4000867f21323c84363803d0206) (q (ReplayFast.packedGroup 1 0x35c4568839326660402000c005002e02844f080090002024c00380050142000c94f8b1e8007004c003800500064a7c53c40038dae003c00887130016) (ReplayFast.packedGroup 0 0x17001200345f980050dde00d4000867f2132)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34905 : (runProg 6 (evenMask 217) (s34905,get4 s34905 0) p34905).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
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
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 30] [60] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 34] [60] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 54] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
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
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h26 h28 h30 h64 h68 h76 h84 h90 h102 h104 h107 h120 h127 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u38 := (R u102 Z1924 102)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s34905 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3649,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z854 65),Z5037,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u102 Z1757 102),Z5696,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2639,(R Z7502 u28 28),Z2639,Z2639⟩⟩,⟨⟨Z287,Z3825,Z287,Z287⟩,⟨Z1104,(R (R Z5202 u26 26) u90 90),Z1104,Z1104⟩,⟨(R u7 Z1986 7),Z6142,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u120 Z2854 120),(R Z7809 u104 104),(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨Z484,(R (R Z4268 u26 26) u90 90),Z484,Z484⟩,⟨Z1341,(R (R Z5346 u26 26) u90 90),Z1341,Z1341⟩,⟨Z2256,(R Z6678 u104 104),Z2256,Z2256⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨Z699,(R (R (R Z4905 u26 26) u84 84) u90 90),Z699,Z699⟩,⟨(R u127 Z1586 127),Z5494,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u127 Z2441 127),Z7060,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3710,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z938,(R (R (R Z5084 u26 26) u84 84) u90 90),Z938,Z938⟩,⟨Z1819,Z5774,Z1819,Z1819⟩,⟨Z2665,Z7542,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z318 71),Z3868,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1135 7),Z5248,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2055 u56 56),(R Z6254 u28 28),(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R (R u120 (R Z2926 u118 118) 120) u128 128)⟩,⟨⟨(R u76 Z579 76),Z4332,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1388,(R (R Z5377 u26 26) u90 90),Z1388,Z1388⟩,⟨Z2310,Z6894,Z2310,Z2310⟩,(R u126 Z3209 126)⟩,⟨⟨(R u7 Z725 7),Z4935,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5566,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2493,(R Z7133 u28 28),Z2493,Z2493⟩,Z3506⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3739,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1032,(R Z5132 u84 84),Z1032,Z1032⟩,⟨(R u68 Z1853 68),Z5817,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2695,(R Z7591 u28 28),Z2695,Z2695⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R Z4127 u26 26) u84 84) u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1172 71),Z5292,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2141,Z6394,Z2141,Z2141⟩,(R u121 Z2951 121)⟩,⟨⟨Z625,Z4423,Z625,Z625⟩,⟨(R Z1472 u30 30),(R (R Z5399 u26 26) u90 90),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u62 Z2351 62),Z6926,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3324⟩,⟨⟨Z778,Z4958,Z778,Z778⟩,⟨(R u1 Z1666 1),(R Z5618 u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2548 121),Z7299,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3550⟩⟩,⟨⟨⟨Z194,Z3782,Z194,Z194⟩,⟨Z1073,(R Z5168 u84 84),Z1073,Z1073⟩,⟨Z1911,Z6034,Z1911,Z1911⟩,⟨Z2758,(R Z7739 u28 28),Z2758,Z2758⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4192 u26 26) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1222,(R (R Z5325 u26 26) u90 90),Z1222,Z1222⟩,⟨Z2194,(R Z6538 u28 28),Z2194,Z2194⟩,Z3018⟩,⟨⟨Z656,(R Z4600 u107 107),Z656,Z656⟩,⟨(R u126 Z1541 126),Z5449,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 (R u102 Z2394 102) 126),(R Z6961 u28 28),(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,Z3390⟩,⟨⟨(R u76 Z801 76),Z4998,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1732,Z5670,Z1732,Z1732⟩,⟨Z2602,(R Z7358 u28 28),Z2602,Z2602⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3663,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z877,(R (R (R Z5057 u26 26) u84 84) u90 90),Z877,Z877⟩,⟨Z1773,(R Z5753 u107 107),Z1773,Z1773⟩,⟨Z2647,Z7513,Z2647,Z2647⟩⟩,⟨⟨(R u102 Z291 102),Z3837,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1110,Z5210,Z1110,Z1110⟩,⟨(R u7 Z1993 7),Z6162,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u120 Z2858 120),(R Z7823 u104 104),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4284 u26 26) u90 90),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1358,(R (R Z5353 u26 26) u90 90),Z1358,Z1358⟩,⟨Z2279,Z6698,Z2279,Z2279⟩,(R Z3119 u128 128)⟩,⟨⟨Z703,(R Z4915 u84 84),Z703,Z703⟩,⟨Z1591,Z5513,Z1591,Z1591⟩,⟨Z2459,Z7068,Z2459,Z2459⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3718,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z964 u67 67) u84 84),(R Z5097 u84 84),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1824,(R Z5790 u107 107),Z1824,Z1824⟩,⟨Z2670,Z7549,Z2670,Z2670⟩⟩,⟨⟨(R u71 Z324 71),Z3876,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1143 7),Z5252,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2089 57),Z6299,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z2938 57)⟩,⟨⟨(R u76 (R u68 Z586 68) 76),Z4347,(R u76 (R u68 Z586 68) 76),(R u76 (R u68 Z586 68) 76)⟩,⟨Z1392,(R (R (R Z5383 u26 26) u90 90) u107 107),Z1392,Z1392⟩,⟨Z2320,Z6898,Z2320,Z2320⟩,(R u127 Z3256 127)⟩,⟨⟨(R u71 Z740 71),(R (R Z4940 u26 26) u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1638,Z5588,Z1638,Z1638⟩,⟨(R (R Z2505 u104 104) u128 128),Z7173,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3756,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1049,(R Z5149 u84 84),Z1049,Z1049⟩,⟨(R u68 Z1860 68),Z5824,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u120 Z2704 120),(R Z7595 u28 28),(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4136 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1184,Z5303,Z1184,Z1184⟩,⟨Z2154,Z6423,Z2154,Z2154⟩,(R u121 Z2956 121)⟩,⟨⟨Z632,Z4483,Z632,Z632⟩,⟨Z1484,(R (R Z5406 u26 26) u90 90),Z1484,Z1484⟩,⟨(R u62 Z2364 62),Z6934,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3339⟩,⟨⟨(R u76 Z785 76),Z4979,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u65 Z1694 65),Z5633,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2560,Z7307,Z2560,Z2560⟩,Z3575⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3787,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1077,(R Z5176 u84 84),Z1077,Z1077⟩,⟨(R u102 Z1957 102),Z6050,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z7751 u28 28),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z431 65),Z4236,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1229 u84 84),(R (R (R Z5331 u26 26) u90 90) u107 107),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2210,(R Z6558 u28 28),Z2210,Z2210⟩,(R u57 Z3032 57)⟩,⟨⟨(R Z676 u30 30),Z4636,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1553,Z5468,Z1553,Z1553⟩,⟨Z2405,(R Z6982 u28 28),Z2405,Z2405⟩,Z3417⟩,⟨⟨Z808,Z5015,Z808,Z808⟩,⟨(R u102 Z1739 102),(R Z5676 u107 107),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R Z2611 u118 118),(R Z7413 u28 28),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3689,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5075 u26 26) u84 84) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1791,(R Z5757 u107 107),Z1791,Z1791⟩,⟨Z2656,(R Z7524 u28 28),Z2656,Z2656⟩⟩,⟨⟨(R u7 Z302 7),Z3858,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1119,Z5223,Z1119,Z1119⟩,⟨(R u71 Z2018 71),(R Z6194 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z2863⟩,⟨⟨(R u76 Z522 76),(R (R Z4295 u26 26) u90 90),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1372,(R (R Z5357 u26 26) u90 90),Z1372,Z1372⟩,⟨(R u76 Z2283 76),Z6886,(R u76 Z2283 76),(R u76 Z2283 76)⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u7 Z710 7),Z4925,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u127 Z1597 127),Z5524,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2472,Z7074,Z2472,Z2472⟩,Z3472⟩⟩,⟨⟨⟨Z35,Z3725,Z35,Z35⟩,⟨(R Z969 u67 67),(R Z5110 u84 84),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1832,(R Z5796 u107 107),Z1832,Z1832⟩,⟨Z2680,Z7563,Z2680,Z2680⟩⟩,⟨⟨(R u71 Z331 71),Z3881,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1149 7),Z5269,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2102 57),Z6338,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u57 Z2942 57)⟩,⟨⟨(R u76 (R u68 Z590 68) 76),Z4384,(R u76 (R u68 Z590 68) 76),(R u76 (R u68 Z590 68) 76)⟩,⟨(R u76 Z1430 76),(R (R (R Z5388 u26 26) u90 90) u107 107),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2334,Z6918,Z2334,Z2334⟩,(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩,⟨⟨(R u71 Z748 71),(R (R Z4945 u26 26) u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1649,Z5592,Z1649,Z1649⟩,⟨(R u57 Z2512 57),(R Z7228 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3760,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1056,(R Z5155 u84 84),Z1056,Z1056⟩,⟨(R Z1893 u38 38),Z5838,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2719,Z7628,Z2719,Z2719⟩⟩,⟨⟨Z387,(R Z4159 u84 84),Z387,Z387⟩,⟨Z1199,(R (R Z5315 u26 26) u90 90),Z1199,Z1199⟩,⟨Z2164,Z6442,Z2164,Z2164⟩,(R u121 Z2963 121)⟩,⟨⟨Z644,Z4496,Z644,Z644⟩,⟨(R Z1495 u125 125),Z5419,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u126 Z2380 126),Z6939,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3375⟩,⟨⟨(R u76 Z791 76),Z4985,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u65 Z1701 65),Z5639,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2581,Z7313,Z2581,Z2581⟩,Z3591⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3801,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1088,(R (R Z5193 u26 26) u90 90),Z1088,Z1088⟩,⟨(R (R u102 Z1972 102) u104 104),Z6086,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u62 Z2781 62),(R Z7764 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R (R Z4255 u26 26) u90 90),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R u57 Z1253 57),(R (R Z5335 u26 26) u90 90),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2243,Z6594,Z2243,Z2243⟩,(R u121 Z3046 121)⟩,⟨⟨Z684,Z4667,Z684,Z684⟩,⟨Z1564,(R Z5475 u107 107),Z1564,Z1564⟩,⟨Z2423,Z7007,Z2423,Z2423⟩,Z3425⟩,⟨⟨(R u1 Z823 1),(R Z5023 u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u102 Z1744 102),Z5683,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2620,Z7461,Z2620,Z2620⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3694,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5080 u26 26) u84 84) u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R Z1815 u67 67) u107 107),Z5764,(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨Z2661,(R Z7530 u28 28),Z2661,Z2661⟩⟩,⟨⟨(R u7 Z310 7),Z3862,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R Z1127 u118 118),(R Z5238 u107 107),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u71 Z2023 71),Z6222,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u127 Z2868 127)⟩,⟨⟨(R u76 (R u68 Z574 68) 76),(R (R Z4307 u26 26) u90 90),(R u76 (R u68 Z574 68) 76),(R u76 (R u68 Z574 68) 76)⟩,⟨Z1381,(R (R (R Z5373 u26 26) u90 90) u107 107),Z1381,Z1381⟩,⟨(R u76 Z2287 76),Z6890,(R u76 Z2287 76),(R u76 Z2287 76)⟩,(R u62 Z3191 62)⟩,⟨⟨(R u7 Z719 7),Z4930,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1614,Z5545,Z1614,Z1614⟩,⟨(R Z2480 u64 64),Z7079,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3733,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z983,(R Z5128 u84 84),Z983,Z983⟩,⟨Z1846,(R Z5802 u107 107),Z1846,Z1846⟩,⟨(R Z2687 u56 56),Z7581,(R Z2687 u56 56),(R Z2687 u56 56)⟩⟩,⟨⟨(R u7 Z336 7),Z4092,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1165 71),Z5275,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2126 121),(R Z6362 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 Z2946 57)⟩,⟨⟨Z599,Z4400,Z599,Z599⟩,⟨Z1461,(R (R Z5393 u26 26) u90 90),Z1461,Z1461⟩,⟨(R Z2344 u125 125),(R Z6922 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3318⟩,⟨⟨Z758,(R (R Z4950 u26 26) u90 90),Z758,Z758⟩,⟨(R Z1657 u128 128),Z5609,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u121 Z2541 121),Z7294,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3534⟩⟩,⟨⟨⟨(R u76 (R u68 Z178 68) 76),Z3775,(R u76 (R u68 Z178 68) 76),(R u76 (R u68 Z178 68) 76)⟩,⟨Z1064,(R (R Z5160 u84 84) u107 107),Z1064,Z1064⟩,⟨(R u102 Z1900 102),Z5858,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2741,(R Z7650 u28 28),Z2741,Z2741⟩⟩,⟨⟨(R u65 Z415 65),(R Z4172 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1207 u56 56),(R (R Z5320 u26 26) u90 90),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2185,Z6478,Z2185,Z2185⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨Z651,Z4564,Z651,Z651⟩,⟨(R Z1499 u125 125),(R Z5445 u107 107),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u126 (R u102 Z2388 102) 126),(R Z6949 u28 28),(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,Z3384⟩,⟨⟨(R u76 Z797 76),Z4994,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1712,Z5665,Z1712,Z1712⟩,⟨Z2586,(R Z7333 u28 28),Z2586,Z2586⟩,Z3596⟩⟩,⟨⟨⟨(R Z269 u38 38),Z3809,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1100 u30 30),(R (R Z5198 u26 26) u90 90),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R (R (R u102 Z1976 102) u104 104) u118 118),Z6114,(R (R (R u102 Z1976 102) u104 104) u118 118),(R (R (R u102 Z1976 102) u104 104) u118 118)⟩,⟨(R Z2848 u56 56),(R Z7798 u104 104),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z473,(R (R Z4263 u26 26) u90 90),Z473,Z473⟩,⟨(R u121 Z1277 121),(R (R Z5342 u26 26) u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2248,Z6642,Z2248,Z2248⟩,(R u121 Z3059 121)⟩,⟨⟨Z690,Z4688,Z690,Z690⟩,⟨Z1580,Z5486,Z1580,Z1580⟩,⟨(R u127 Z2430 127),Z7055,(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3443⟩,⟨⟨(R u65 Z847 65),Z5031,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1752,Z5689,Z1752,Z1752⟩,⟨Z2634,Z7489,Z2634,Z2634⟩,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3651,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z856 65),Z5040,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1758,Z5698,Z1758,Z1758⟩,⟨Z2643,Z7505,Z2643,Z2643⟩⟩,⟨⟨(R u102 Z288 102),Z3830,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1105,(R (R Z5203 u26 26) u90 90),Z1105,Z1105⟩,⟨(R u7 Z1987 7),(R Z6150 u104 104),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u120 Z2855 120),(R Z7810 u104 104),(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4275 u26 26) u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1352,(R (R Z5347 u26 26) u90 90),Z1352,Z1352⟩,⟨Z2259,(R Z6682 u104 104),Z2259,Z2259⟩,(R (R Z3097 u28 28) u64 64)⟩,⟨⟨Z700,(R Z4909 u84 84),Z700,Z700⟩,⟨(R u127 Z1588 127),Z5495,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u127 Z2443 127),Z7061,(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3712,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z940,(R (R (R Z5086 u26 26) u84 84) u90 90),Z940,Z940⟩,⟨Z1820,Z5775,Z1820,Z1820⟩,⟨Z2666,Z7546,Z2666,Z2666⟩⟩,⟨⟨(R u71 Z320 71),Z3873,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1137 7),(R Z5249 u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2056 u38 38) u56 56),Z6278,(R (R Z2056 u38 38) u56 56),(R (R Z2056 u38 38) u56 56)⟩,(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128)⟩,⟨⟨(R u76 (R u68 Z580 68) 76),(R Z4336 u107 107),(R u76 (R u68 Z580 68) 76),(R u76 (R u68 Z580 68) 76)⟩,⟨Z1389,(R (R Z5378 u26 26) u90 90),Z1389,Z1389⟩,⟨Z2316,Z6895,Z2316,Z2316⟩,(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩,⟨⟨(R u71 Z733 71),(R (R Z4937 u26 26) u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1633,Z5572,Z1633,Z1633⟩,⟨(R (R Z2501 u104 104) u128 128),(R Z7135 u28 28),(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,Z3512⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3741,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1041,(R Z5133 u84 84),Z1041,Z1041⟩,⟨(R u68 Z1854 68),Z5819,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u120 Z2697 120),(R (R Z7592 u28 28) u104 104),(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4128 u26 26) u84 84) u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1174 71),Z5296,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2145,(R Z6410 u28 28),Z2145,Z2145⟩,(R u121 Z2952 121)⟩,⟨⟨Z628,Z4448,Z628,Z628⟩,⟨Z1475,(R (R Z5401 u26 26) u90 90),Z1475,Z1475⟩,⟨(R u62 Z2354 62),(R Z6927 u104 104),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3326⟩,⟨⟨(R Z779 u12 12),Z4959,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u1 Z1672 1),(R Z5619 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2550 121),Z7300,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3551⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3783,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1074,(R Z5170 u84 84),Z1074,Z1074⟩,⟨Z1914,Z6038,Z1914,Z1914⟩,⟨Z2761,(R Z7744 u28 28),Z2761,Z2761⟩⟩,⟨⟨(R u65 Z427 65),Z4200,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u120 Z1223 120),(R (R Z5327 u26 26) u90 90),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2196,(R Z6542 u28 28),Z2196,Z2196⟩,(R u57 Z3020 57)⟩,⟨⟨Z657,(R Z4608 u107 107),Z657,Z657⟩,⟨(R u126 Z1542 126),(R Z5464 u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2401,(R Z6972 u28 28),Z2401,Z2401⟩,Z3412⟩,⟨⟨(R u76 Z802 76),(R Z5012 u107 107),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R Z1734 u38 38),(R Z5673 u107 107),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2607 u118 118),Z7379,(R Z2607 u118 118),(R Z2607 u118 118)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3665,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z889 u26 26),(R Z5067 u84 84),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1787,(R Z5754 u107 107),Z1787,Z1787⟩,⟨Z2649,Z7515,Z2649,Z2649⟩⟩,⟨⟨(R u102 Z292 102),Z3839,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1113,Z5216,Z1113,Z1113⟩,⟨(R u7 Z1995 7),Z6166,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u127 (R u120 Z2859 120) 127),(R Z7825 u104 104),(R u127 (R u120 Z2859 120) 127),(R u127 (R u120 Z2859 120) 127)⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4288 u26 26) u90 90),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R Z1363 u28 28),(R (R (R Z5354 u26 26) u90 90) u107 107),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2280,Z6702,Z2280,Z2280⟩,(R Z3120 u128 128)⟩,⟨⟨Z704,(R Z4919 u84 84),Z704,Z704⟩,⟨(R u127 Z1592 127),Z5514,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2461,Z7070,Z2461,Z2461⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3719,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z966 u67 67) u84 84),(R Z5103 u84 84),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1826,(R Z5791 u107 107),Z1826,Z1826⟩,⟨Z2674,Z7550,Z2674,Z2674⟩⟩,⟨⟨(R u71 Z325 71),Z3877,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1145 7),Z5253,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2095 57),(R Z6310 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u76 (R u68 Z587 68) 76),Z4348,(R u76 (R u68 Z587 68) 76),(R u76 (R u68 Z587 68) 76)⟩,⟨Z1393,(R (R (R Z5384 u26 26) u90 90) u107 107),Z1393,Z1393⟩,⟨Z2325,Z6899,Z2325,Z2325⟩,(R u127 Z3257 127)⟩,⟨⟨(R u71 Z742 71),(R (R Z4942 u26 26) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1640,(R Z5589 u107 107),Z1640,Z1640⟩,⟨(R (R Z2506 u104 104) u128 128),Z7174,(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3757,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1051,(R Z5150 u84 84),Z1051,Z1051⟩,⟨(R u68 Z1864 68),Z5828,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2706,(R Z7596 u28 28),Z2706,Z2706⟩⟩,⟨⟨(R u71 (R u68 Z365 68) 71),(R Z4140 u84 84),(R u71 (R u68 Z365 68) 71),(R u71 (R u68 Z365 68) 71)⟩,⟨Z1187,Z5308,Z1187,Z1187⟩,⟨Z2157,(R Z6431 u104 104),Z2157,Z2157⟩,(R u121 Z2957 121)⟩,⟨⟨Z635,Z4484,Z635,Z635⟩,⟨Z1485,(R (R Z5408 u26 26) u90 90),Z1485,Z1485⟩,⟨(R u62 Z2367 62),(R Z6936 u28 28),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3341⟩,⟨⟨Z787,Z4981,Z787,Z787⟩,⟨(R u65 Z1695 65),Z5634,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2563,Z7308,Z2563,Z2563⟩,Z3577⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3789,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1079,(R Z5178 u84 84),Z1079,Z1079⟩,⟨(R u102 Z1959 102),(R Z6062 u28 28),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7752 u28 28),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z436,Z4240,Z436,Z436⟩,⟨Z1235,(R (R Z5332 u26 26) u90 90),Z1235,Z1235⟩,⟨Z2212,(R Z6562 u28 28),Z2212,Z2212⟩,(R u57 Z3033 57)⟩,⟨⟨(R Z677 u30 30),Z4644,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1554,Z5471,Z1554,Z1554⟩,⟨Z2406,Z6983,Z2406,Z2406⟩,Z3420⟩,⟨⟨Z811,Z5019,Z811,Z811⟩,⟨Z1740,Z5680,Z1740,Z1740⟩,⟨(R Z2612 u118 118),(R Z7434 u28 28),(R Z2612 u118 118),(R Z2612 u118 118)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3690,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5076 u26 26) u84 84) u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1797,(R Z5759 u107 107),Z1797,Z1797⟩,⟨Z2657,(R (R Z7526 u28 28) u104 104),Z2657,Z2657⟩⟩,⟨⟨(R u7 Z303 7),Z3859,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R Z1124 u118 118),Z5229,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u71 Z2019 71),Z6206,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z2864⟩,⟨⟨(R u76 Z525 76),(R (R Z4297 u26 26) u90 90),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1375,(R (R Z5358 u26 26) u90 90),Z1375,Z1375⟩,⟨(R u76 Z2284 76),Z6887,(R u76 Z2284 76),(R u76 Z2284 76)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u7 Z713 7),Z4927,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u127 Z1598 127),Z5525,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R Z2475 u64 64),Z7075,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3475⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3726,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z971,(R Z5115 u84 84),Z971,Z971⟩,⟨Z1835,(R Z5797 u107 107),Z1835,Z1835⟩,⟨Z2681,Z7566,Z2681,Z2681⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4059 u26 26) u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1158 71),Z5270,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2115 121),Z6342,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u57 Z2943 57)⟩,⟨⟨(R u76 Z591 76),(R Z4388 u107 107),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u76 Z1439 76),(R (R Z5390 u26 26) u90 90),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2336,Z6919,Z2336,Z2336⟩,(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩,⟨⟨(R u71 Z749 71),(R (R Z4946 u26 26) u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1654 u128 128),Z5593,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u57 Z2518 57),(R Z7253 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3528⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3762,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1058,(R (R Z5157 u84 84) u107 107),Z1058,Z1058⟩,⟨(R Z1894 u38 38),Z5839,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2723,(R Z7633 u28 28),Z2723,Z2723⟩⟩,⟨⟨(R u1 Z389 1),(R Z4163 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1203,(R (R Z5317 u26 26) u90 90),Z1203,Z1203⟩,⟨Z2166,Z6446,Z2166,Z2166⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨Z646,(R Z4555 u107 107),Z646,Z646⟩,⟨(R Z1496 u125 125),Z5423,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u126 (R u102 Z2382 102) 126),(R Z6941 u104 104),(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,Z3376⟩,⟨⟨Z794,Z4986,Z794,Z794⟩,⟨(R u65 Z1703 65),Z5643,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2582,Z7318,Z2582,Z2582⟩,Z3593⟩⟩,⟨⟨⟨Z247,Z3803,Z247,Z247⟩,⟨Z1092,(R (R Z5194 u26 26) u90 90),Z1092,Z1092⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),Z6090,(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,⟨(R u62 Z2790 62),(R Z7765 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4256 u26 26) u90 90),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u57 Z1254 57),(R (R Z5336 u26 26) u90 90),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2244,Z6614,Z2244,Z2244⟩,(R u121 Z3048 121)⟩,⟨⟨Z686,Z4668,Z686,Z686⟩,⟨Z1565,(R Z5476 u107 107),Z1565,Z1565⟩,⟨(R Z2425 u63 63),Z7037,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3427⟩,⟨⟨(R u65 Z840 65),(R Z5027 u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1746,Z5685,Z1746,Z1746⟩,⟨Z2623,(R Z7463 u104 104),Z2623,Z2623⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3696,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z926,(R (R (R Z5081 u26 26) u84 84) u90 90),Z926,Z926⟩,⟨(R (R Z1816 u67 67) u107 107),Z5766,(R (R Z1816 u67 67) u107 107),(R (R Z1816 u67 67) u107 107)⟩,⟨Z2662,Z7537,Z2662,Z2662⟩⟩,⟨⟨(R u7 Z314 7),Z3863,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1128 u118 118),Z5241,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R Z2052 u38 38),Z6226,(R Z2052 u38 38),(R Z2052 u38 38)⟩,(R u127 Z2869 127)⟩,⟨⟨(R u76 Z576 76),(R (R Z4308 u26 26) u90 90),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1384,(R (R Z5374 u26 26) u90 90),Z1384,Z1384⟩,⟨(R u76 Z2288 76),(R Z6891 u28 28),(R u76 Z2288 76),(R u76 Z2288 76)⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,⟨⟨(R u7 Z720 7),Z4931,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5553 u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2481,Z7088,Z2481,Z2481⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3735,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z992 u28 28),(R (R Z5129 u84 84) u107 107),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1847,(R Z5805 u107 107),Z1847,Z1847⟩,⟨(R Z2689 u56 56),(R Z7588 u28 28),(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u7 Z337 7),Z4096,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1167 71),(R Z5279 u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2128 121),Z6366,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 Z2947 57)⟩,⟨⟨Z609,Z4404,Z609,Z609⟩,⟨(R Z1469 u30 30),(R (R Z5395 u26 26) u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2345 u125 125),Z6923,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3319⟩,⟨⟨Z761,Z4954,Z761,Z761⟩,⟨(R Z1658 u128 128),Z5610,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u121 Z2542 121),Z7295,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3545⟩⟩,⟨⟨⟨(R u76 (R u68 Z182 68) 76),Z3776,(R u76 (R u68 Z182 68) 76),(R u76 (R u68 Z182 68) 76)⟩,⟨Z1067,(R (R Z5163 u84 84) u107 107),Z1067,Z1067⟩,⟨(R u102 Z1902 102),Z5864,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z2744,Z7671,Z2744,Z2744⟩⟩,⟨⟨(R u65 Z418 65),(R Z4176 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1210,(R (R Z5321 u26 26) u90 90),Z1210,Z1210⟩,⟨Z2186,Z6490,Z2186,Z2186⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z652,Z4576,Z652,Z652⟩,⟨(R u126 Z1530 126),Z5446,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u126 Z2390 126),Z6950,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3385⟩,⟨⟨Z798,Z4995,Z798,Z798⟩,⟨Z1715,Z5666,Z1715,Z1715⟩,⟨Z2589,Z7337,Z2589,Z2589⟩,Z3609⟩⟩,⟨⟨⟨(R Z270 u38 38),Z3818,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1101 u30 30),(R (R (R Z5199 u26 26) u90 90) u107 107),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1977,Z6118,Z1977,Z1977⟩,⟨(R (R Z2850 u56 56) u63 63),Z7799,(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z4264 u26 26) u90 90),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u121 Z1279 121),(R (R (R Z5343 u26 26) u90 90) u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2250,Z6646,Z2250,Z2250⟩,Z3071⟩,⟨⟨Z692,Z4696,Z692,Z692⟩,⟨(R u127 Z1583 127),Z5488,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2431,Z7056,Z2431,Z2431⟩,Z3445⟩,⟨⟨(R u65 Z849 65),Z5032,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1754,Z5691,Z1754,Z1754⟩,⟨Z2635,(R Z7491 u28 28),Z2635,Z2635⟩,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3656,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z859,Z5042,Z859,Z859⟩,⟨Z1762,Z5700,Z1762,Z1762⟩,⟨Z2645,Z7508,Z2645,Z2645⟩⟩,⟨⟨(R u102 Z289 102),Z3833,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1107,(R (R Z5204 u26 26) u90 90),Z1107,Z1107⟩,⟨(R u7 Z1990 7),Z6154,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u127 (R u120 Z2856 120) 127),Z7812,(R u127 (R u120 Z2856 120) 127),(R u127 (R u120 Z2856 120) 127)⟩⟩,⟨⟨Z493,(R (R (R Z4279 u26 26) u90 90) u107 107),Z493,Z493⟩,⟨Z1353,(R (R Z5348 u26 26) u90 90),Z1353,Z1353⟩,⟨(R Z2264 u12 12),Z6690,(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3117⟩,⟨⟨Z701,(R Z4911 u84 84),Z701,Z701⟩,⟨(R u127 Z1589 127),Z5501,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R Z2449 u107 107),(R Z7063 u104 104),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3713,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z943,(R Z5090 u84 84),Z943,Z943⟩,⟨Z1821,Z5777,Z1821,Z1821⟩,⟨Z2668,(R Z7547 u104 104),Z2668,Z2668⟩⟩,⟨⟨(R u71 Z321 71),Z3874,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1139 7),Z5250,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2083,Z6286,Z2083,Z2083⟩,(R (R u120 (R Z2929 u104 104) 120) u128 128)⟩,⟨⟨(R u76 (R u68 Z581 68) 76),Z4340,(R u76 (R u68 Z581 68) 76),(R u76 (R u68 Z581 68) 76)⟩,⟨Z1390,(R (R Z5380 u26 26) u90 90),Z1390,Z1390⟩,⟨Z2318,(R Z6896 u104 104),Z2318,Z2318⟩,(R u127 Z3254 127)⟩,⟨⟨(R u71 Z736 71),(R (R Z4938 u26 26) u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1634,Z5573,Z1634,Z1634⟩,⟨(R Z2503 u128 128),Z7156,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3515⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3742,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1044,(R Z5136 u84 84),Z1044,Z1044⟩,⟨Z1858,Z5821,Z1858,Z1858⟩,⟨(R u120 Z2698 120),(R Z7593 u28 28),(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨(R u71 (R u68 Z361 68) 71),(R Z4131 u84 84),(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨(R u71 Z1175 71),Z5298,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2147,Z6415,Z2147,Z2147⟩,(R u121 Z2953 121)⟩,⟨⟨Z629,Z4452,Z629,Z629⟩,⟨Z1476,(R (R Z5403 u26 26) u90 90),Z1476,Z1476⟩,⟨(R u62 Z2358 62),Z6928,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3333⟩,⟨⟨(R Z780 u12 12),Z4960,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u65 Z1689 65),(R Z5620 u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2551 121),(R Z7302 u104 104),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3572⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3784,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1075,(R Z5172 u84 84),Z1075,Z1075⟩,⟨Z1923,Z6042,Z1923,Z1923⟩,⟨Z2764,(R Z7746 u28 28),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z428 65),Z4205,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u120 Z1224 120),(R (R Z5328 u26 26) u90 90),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2198,(R (R Z6550 u28 28) u104 104),Z2198,Z2198⟩,(R u57 Z3021 57)⟩,⟨⟨Z663,Z4624,Z663,Z663⟩,⟨(R u126 Z1546 126),Z5465,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2402,Z6976,Z2402,Z2402⟩,Z3413⟩,⟨⟨(R u76 Z803 76),Z5013,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R Z1735 u38 38),(R Z5674 u107 107),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2608 u118 118),Z7399,(R Z2608 u118 118),(R Z2608 u118 118)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3666,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z897,(R (R (R Z5073 u26 26) u84 84) u90 90),Z897,Z897⟩,⟨Z1788,(R Z5755 u107 107),Z1788,Z1788⟩,⟨Z2651,Z7518,Z2651,Z2651⟩⟩,⟨⟨(R u102 Z293 102),Z3841,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1114,Z5218,Z1114,Z1114⟩,⟨(R u7 Z1996 7),Z6178,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u127 (R u120 Z2860 120) 127),Z7828,(R u127 (R u120 Z2860 120) 127),(R u127 (R u120 Z2860 120) 127)⟩⟩,⟨⟨Z519,(R (R Z4291 u26 26) u90 90),Z519,Z519⟩,⟨(R Z1364 u28 28),(R (R Z5355 u26 26) u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u76 Z2281 76),Z6884,(R u76 Z2281 76),(R u76 Z2281 76)⟩,(R Z3123 u128 128)⟩,⟨⟨Z705,(R (R Z4921 u26 26) u90 90),Z705,Z705⟩,⟨(R u127 Z1594 127),Z5515,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2463,(R Z7072 u28 28),Z2463,Z2463⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3721,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z967 u67 67) u84 84),(R (R Z5106 u84 84) u107 107),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1829,(R Z5792 u107 107),Z1829,Z1829⟩,⟨Z2675,Z7553,Z2675,Z2675⟩⟩,⟨⟨(R u71 Z326 71),Z3878,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1146 7),Z5254,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2099 57),(R Z6330 u104 104),(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u76 Z588 76),Z4352,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u76 Z1426 76),(R (R (R Z5385 u26 26) u90 90) u107 107),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2330,Z6900,Z2330,Z2330⟩,(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩,⟨⟨(R u71 Z745 71),(R (R (R Z4943 u26 26) u90 90) u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1643,Z5590,Z1643,Z1643⟩,⟨Z2507,(R Z7178 u28 28),Z2507,Z2507⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3758,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1053,(R Z5151 u84 84),Z1053,Z1053⟩,⟨(R Z1865 u104 104),Z5830,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u120 Z2709 120),Z7614,(R u120 Z2709 120),(R u120 Z2709 120)⟩⟩,⟨⟨(R u71 (R u68 Z366 68) 71),(R Z4144 u84 84),(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨Z1193,(R (R Z5313 u26 26) u90 90),Z1193,Z1193⟩,⟨Z2159,Z6434,Z2159,Z2159⟩,(R u121 Z2961 121)⟩,⟨⟨Z637,Z4488,Z637,Z637⟩,⟨Z1487,(R (R Z5410 u26 26) u90 90),Z1487,Z1487⟩,⟨(R Z2370 u38 38),Z6937,(R Z2370 u38 38),(R Z2370 u38 38)⟩,Z3372⟩,⟨⟨Z788,Z4983,Z788,Z788⟩,⟨(R u65 Z1698 65),Z5636,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2576,Z7309,Z2576,Z2576⟩,Z3579⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3792,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1082,(R Z5181 u84 84),Z1082,Z1082⟩,⟨(R u102 Z1968 102),Z6074,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7753 u28 28),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z440,Z4248,Z440,Z440⟩,⟨(R u57 Z1248 57),(R (R Z5333 u26 26) u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2213,(R Z6566 u28 28),Z2213,Z2213⟩,(R u57 Z3034 57)⟩,⟨⟨Z680,Z4652,Z680,Z680⟩,⟨Z1555,(R Z5473 u107 107),Z1555,Z1555⟩,⟨Z2408,Z6988,Z2408,Z2408⟩,Z3422⟩,⟨⟨(R u1 Z814 1),(R Z5021 u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1741,Z5681,Z1741,Z1741⟩,⟨Z2613,(R Z7449 u28 28),Z2613,Z2613⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3691,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z913 u84 84),(R (R (R Z5078 u26 26) u84 84) u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R Z1813 u67 67) u107 107),Z5761,(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,⟨Z2658,(R Z7527 u28 28),Z2658,Z2658⟩⟩,⟨⟨(R u7 Z308 7),Z3860,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1125 u118 118),Z5231,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u71 Z2021 71),(R Z6214 u104 104),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u127 Z2865 127)⟩,⟨⟨Z531,(R (R Z4299 u26 26) u90 90),Z531,Z531⟩,⟨Z1376,(R (R Z5359 u26 26) u90 90),Z1376,Z1376⟩,⟨Z2285,Z6888,Z2285,Z2285⟩,(R u62 Z3181 62)⟩,⟨⟨(R u7 Z714 7),(R Z4928 u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1600,Z5526,Z1600,Z1600⟩,⟨(R Z2477 u64 64),(R Z7077 u104 104),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3727,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z974,(R Z5121 u84 84),Z974,Z974⟩,⟨(R Z1842 u4 4),(R Z5798 u107 107),(R Z1842 u4 4),(R Z1842 u4 4)⟩,⟨Z2682,(R Z7568 u28 28),Z2682,Z2682⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R Z4060 u26 26) u90 90),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u71 Z1161 71),Z5271,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2117 121),Z6350,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u57 Z2944 57)⟩,⟨⟨(R u76 (R u68 Z592 68) 76),Z4392,(R u76 (R u68 Z592 68) 76),(R u76 (R u68 Z592 68) 76)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5391 u26 26) u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2339,Z6920,Z2339,Z2339⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨(R u71 Z751 71),(R (R Z4947 u26 26) u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1655 u128 128),Z5596,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u121 Z2535 121),(R Z7255 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3531⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3763,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1060,(R (R Z5158 u84 84) u107 107),Z1060,Z1060⟩,⟨Z1897,Z5845,Z1897,Z1897⟩,⟨Z2735,Z7639,Z2735,Z2735⟩⟩,⟨⟨(R u1 Z392 1),(R Z4167 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1205 u56 56),(R (R (R Z5318 u26 26) u90 90) u107 107),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2177,Z6447,Z2177,Z2177⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨Z647,(R Z4556 u107 107),Z647,Z647⟩,⟨(R Z1497 u125 125),Z5437,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u126 Z2384 126),Z6942,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3380⟩,⟨⟨(R u76 Z795 76),Z4989,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u65 Z1704 65),(R Z5663 u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2584,(R Z7322 u28 28),Z2584,Z2584⟩,Z3594⟩⟩,⟨⟨⟨Z261,Z3805,Z261,Z261⟩,⟨(R Z1097 u30 30),(R (R Z5195 u26 26) u90 90),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R (R (R u102 Z1974 102) u104 104) u118 118),Z6102,(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R (R u102 Z1974 102) u104 104) u118 118)⟩,⟨Z2825,(R Z7766 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z4259 u26 26) u90 90),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u121 Z1274 121),(R (R Z5338 u26 26) u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2245,Z6622,Z2245,Z2245⟩,(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨Z687,Z4676,Z687,Z687⟩,⟨Z1574,(R Z5479 u107 107),Z1574,Z1574⟩,⟨(R Z2426 u63 63),Z7039,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3430⟩,⟨⟨(R u65 Z843 65),Z5029,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u102 Z1749 102),Z5687,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨Z2625,Z7464,Z2625,Z2625⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3707,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z932,(R (R (R Z5082 u26 26) u84 84) u90 90),Z932,Z932⟩,⟨(R (R Z1817 u67 67) u107 107),Z5768,(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,⟨Z2663,Z7539,Z2663,Z2663⟩⟩,⟨⟨(R u7 Z316 7),Z3864,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1129,Z5242,Z1129,Z1129⟩,⟨(R (R Z2053 u38 38) u56 56),Z6234,(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,(R u120 Z2911 120)⟩,⟨⟨(R u76 (R u68 Z577 68) 76),Z4316,(R u76 (R u68 Z577 68) 76),(R u76 (R u68 Z577 68) 76)⟩,⟨Z1385,(R (R Z5375 u26 26) u90 90),Z1385,Z1385⟩,⟨(R Z2289 u107 107),Z6892,(R Z2289 u107 107),(R Z2289 u107 107)⟩,(R u126 Z3205 126)⟩,⟨⟨(R u7 Z722 7),Z4932,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5560,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2484,Z7091,Z2484,Z2484⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3737,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z996 u4 4) u28 28),(R Z5130 u84 84),(R (R Z996 u4 4) u28 28),(R (R Z996 u4 4) u28 28)⟩,⟨(R u68 Z1848 68),(R Z5809 u107 107),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u120 Z2693 120),(R Z7589 u28 28),(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R u7 Z338 7),Z4108,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1169 71),Z5285,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2131 u107 107),Z6374,(R Z2131 u107 107),(R Z2131 u107 107)⟩,(R u57 Z2948 57)⟩,⟨⟨Z620,Z4408,Z620,Z620⟩,⟨(R Z1470 u30 30),(R (R Z5397 u26 26) u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2346 u125 125),Z6924,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3320⟩,⟨⟨Z768,Z4956,Z768,Z768⟩,⟨Z1659,Z5615,Z1659,Z1659⟩,⟨(R u121 Z2544 121),(R Z7297 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3546⟩⟩,⟨⟨⟨(R u76 (R u68 Z185 68) 76),Z3778,(R u76 (R u68 Z185 68) 76),(R u76 (R u68 Z185 68) 76)⟩,⟨Z1070,(R Z5166 u84 84),Z1070,Z1070⟩,⟨(R u102 Z1903 102),Z5939,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨Z2745,(R Z7693 u28 28),Z2745,Z2745⟩⟩,⟨⟨(R u65 Z421 65),(R Z4184 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u120 Z1212 120),(R (R Z5322 u26 26) u90 90),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2187,(R Z6494 u28 28),Z2187,Z2187⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z653,Z4584,Z653,Z653⟩,⟨(R u126 Z1535 126),Z5447,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 (R u102 Z2391 102) 126),Z6952,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,Z3386⟩,⟨⟨Z799,Z4996,Z799,Z799⟩,⟨Z1720,Z5667,Z1720,Z1720⟩,⟨Z2590,(R Z7338 u104 104),Z2590,Z2590⟩,Z3611⟩⟩,⟨⟨⟨(R Z271 u38 38),Z3823,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R Z1102 u30 30),(R (R Z5200 u26 26) u90 90),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u7 Z1981 7),Z6126,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u120 Z2852 120),Z7801,(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z4265 u26 26) u90 90),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u121 Z1280 121),(R (R Z5344 u26 26) u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2253,Z6650,Z2253,Z2253⟩,(R Z3092 u64 64)⟩,⟨⟨Z693,Z4704,Z693,Z693⟩,⟨Z1584,Z5489,Z1584,Z1584⟩,⟨(R u127 Z2435 127),(R Z7058 u28 28),(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3446⟩,⟨⟨(R u65 Z851 65),Z5034,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u102 Z1755 102),Z5693,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2637,Z7497,Z2637,Z2637⟩,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3661,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z864,Z5043,Z864,Z864⟩,⟨Z1770,Z5703,Z1770,Z1770⟩,⟨Z2646,(R Z7512 u28 28),Z2646,Z2646⟩⟩,⟨⟨Z290,Z3835,Z290,Z290⟩,⟨Z1108,(R (R Z5206 u26 26) u90 90),Z1108,Z1108⟩,⟨(R u7 Z1992 7),Z6158,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u120 Z2857 120),Z7813,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4283 u26 26) u90 90),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1355,(R (R Z5350 u26 26) u90 90),Z1355,Z1355⟩,⟨(R Z2268 u12 12),Z6694,(R Z2268 u12 12),(R Z2268 u12 12)⟩,(R Z3118 u128 128)⟩,⟨⟨Z702,(R Z4914 u84 84),Z702,Z702⟩,⟨Z1590,Z5509,Z1590,Z1590⟩,⟨Z2454,Z7064,Z2454,Z2454⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3716,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z958,(R Z5096 u84 84),Z958,Z958⟩,⟨Z1823,Z5784,Z1823,Z1823⟩,⟨Z2669,Z7548,Z2669,Z2669⟩⟩,⟨⟨(R u71 Z322 71),Z3875,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1141 7),Z5251,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2086 57),Z6294,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128)⟩,⟨⟨(R u76 (R u68 Z583 68) 76),Z4344,(R u76 (R u68 Z583 68) 76),(R u76 (R u68 Z583 68) 76)⟩,⟨Z1391,(R (R (R Z5382 u26 26) u90 90) u107 107),Z1391,Z1391⟩,⟨Z2319,Z6897,Z2319,Z2319⟩,(R u127 Z3255 127)⟩,⟨⟨(R u71 Z739 71),(R (R Z4939 u26 26) u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1637,Z5582,Z1637,Z1637⟩,⟨(R (R Z2504 u104 104) u128 128),(R Z7164 u104 104),(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3754,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1046,(R (R Z5148 u84 84) u107 107),Z1046,Z1046⟩,⟨(R u68 Z1859 68),Z5823,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u120 Z2703 120),(R Z7594 u28 28),(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4132 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1182,Z5301,Z1182,Z1182⟩,⟨Z2151,Z6422,Z2151,Z2151⟩,(R u121 Z2955 121)⟩,⟨⟨Z631,Z4481,Z631,Z631⟩,⟨Z1481,(R (R Z5404 u26 26) u90 90),Z1481,Z1481⟩,⟨(R u62 Z2360 62),Z6932,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3337⟩,⟨⟨(R Z783 u12 12),Z4973,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u65 Z1692 65),Z5632,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2556,Z7303,Z2556,Z2556⟩,Z3574⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3786,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1076,(R Z5173 u84 84),Z1076,Z1076⟩,⟨(R u102 Z1955 102),Z6046,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7750 u28 28),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z430 65),Z4208,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u120 Z1228 120),(R (R Z5330 u26 26) u90 90),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2207,(R Z6554 u28 28),Z2207,Z2207⟩,(R u57 Z3022 57)⟩,⟨⟨(R Z675 u30 30),Z4628,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R Z1547 u90 90),Z5467,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2403,Z6978,Z2403,Z2403⟩,Z3415⟩,⟨⟨Z804,Z5014,Z804,Z804⟩,⟨(R Z1738 u38 38),(R Z5675 u107 107),(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨Z2610,(R Z7401 u28 28),Z2610,Z2610⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3670,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z909,(R (R (R Z5074 u26 26) u84 84) u90 90),Z909,Z909⟩,⟨Z1790,(R Z5756 u107 107),Z1790,Z1790⟩,⟨Z2652,(R Z7522 u28 28),Z2652,Z2652⟩⟩,⟨⟨Z294,Z3854,Z294,Z294⟩,⟨Z1116,Z5222,Z1116,Z1116⟩,⟨(R u71 Z2016 71),Z6182,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u127 Z2862 127),(R Z7844 u104 104),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u76 Z520 76),(R (R Z4292 u26 26) u90 90),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1369,(R (R Z5356 u26 26) u90 90),Z1369,Z1369⟩,⟨Z2282,Z6885,Z2282,Z2282⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R u7 Z707 7),Z4924,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u127 Z1595 127),Z5522,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2467,Z7073,Z2467,Z2467⟩,Z3471⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3722,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R (R Z968 u67 67) u84 84),(R Z5109 u84 84),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1830,(R Z5794 u107 107),Z1830,Z1830⟩,⟨Z2676,(R Z7557 u104 104),Z2676,Z2676⟩⟩,⟨⟨(R u71 Z330 71),Z3879,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1148 7),Z5256,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2100 57),Z6334,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u76 (R u68 Z589 68) 76),Z4356,(R u76 (R u68 Z589 68) 76),(R u76 (R u68 Z589 68) 76)⟩,⟨Z1427,(R (R (R Z5386 u26 26) u90 90) u107 107),Z1427,Z1427⟩,⟨Z2332,Z6901,Z2332,Z2332⟩,(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩,⟨⟨(R u71 Z746 71),(R (R Z4944 u26 26) u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1646,Z5591,Z1646,Z1646⟩,⟨(R u57 Z2509 57),(R Z7217 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3759,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1054,(R Z5152 u84 84),Z1054,Z1054⟩,⟨Z1871,Z5833,Z1871,Z1871⟩,⟨(R Z2716 u84 84),Z7616,(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4155 u84 84) u107 107),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1196,(R (R Z5314 u26 26) u90 90),Z1196,Z1196⟩,⟨Z2162,Z6438,Z2162,Z2162⟩,(R u121 Z2962 121)⟩,⟨⟨Z641,Z4492,Z641,Z641⟩,⟨Z1490,(R (R Z5413 u26 26) u90 90),Z1490,Z1490⟩,⟨(R u126 Z2377 126),Z6938,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3373⟩,⟨⟨(R u76 Z790 76),Z4984,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u65 Z1700 65),Z5638,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2579,Z7311,Z2579,Z2579⟩,Z3589⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3795,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1086,(R Z5185 u84 84),Z1086,Z1086⟩,⟨(R (R (R u102 Z1971 102) u104 104) u118 118),(R Z6082 u104 104),(R (R (R u102 Z1971 102) u104 104) u118 118),(R (R (R u102 Z1971 102) u104 104) u118 118)⟩,⟨(R u62 Z2777 62),(R (R Z7759 u28 28) u104 104),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z447,(R (R Z4253 u26 26) u90 90),Z447,Z447⟩,⟨(R u57 Z1250 57),(R (R Z5334 u26 26) u90 90),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2242,Z6586,Z2242,Z2242⟩,(R u127 (R u121 Z3045 121) 127)⟩,⟨⟨Z683,Z4660,Z683,Z683⟩,⟨Z1558,(R Z5474 u107 107),Z1558,Z1558⟩,⟨Z2412,(R Z6997 u28 28),Z2412,Z2412⟩,Z3424⟩,⟨⟨(R u1 Z817 1),(R Z5022 u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u102 Z1743 102),Z5682,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2619,Z7454,Z2619,Z2619⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3692,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R (R Z5079 u26 26) u84 84) u90 90) u107 107),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1814 u67 67),Z5762,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨Z2660,(R Z7528 u28 28),Z2660,Z2660⟩⟩,⟨⟨(R u7 Z309 7),Z3861,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1126 u118 118),Z5235,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u71 Z2022 71),Z6218,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u127 Z2866 127)⟩,⟨⟨(R (R Z545 u67 67) u107 107),(R (R Z4300 u26 26) u90 90),(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,⟨Z1379,(R (R Z5361 u26 26) u90 90),Z1379,Z1379⟩,⟨(R u76 Z2286 76),Z6889,(R u76 Z2286 76),(R u76 Z2286 76)⟩,(R u62 Z3182 62)⟩,⟨⟨(R u7 Z716 7),Z4929,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1606,Z5527,Z1606,Z1606⟩,⟨(R Z2478 u64 64),Z7078,(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3729,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z977,(R Z5122 u84 84),Z977,Z977⟩,⟨(R Z1843 u4 4),(R Z5800 u107 107),(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨Z2686,(R Z7578 u28 28),Z2686,Z2686⟩⟩,⟨⟨Z334,Z4067,Z334,Z334⟩,⟨(R u71 Z1163 71),Z5273,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2119 121),Z6359,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u76 Z595 76),Z4396,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1447,(R (R Z5392 u26 26) u90 90),Z1447,Z1447⟩,⟨(R Z2342 u125 125),Z6921,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3317⟩,⟨⟨Z754,(R (R Z4948 u26 26) u90 90),Z754,Z754⟩,⟨(R Z1656 u128 128),(R Z5608 u107 107),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u121 Z2538 121),Z7293,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3533⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3764,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1062,(R (R Z5159 u84 84) u107 107),Z1062,Z1062⟩,⟨(R u102 Z1899 102),Z5855,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2740,(R Z7646 u28 28),Z2740,Z2740⟩⟩,⟨⟨(R u1 Z398 1),(R Z4168 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1206 u56 56),(R (R Z5319 u26 26) u90 90),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2183,(R Z6454 u28 28),Z2183,Z2183⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨Z649,Z4560,Z649,Z649⟩,⟨(R Z1498 u125 125),Z5444,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u126 Z2386 126),Z6947,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3382⟩,⟨⟨(R u76 Z796 76),Z4992,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1706,Z5664,Z1706,Z1706⟩,⟨Z2585,Z7332,Z2585,Z2585⟩,Z3595⟩⟩,⟨⟨⟨Z268,Z3806,Z268,Z268⟩,⟨(R Z1098 u30 30),(R (R Z5196 u26 26) u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R (R u102 Z1975 102) u118 118),Z6106,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨Z2838,(R Z7768 u28 28),Z2838,Z2838⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z4260 u26 26) u90 90),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u121 Z1276 121),(R (R Z5340 u26 26) u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2247,Z6638,Z2247,Z2247⟩,(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨Z689,Z4680,Z689,Z689⟩,⟨(R Z1579 u63 63),Z5482,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2429,Z7054,Z2429,Z2429⟩,Z3441⟩,⟨⟨(R u65 Z845 65),Z5030,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u102 Z1750 102),Z5688,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2632,Z7465,Z2632,Z2632⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3708,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z935,(R (R (R Z5083 u26 26) u84 84) u90 90),Z935,Z935⟩,⟨Z1818,Z5772,Z1818,Z1818⟩,⟨Z2664,(R Z7541 u104 104),Z2664,Z2664⟩⟩,⟨⟨(R u7 Z317 7),Z3866,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1132 7),Z5243,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2054 u38 38) u56 56),Z6245,(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128)⟩,⟨⟨(R u76 Z578 76),Z4324,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1387,(R (R Z5376 u26 26) u90 90),Z1387,Z1387⟩,⟨Z2295,Z6893,Z2295,Z2295⟩,(R u126 Z3206 126)⟩,⟨⟨(R u7 Z723 7),Z4933,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5562,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2487,(R Z7097 u28 28),Z2487,Z2487⟩,Z3505⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3738,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1023,(R Z5131 u84 84),Z1023,Z1023⟩,⟨Z1852,(R Z5812 u107 107),Z1852,Z1852⟩,⟨Z2694,(R Z7590 u28 28),Z2694,Z2694⟩⟩,⟨⟨(R u7 Z342 7),Z4116,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1171 71),Z5288,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2136,Z6386,Z2136,Z2136⟩,(R u121 Z2949 121)⟩,⟨⟨Z621,Z4416,Z621,Z621⟩,⟨(R Z1471 u30 30),(R (R Z5398 u26 26) u90 90),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2348,Z6925,Z2348,Z2348⟩,Z3321⟩,⟨⟨Z774,(R Z4957 u107 107),Z774,Z774⟩,⟨(R u1 Z1663 1),(R Z5617 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2547 121),Z7298,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3547⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u67 67) 68) u84 84),Z3780,(R (R u68 (R Z190 u67 67) 68) u84 84),(R (R u68 (R Z190 u67 67) 68) u84 84)⟩,⟨Z1072,(R Z5167 u84 84),Z1072,Z1072⟩,⟨(R u102 Z1905 102),Z6030,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2757,(R Z7737 u28 28),Z2757,Z2757⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4191 u26 26) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u120 Z1217 120),(R (R Z5323 u26 26) u90 90),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2188,(R Z6534 u28 28),Z2188,Z2188⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z654,(R Z4592 u107 107),Z654,Z654⟩,⟨(R u126 Z1536 126),Z5448,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u126 Z2393 126),Z6955,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3388⟩,⟨⟨Z800,Z4997,Z800,Z800⟩,⟨Z1726,Z5668,Z1726,Z1726⟩,⟨Z2596,Z7340,Z2596,Z2596⟩,Z3613⟩⟩,⟨⟨⟨(R u102 Z286 102),Z3824,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1103,(R (R Z5201 u26 26) u90 90),Z1103,Z1103⟩,⟨(R u7 Z1984 7),(R Z6130 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u127 (R u120 Z2853 120) 127),(R Z7808 u104 104),(R u127 (R u120 Z2853 120) 127),(R u127 (R u120 Z2853 120) 127)⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z4267 u26 26) u90 90),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R Z1282 u90 90),(R (R Z5345 u26 26) u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2254,(R Z6674 u104 104),Z2254,Z2254⟩,(R (R Z3093 u28 28) u64 64)⟩,⟨⟨Z695,Z4716,Z695,Z695⟩,⟨Z1585,Z5492,Z1585,Z1585⟩,⟨(R u127 Z2437 127),Z7059,(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3449⟩,⟨⟨(R u65 Z853 65),Z5036,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u102 Z1756 102),Z5694,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2638,Z7499,Z2638,Z2638⟩,Z3647⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34905 ok34905)
