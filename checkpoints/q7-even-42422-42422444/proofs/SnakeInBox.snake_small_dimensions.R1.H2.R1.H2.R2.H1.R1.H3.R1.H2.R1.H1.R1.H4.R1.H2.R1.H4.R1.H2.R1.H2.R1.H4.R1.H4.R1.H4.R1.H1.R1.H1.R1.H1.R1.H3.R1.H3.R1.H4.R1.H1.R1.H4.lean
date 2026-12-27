import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1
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
private def s25788 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 131950455947304) (lf 155653) (lf 155653)) (node (lf 56628540153895) (lf 1026937269984591912) (lf 56628540153895) (lf 56628540153895)) (node (lf 114912724082885) (lf 9150593972437638709312) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129856929839) (lf 7674737335355692335136) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 81000833945388945089052676) (lf 963870384875814966) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12819243183) (lf 8855301941074556616748) (lf 12819243183) (lf 12819243183)) (node (lf 119311307415701) (lf 8855446081551400173658) (lf 119311307415701) (lf 119311307415701)) (node (lf 136905708208312) (lf 7969903274725300846660) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 10182981046450943836164) (lf 1117019160754192486) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12819194011) (lf 1116992771199516724) (lf 12819194011) (lf 12819194011)) (node (lf 122060489244826) (lf 6125039683181291503624) (lf 122060489244826) (lf 122060489244826)) (lf 3211559)) (node (node (lf 86321998758028) (lf 8486484144393913319452) (lf 86321998758028) (lf 86321998758028)) (node (lf 117111747289283) (lf 1144046255204073524) (lf 117111747289283) (lf 117111747289283)) (node (lf 6912794663) (lf 7453178237092054122508) (lf 6912794663) (lf 6912794663)) (lf 3506539))) (node (node (node (lf 1335435) (lf 963864884028997643) (lf 1335435) (lf 1335435)) (node (lf 3288670247) (lf 1035951066443415592) (lf 3288670247) (lf 3288670247)) (node (lf 6375989323) (lf 9150539935839179931724) (lf 6375989323) (lf 6375989323)) (node (lf 1144045712696983726) (lf 7674638259462424887334) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 647215) (lf 981896878281670732) (lf 647215) (lf 647215)) (node (lf 132503030849709) (lf 8412670155297269645356) (lf 132503030849709) (lf 132503030849709)) (node (lf 122610110881991) (lf 9150639028225121796196) (lf 122610110881991) (lf 122610110881991)) (lf 3162371)) (node (node (lf 14429905047) (lf 1008892084880736284) (lf 14429905047) (lf 14429905047)) (node (lf 69823216672799) (lf 1008918473160097844) (lf 69823216672799) (lf 69823216672799)) (node (lf 123710025162911) (lf 7674584199774221926408) (lf 123710025162911) (lf 123710025162911)) (lf 3350935)) (node (node (lf 12819095707) (lf 954857684640038952) (lf 12819095707) (lf 12819095707)) (node (lf 98531217821735768159698950) (lf 8412679167994082541622) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8121016421) (lf 8191264172823892541452) (lf 8121016421) (lf 8121016421)) (lf 3424633))) (node (node (node (lf 10000343173) (lf 1116987274648551468) (lf 10000343173) (lf 10000343173)) (node (lf 26941055131685) (lf 864785690750517292) (lf 26941055131685) (lf 26941055131685)) (node (lf 132506252353681) (lf 8043744303011894837332) (lf 132506252353681) (lf 132506252353681)) (node (lf 2023651) (lf 7969876238833885413418) (lf 2023651) (lf 2023651))) (node (node (lf 5435957261) (lf 1008923973335646294) (lf 5435957261) (lf 5435957261)) (node (lf 3691405331) (lf 8634058105779951190060) (lf 3691405331) (lf 3691405331)) (node (lf 1777753) (lf 6272523563778688778248) (lf 1777753) (lf 1777753)) (lf 3293449)) (node (node (lf 14564139169) (lf 8633850931400998748188) (lf 14564139169) (lf 14564139169)) (node (lf 1581121) (lf 981902372551442484) (lf 1581121) (lf 1581121)) (node (lf 1585320401457315872) (lf 7305703361494888349704) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3375445)) (node (node (lf 12953329821) (lf 125351036878888) (lf 12953329821) (lf 12953329821)) (node (lf 5973352517) (lf 9372026953419035902006) (lf 5973352517) (lf 5973352517)) (node (lf 8121098281) (lf 8191246162823429537812) (lf 8121098281) (lf 8121098281)) (lf 123154362793995))) (node (node (node (lf 1368199) (lf 119852807651339) (lf 1368199) (lf 1368199)) (node (lf 11879686285) (lf 8043600165833586163756) (lf 11879686285) (lf 11879686285)) (node (lf 14698602707) (lf 8855473099850629562452) (lf 14698602707) (lf 14698602707)) (node (lf 7986667575) (lf 936857586492899398) (lf 7986667575) (lf 7986667575))) (node (node (lf 1543675923) (lf 1080987064931844192) (lf 1543675923) (lf 1543675923)) (node (lf 101717107859607) (lf 8855473077860397006892) (lf 101717107859607) (lf 101717107859607)) (node (lf 16711885015) (lf 7305577260705321746440) (lf 16711885015) (lf 16711885015)) (lf 3162391)) (node (node (lf 14698143899) (lf 7896026204447548293148) (lf 14698143899) (lf 14698143899)) (node (lf 15235326147) (lf 1053965465221333044) (lf 15235326147) (lf 15235326147)) (node (lf 7181492323) (lf 7453376393276635529224) (lf 7181492323) (lf 7181492323)) (lf 3342687)) (node (node (lf 12013854883) (lf 963875879145439272) (lf 12013854883) (lf 12013854883)) (node (lf 129207314768067) (lf 8855392024062220468288) (lf 129207314768067) (lf 129207314768067)) (node (lf 131407411765419) (lf 828753601236353050) (lf 131407411765419) (lf 131407411765419)) (lf 94567328481320)))) (node (node (node (node (lf 286739) (lf 94561490010119) (lf 286739) (lf 286739)) (node (lf 88859811084653856798556166) (lf 1008923970718318632) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 112713566560397) (lf 8855464081656258527296) (lf 112713566560397) (lf 112713566560397)) (node (lf 110621361578709332567638062) (lf 7969741127546529169444) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 95118293049477) (lf 1116992772475125814) (lf 95118293049477) (lf 95118293049477)) (node (lf 16040452267) (lf 7896125292435443646508) (lf 16040452267) (lf 16040452267)) (node (lf 118761551593620) (lf 9371981937213971415130) (lf 118761551593620) (lf 118761551593620)) (node (lf 69826438225983) (lf 8781623064364780814404) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10537312389) (lf 1117021359777448042) (lf 10537312389) (lf 10537312389)) (node (lf 12752076954) (lf 963875879145439284) (lf 12752076954) (lf 12752076954)) (node (lf 53332690034775) (lf 7010483398720960593928) (lf 53332690034775) (lf 53332690034775)) (lf 3195179)) (node (node (lf 2214846487) (lf 8486529180390187106332) (lf 2214846487) (lf 2214846487)) (node (lf 125908377182341) (lf 7896071254737473241142) (lf 125908377182341) (lf 125908377182341)) (node (lf 127008828350631) (lf 828752500785184780) (lf 127008828350631) (lf 127008828350631)) (lf 3309935))) (node (node (node (lf 1597603) (lf 981879286095626284) (lf 1597603) (lf 1597603)) (node (lf 2751766537) (lf 1053967664244621352) (lf 2751766537) (lf 2751766537)) (node (lf 1712209) (lf 8412697194487219961932) (lf 1712209) (lf 1712209)) (node (lf 1657386792661942320) (lf 909828290939273254) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1302673) (lf 1035940071326973963) (lf 1302673) (lf 1302673)) (node (lf 132503030833297) (lf 9150539918246993887276) (lf 132503030833297) (lf 132503030833297)) (node (lf 119311441649815) (lf 9150639029324633423974) (lf 119311441649815) (lf 119311441649815)) (lf 3285391)) (node (node (lf 14563860629) (lf 1116978477548240924) (lf 14563860629) (lf 14563860629)) (node (lf 12953575607) (lf 1080976068271767604) (lf 12953575607) (lf 12953575607)) (node (lf 140202699612319) (lf 7231871349203642138632) (lf 140202699612319) (lf 140202699612319)) (lf 3293511)) (node (node (lf 14966841503) (lf 1026915279751708712) (lf 14966841503) (lf 14966841503)) (node (lf 126458200121478) (lf 8265123229802647207990) (lf 126458200121478) (lf 126458200121478)) (node (lf 925799) (lf 6493992585651732906004) (lf 925799) (lf 925799)) (lf 3187075))) (node (node (node (lf 11074117765) (lf 1144008871808172043) (lf 11074117765) (lf 11074117765)) (node (lf 24741897609229) (lf 981879282806980652) (lf 24741897609229) (lf 24741897609229)) (node (lf 1080987069898653840) (lf 9150548947436481200212) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 1859763) (lf 7969930282029413957674) (lf 1859763) (lf 1859763))) (node (node (lf 5436088337) (lf 1053959967663112203) (lf 5436088337) (lf 5436088337)) (node (lf 12282388627) (lf 8412724198492798189612) (lf 12282388627) (lf 12282388627)) (node (lf 6510288983) (lf 7305541231908302716936) (lf 6510288983) (lf 6510288983)) (lf 3260685)) (node (node (lf 972878685320429716) (lf 864776894657495068) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 106115288670369) (lf 1080981565829988404) (lf 106115288670369) (lf 106115288670369)) (node (lf 123710025179297) (lf 891813890416492552) (lf 123710025179297) (lf 123710025179297)) (lf 3490133)) (node (node (lf 123708011454621) (lf 136347495333928) (lf 123708011454621) (lf 123708011454621)) (node (lf 5973254153) (lf 8043699256020504772672) (lf 5973254153) (lf 5973254153)) (node (lf 61030076801099) (lf 7305658333195195957270) (lf 61030076801099) (lf 61030076801099)) (lf 774704907143184412))) (node (node (node (lf 106507) (lf 126452897726516) (lf 106507) (lf 106507)) (node (lf 3288719403) (lf 8633895976193365557292) (lf 3288719403) (lf 3288719403)) (node (lf 14698569875) (lf 8412697199984778100822) (lf 14698569875) (lf 14698569875)) (node (lf 16712130743) (lf 936859785516154954) (lf 16712130743) (lf 16712130743))) (node (node (lf 10134659219) (lf 1035953265466703883) (lf 10134659219) (lf 10134659219)) (node (lf 135801968320663) (lf 9371999926323713490988) (lf 135801968320663) (lf 135801968320663)) (node (lf 16711950553) (lf 8191020976244990836744) (lf 16711950553) (lf 16711950553)) (lf 3293463)) (node (node (lf 18143888236565) (lf 8043645193033766928412) (lf 18143888236565) (lf 18143888236565)) (node (lf 14161633475) (lf 1035953265466703924) (lf 14161633475) (lf 14161633475)) (node (lf 15369789603) (lf 8781541966586139164680) (lf 15369789603) (lf 15369789603)) (lf 3473761)) (node (node (lf 8338730055520019054755) (lf 1035933474257109032) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8634058123378647646346) (lf 8265105220901695832128) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1925325) (lf 7305649331493499338784) (lf 1925325) (lf 1925325)) (lf 105562176487464)))) (node (node (node (node (lf 1138821) (lf 819749693805658123) (lf 1138821) (lf 1138821)) (node (lf 1035923583015338118) (lf 1117010363385823272) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14027432077) (lf 8855473088855513284672) (lf 14027432077) (lf 14027432077)) (node (lf 132507192058031) (lf 882806693040783396) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 7526974222789667537028) (lf 1026926274868150283) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1450033) (lf 8486421102795223040044) (lf 1450033) (lf 1450033)) (node (lf 48934106488855) (lf 9150612004428334268512) (lf 48934106488855) (lf 48934106488855)) (node (lf 1720444884026638398) (lf 8191327255104513048646) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 954848892909928580) (lf 1144050654123114616) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 532525) (lf 1035933474257109044) (lf 532525) (lf 532525)) (node (lf 69825498701855) (lf 7674566185375712411656) (lf 69825498701855) (lf 69825498701855)) (lf 3309873)) (node (node (lf 6375596059) (lf 8634112140179386712092) (lf 6375596059) (lf 6375596059)) (node (lf 1026937276495052932) (lf 9150449851752004452406) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 135805189808295) (lf 7453250294686092181516) (lf 135805189808295) (lf 135805189808295)) (lf 3506545))) (node (node (node (lf 2483101701) (lf 1026915279751708683) (lf 2483101701) (lf 2483101701)) (node (lf 11745468587) (lf 1080990361923141672) (lf 11745468587) (lf 11745468587)) (node (lf 7583965261) (lf 8486511192379956658252) (lf 7583965261) (lf 7583965261)) (node (lf 16174948529) (lf 1071957877524906022) (lf 16174948529) (lf 16174948529))) (node (node (lf 1302663) (lf 963886877550231636) (lf 1302663) (lf 1302663)) (node (lf 1080961229026328720) (lf 8412679162496524402732) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 122609976533143) (lf 9150666053121420951658) (lf 122609976533143) (lf 122609976533143)) (lf 3482023)) (node (node (lf 14564139159) (lf 7084324429206577840156) (lf 14564139159) (lf 14564139159)) (node (lf 140200686117047) (lf 981901273039798324) (lf 140200686117047) (lf 140200686117047)) (node (lf 1144037465621479582) (lf 7969741112153366380552) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3342667)) (node (node (lf 10625612834976808796176) (lf 1116987273641295912) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 581701) (lf 8855446061760190873654) (lf 581701) (lf 581701)) (node (lf 843817) (lf 828759098391920660) (lf 843817) (lf 843817)) (lf 3383707))) (node (node (node (lf 13221798021) (lf 105557411659787) (lf 13221798021) (lf 13221798021)) (node (lf 3020201997) (lf 1053936877918650412) (lf 3020201997) (lf 3020201997)) (node (lf 6107603027) (lf 9150566961834990714964) (lf 6107603027) (lf 6107603027)) (node (lf 8523817079) (lf 7674737344151785357360) (lf 8523817079) (lf 8523817079))) (node (node (lf 11879456909) (lf 1026940568519524363) (lf 11879456909) (lf 11879456909)) (node (lf 3557072917) (lf 9150593961442522431532) (lf 3557072917) (lf 3557072917)) (node (lf 66526963769429) (lf 5534689829625983565832) (lf 66526963769429) (lf 66526963769429)) (lf 3244303)) (node (node (lf 1269787) (lf 981870486713958428) (lf 1269787) (lf 1269787)) (node (lf 106115624206496) (lf 1026940568519524404) (lf 106115624206496) (lf 106115624206496)) (node (lf 123709958062240) (lf 7231979435594699227144) (lf 123709958062240) (lf 123709958062240)) (lf 3359067)) (node (node (lf 1335331) (lf 1008906378532012072) (lf 1335331) (lf 1335331)) (node (lf 663561) (lf 8855355995265201438784) (lf 663561) (lf 663561)) (node (lf 1630363545429098538) (lf 999900282413105174) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 1035913685262712860))) (node (node (node (lf 1155211) (lf 131948911951883) (lf 1155211) (lf 1155211)) (node (lf 3154468903) (lf 7527136367765052981292) (lf 3154468903) (lf 3154468903)) (node (lf 46734814781461) (lf 9150593984532266614870) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577781975) (lf 999917876880851032) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161207443) (lf 1117018059967332363) (lf 14161207443) (lf 14161207443)) (node (lf 9076653868811560468630) (lf 918834384642424884) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1558297154224275530) (lf 7305586267904576503816) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3244315)) (node (node (lf 2214830101) (lf 9150449837458353291292) (lf 2214830101) (lf 2214830101)) (node (lf 5167947843) (lf 1144039658134208564) (lf 5167947843) (lf 5167947843)) (node (lf 1876069) (lf 8191291192222633558024) (lf 1876069) (lf 1876069)) (lf 3391845)) (node (node (lf 55528894341157) (lf 1144019866924613672) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535388921869) (lf 9150548936441364922432) (lf 44535388921869) (lf 44535388921869)) (node (lf 1974445) (lf 7305703374689027883040) (lf 1974445) (lf 1974445)) (lf 116557292929064)))) (node (node (node (node (lf 1138823) (lf 918828887084204043) (lf 1138823) (lf 1138823)) (node (lf 26940786663461) (lf 1080983764853276712) (lf 26940786663461) (lf 26940786663461)) (node (lf 5436465223) (lf 9150666030031676768320) (lf 5436465223) (lf 5436465223)) (node (lf 1144046262788374758) (lf 8191264186018032074788) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 253969) (lf 1116998270033264704) (lf 253969) (lf 253969)) (node (lf 62126769446953) (lf 9371864818334892130348) (lf 62126769446953) (lf 62126769446953)) (node (lf 103367511432038939215151174) (lf 9372063005305799114848) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140204243271870) (lf 8781623070961850581072) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 10256777031044682629126) (lf 864776894657396764) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 368669) (lf 1144019866924613684) (lf 368669) (lf 368669)) (node (lf 123710025195735) (lf 6272631650169745866760) (lf 123710025195735) (lf 123710025195735)) (lf 3522871)) (node (node (lf 10805829787) (lf 94561490010152) (lf 10805829787) (lf 10805829787)) (node (lf 5302181955) (lf 8855392018564662329398) (lf 5302181955) (lf 5302181955)) (node (lf 1108012517094375590) (lf 936849886958714892) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3506547))) (node (node (node (lf 2483200005) (lf 1053936877918584839) (lf 2483200005) (lf 2483200005)) (node (lf 15772016811) (lf 1117021358502264872) (lf 15772016811) (lf 15772016811)) (node (lf 101553901350691461298487312) (lf 9150639015030982262860) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 811091) (lf 8191327237512327004198) (lf 811091) (lf 811091))) (node (node (lf 1187857) (lf 1053958868151468043) (lf 1187857) (lf 1187857)) (node (lf 1466419) (lf 9371909854331165917228) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061571222) (lf 5682227753418909384712) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3178761)) (node (node (lf 14563844233) (lf 8043555121041219354652) (lf 14563844233) (lf 14563844233)) (node (lf 17114325175) (lf 1053958868151468084) (lf 17114325175) (lf 17114325175)) (node (lf 53332690018337) (lf 7305676339897124077576) (lf 53332690018337) (lf 53332690018337)) (lf 3457357)) (node (node (lf 106113677910173) (lf 116553870114856) (lf 106113677910173) (lf 106113677910173)) (node (lf 5436399625) (lf 8855473083357955145782) (lf 5436399625) (lf 5436399625)) (node (lf 991333) (lf 7305793440084505690132) (lf 991333) (lf 991333)) (lf 3506559))) (node (node (node (lf 319495) (lf 116557561364532) (lf 319495) (lf 319495)) (node (lf 95119232770189) (lf 7084369473998944649260) (lf 95119232770189) (lf 95119232770189)) (node (lf 14430150867) (lf 9150593983432754987092) (lf 14430150867) (lf 14430150867)) (node (lf 8523800663) (lf 909834889216999492) (lf 8523800663) (lf 8523800663))) (node (node (lf 14026940553) (lf 1026943869403299936) (lf 14026940553) (lf 14026940553)) (node (lf 34638307581975) (lf 8855464070661142249516) (lf 34638307581975) (lf 34638307581975)) (node (lf 136903762043093) (lf 6124985639985762959368) (lf 136903762043093) (lf 136903762043093)) (lf 3178773)) (node (node (lf 10671595675) (lf 1053928081825628188) (lf 10671595675) (lf 10671595675)) (node (lf 5033746499) (lf 1117012562409111604) (lf 5033746499) (lf 5033746499)) (node (lf 6913040483) (lf 7453367386077380771848) (lf 6913040483) (lf 6913040483)) (lf 3490139)) (node (node (lf 3422904355) (lf 1116992771199516712) (lf 3422904355) (lf 3422904355)) (node (lf 58829979623499) (lf 8043735284817523802176) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040943819) (lf 7969930271034297679894) (lf 16040943819) (lf 16040943819)) (lf 1116978478555529244))) (node (node (node (lf 1155085) (lf 136348770959412) (lf 1155085) (lf 1155085)) (node (lf 7449468967) (lf 8265006130714777223212) (lf 7449468967) (lf 7449468967)) (node (lf 1531270608053633044) (lf 9150639020528540401750) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 206716307161176) (lf 7969930293024530235454) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1220629) (lf 1053968765970890854) (lf 1220629) (lf 1220629)) (node (lf 16711688377) (lf 1008906378532012084) (lf 16711688377) (lf 16711688377)) (node (lf 122610245066907) (lf 6125012661583527231496) (lf 122610245066907) (lf 122610245066907)) (lf 3211553)) (node (node (lf 88521223348365) (lf 9150539909450900865052) (lf 88521223348365) (lf 88521223348365)) (node (lf 6778626117) (lf 1080992560946430004) (lf 6778626117) (lf 6778626117)) (node (lf 125909249589412) (lf 7305586270103599759372) (lf 125909249589412) (lf 125909249589412)) (lf 3359083)) (node (node (lf 125355399856260) (lf 1080976068271767592) (lf 125355399856260) (lf 125355399856260)) (node (lf 12248998395249496195084) (lf 8855419045659984740416) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1080992568731861164) (lf 999900283084193824) (lf 1080992568731861164) (lf 1080992568731861164)) (lf 125351036780555))))) (node (node (node (node (node (lf 286725) (lf 131950724382760) (lf 286725) (lf 286725)) (node (lf 30239724199971) (lf 1080980466318344232) (lf 30239724199971) (lf 30239724199971)) (node (lf 14027432139) (lf 9371954901322555981888) (lf 14027432139) (lf 14027432139)) (node (lf 69826572574823) (lf 6494001601647080685604) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 81000834017446539126980612) (lf 1008906381149601846) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16040468655) (lf 9150449846254446313516) (lf 16040468655) (lf 16040468655)) (node (lf 118761551708356) (lf 8486529214475047567450) (lf 118761551708356) (lf 118761551708356)) (node (lf 136905708208312) (lf 7969930296323065118788) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 10537312403) (lf 1144040758250029158) (lf 10537312403) (lf 10537312403)) (node (lf 12013887643) (lf 1144014369366392884) (lf 12013887643) (lf 12013887643)) (node (lf 122060489179290) (lf 6272613635771236352008) (lf 122060489179290) (lf 122060489179290)) (lf 3227943)) (node (node (lf 87971467526284) (lf 9150566931048665137180) (lf 87971467526284) (lf 87971467526284)) (node (lf 125908377182403) (lf 1144050653250650164) (lf 125908377182403) (lf 125908377182403)) (node (lf 61029808136231) (lf 6125039685380314759180) (lf 61029808136231) (lf 61029808136231)) (lf 3539307))) (node (node (node (lf 1597579) (lf 981879282806915079) (lf 1597579) (lf 1597579)) (node (lf 2751782921) (lf 1080987063388209192) (lf 2751782921) (lf 2751782921)) (node (lf 7449731147) (lf 8043744298613848326220) (lf 7449731147) (lf 7449731147)) (node (lf 1974385) (lf 855785095410728998) (lf 1974385) (lf 1974385))) (node (node (lf 81605370723245044590002182) (lf 1026932874287022156) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 132504104607919) (lf 8486457131592242069548) (lf 132504104607919) (lf 132504104607919)) (node (lf 135804653084887) (lf 9150666049822886068324) (lf 135804653084887) (lf 135804653084887)) (lf 3195139)) (node (node (lf 7896026205551422750854) (lf 1026906483658653724) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11732417495893667069982) (lf 1026932871938015284) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 140202833862815) (lf 6272640657369000624136) (lf 140202833862815) (lf 140202833862815)) (lf 3547567)) (node (node (lf 14966579355) (lf 963864884028997672) (lf 14966579355) (lf 14966579355)) (node (lf 127008023044291) (lf 8634040096878999814198) (lf 127008023044291) (lf 127008023044291)) (node (lf 843877) (lf 6125012668180596998164) (lf 843877) (lf 843877)) (lf 3449251))) (node (node (node (lf 11074084997) (lf 1116987273641295883) (lf 11074084997) (lf 11074084997)) (node (lf 3288703019) (lf 918828887084269612) (lf 3288703019) (lf 3288703019)) (node (lf 131956429430988) (lf 8265105231896812109908) (lf 131956429430988) (lf 131956429430988)) (node (lf 2023635) (lf 7674737340853250474026) (lf 2023635) (lf 2023635))) (node (node (lf 2214731785) (lf 1026938371845161046) (lf 2214731785) (lf 2214731785)) (node (lf 11289650596080848748562) (lf 8855419034664868462636) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 53332287348821) (lf 6493884492663606050824) (lf 53332287348821) (lf 53332287348821)) (lf 3178765)) (node (node (lf 14564139145) (lf 8855211860285916020764) (lf 14564139145) (lf 14564139145)) (node (lf 4362592289) (lf 1008923970718318644) (lf 4362592289) (lf 4362592289)) (node (lf 1585320401457250336) (lf 7453277314084833198088) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3391829)) (node (node (lf 15100813469) (lf 126450682724392) (lf 15100813469) (lf 15100813469)) (node (lf 663621) (lf 9372062982216054931510) (lf 663621) (lf 663621)) (node (lf 925737) (lf 7969930269934786052116) (lf 925737) (lf 925737)) (lf 131950455947275))) (node (node (node (lf 1630343) (lf 123154362794036) (lf 1630343) (lf 1630343)) (node (lf 11611185293) (lf 8264961094718503436332) (lf 11611185293) (lf 11611185293)) (node (lf 14430134467) (lf 9150639019429028773972) (lf 14430134467) (lf 14430134467)) (node (lf 17114800375) (lf 972886383511928902) (lf 17114800375) (lf 17114800375))) (node (node (lf 1812111379) (lf 1117015861950873696) (lf 1812111379) (lf 1812111379)) (node (lf 105015642841255) (lf 9150620983040286703660) (lf 105015642841255) (lf 105015642841255)) (node (lf 136904298930389) (lf 7453151213295266594824) (lf 136904298930389) (lf 136904298930389)) (lf 3211543)) (node (node (lf 14698111123) (lf 8043600157037493141532) (lf 14698111123) (lf 14698111123)) (node (lf 13624729795) (lf 1080987063388209204) (lf 13624729795) (lf 13624729795)) (node (lf 7181459491) (lf 7674737322161552801800) (lf 7181459491) (lf 7181459491)) (lf 3375457)) (node (node (lf 15235080355) (lf 981890277923356712) (lf 15235080355) (lf 15235080355)) (node (lf 981896882577490058) (lf 9150539929242110165056) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1071985919098699946) (lf 7674611231267590848538) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3489988619)))) (node (node (node (node (lf 548899) (lf 94567060111404) (lf 548899) (lf 548899)) (node (lf 127005875298467) (lf 1026938369496236072) (lf 127005875298467) (lf 127005875298467)) (node (lf 13758980237) (lf 9150611986836148224064) (lf 13758980237) (lf 13758980237)) (node (lf 110621361578709332299202606) (lf 7453250307880231714852) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 112710479093893) (lf 1144014369970962486) (lf 112710479093893) (lf 112710479093893)) (node (lf 12819226791) (lf 8043699245025388494892) (lf 12819226791) (lf 12819226791)) (node (lf 1761367) (lf 9150639022727563657306) (lf 1761367) (lf 1761367)) (node (lf 1720444884563640414) (lf 7969930297422576746566) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 14295474325) (lf 1144042956669141003) (lf 14295474325) (lf 14295474325)) (node (lf 11946770586) (lf 981890277923356724) (lf 11946770586) (lf 11946770586)) (node (lf 69825498701915) (lf 7231844327605877866504) (lf 69825498701915) (lf 69825498701915)) (lf 3244331)) (node (node (lf 6375612447) (lf 8634103132980131954716) (lf 6375612447) (lf 6375612447)) (node (lf 1026937276964839618) (lf 8043645207327418089526) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 135805726941383) (lf 7453223273088327909388) (lf 135805726941383) (lf 135805726941383)) (lf 3342703))) (node (node (node (lf 7158066364012550996100) (lf 1008900883591462956) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3288670217) (lf 1080989262411497512) (lf 3288670217) (lf 3288670217)) (node (lf 6510223439) (lf 8486484170782192386124) (lf 6510223439) (lf 6510223439)) (node (lf 16175194321) (lf 936849888703545382) (lf 16175194321) (lf 16175194321))) (node (node (lf 1433745) (lf 1080976069815566412) (lf 1433745) (lf 1433745)) (node (lf 132504104607889) (lf 9371900847131911159852) (lf 132504104607889) (lf 132504104607889)) (node (lf 122609976631495) (lf 9150666050922397696102) (lf 122609976631495) (lf 122609976631495)) (lf 3318163)) (node (node (lf 10805764233) (lf 1144000075715117084) (lf 10805764233) (lf 10805764233)) (node (lf 12953575599) (lf 1117004865827602484) (lf 12953575599) (lf 12953575599)) (node (lf 140202699579551) (lf 7305658325498614562824) (lf 140202699579551) (lf 140202699579551)) (lf 3342663)) (node (node (lf 8191210140627843104918) (lf 1035922479140667432) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1035945575395639430) (lf 8412697182392592056374) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7584145449) (lf 828752501322055700) (lf 7584145449) (lf 7584145449)) (lf 3219847))) (node (node (node (lf 13221601413) (lf 1144008872681259052) (lf 13221601413) (lf 13221601413)) (node (lf 3020251149) (lf 1008900880973856812) (lf 3020251149) (lf 3020251149)) (node (lf 131956429430928) (lf 8412697198885266473044) (lf 131956429430928) (lf 131956429430928)) (node (lf 1728691) (lf 936849889374634032) (lf 1728691) (lf 1728691))) (node (node (lf 5436219409) (lf 1117010364392734806) (lf 5436219409) (lf 5436219409)) (node (lf 1466531) (lf 8486511174787770613804) (lf 1466531) (lf 1466531)) (node (lf 66526963769431) (lf 7674476113383164837896) (lf 66526963769431) (lf 66526963769431)) (lf 3293453)) (node (node (lf 972878684649324680) (lf 918820090991247388) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 869299194036617376) (lf 1117010363385823284) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 123710025113761) (lf 936849886690279432) (lf 123710025113761) (lf 123710025113761)) (lf 3359063)) (node (node (lf 12953329809) (lf 139646432870440) (lf 12953329809) (lf 12953329809)) (node (lf 565257) (lf 8265060184905422045248) (lf 565257) (lf 565257)) (node (lf 61030076604459) (lf 8191102048734865047574) (lf 61030076604459) (lf 61030076604459)) (lf 85771235524636))) (node (node (node (lf 221195) (lf 126450682724363) (lf 221195) (lf 221195)) (node (lf 3288719399) (lf 8855256905078282829868) (lf 3288719399) (lf 3288719399)) (node (lf 8043744303020015894674) (lf 9150566962934502342742) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 17114783975) (lf 972891881070067792) (lf 17114783975) (lf 17114783975))) (node (node (lf 10403094675) (lf 1035953267949748324) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651925158) (lf 9150666019036560490540) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1117015867454570708) (lf 8781316786604770230280) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3326231)) (node (node (lf 18143888236557) (lf 8412580074508629049372) (lf 18143888236557) (lf 18143888236557)) (node (lf 15235375299) (lf 1053967664244621364) (lf 15235375299) (lf 15235375299)) (node (lf 15772475619) (lf 7674755336560062316552) (lf 15772475619) (lf 15772475619)) (lf 3490145)) (node (node (lf 29140078370853) (lf 1053947873035026472) (lf 29140078370853) (lf 29140078370853)) (node (lf 1053962173196812426) (lf 8412679173491640680512) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1925293) (lf 828753601639006240) (lf 1925293) (lf 1925293)) (lf 105562444922920)))) (node (node (node (node (lf 1204357) (lf 864785695515344940) (lf 1204357) (lf 1204357)) (node (lf 1035927981061849222) (lf 1008926169741606952) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13758931085) (lf 8855491103254022799424) (lf 13758931085) (lf 13758931085)) (node (lf 140203907735727) (lf 936849888569327652) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 7527046280383705464964) (lf 1035933476472012864) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 35737416605737) (lf 8633995055385167888428) (lf 35737416605737) (lf 35737416605737)) (node (lf 47834326425623) (lf 8855473106447699329120) (lf 47834326425623) (lf 47834326425623)) (node (lf 140204310257855) (lf 7969930299621600002122) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1237015) (lf 774704900767809564) (lf 1237015) (lf 1237015)) (node (lf 532509) (lf 1053947873035026484) (lf 532509) (lf 532509)) (node (lf 69825364451415) (lf 8191075019440519381000) (lf 69825364451415) (lf 69825364451415)) (lf 3277107)) (node (node (lf 4228112407) (lf 8855473069064303984668) (lf 4228112407) (lf 4228112407)) (node (lf 8412670172895966150788) (lf 8265060179407863906358) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1108016365720846534) (lf 828759097855049740) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3359091))) (node (node (node (lf 1409392645) (lf 1026915282369413164) (lf 1409392645) (lf 1409392645)) (node (lf 11611234467) (lf 1117019159478976552) (lf 11611234467) (lf 11611234467)) (node (lf 62128917192781) (lf 9150593979034708475980) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507124760752) (lf 7674737338654227218470) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 1433735) (lf 1008922873824018516) (lf 1433735) (lf 1433735)) (node (lf 8855301943827497320592) (lf 8634040091381441675308) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 135804653068439) (lf 9372063010803357253738) (lf 135804653068439) (lf 135804653068439)) (lf 3514795)) (node (node (lf 12416458901) (lf 7527046286976412385308) (lf 12416458901) (lf 12416458901)) (node (lf 140200686117039) (lf 1008922871206674484) (lf 140200686117039) (lf 140200686117039)) (node (lf 1144037465621446814) (lf 8191102041038283653128) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 3375437)) (node (node (lf 10625756950164884652048) (lf 1144008871808172072) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 4765294601) (lf 8486529194683838267446) (lf 4765294601) (lf 4765294601)) (node (lf 8121098341) (lf 891813891221798932) (lf 8121098341) (lf 8121098341)) (lf 3408255))) (node (node (node (lf 1105927) (lf 112155286732811) (lf 1105927) (lf 1105927)) (node (lf 11068262641749675245580) (lf 1080958476085526572) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 5704933395) (lf 8412724220483030745172) (lf 5704933395) (lf 5704933395)) (node (lf 8121147479) (lf 936853188446388286) (lf 8121147479) (lf 8121147479))) (node (node (lf 14026940557) (lf 1053962166686400523) (lf 14026940557) (lf 14026940557)) (node (lf 1387137825643986964) (lf 9371954890327439704108) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 8120901717) (lf 5682263782215928414216) (lf 8120901717) (lf 8120901717)) (lf 3260687)) (node (node (lf 10404098780955983101962) (lf 1008892084880834588) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 106115221553312) (lf 1035947767908483124) (lf 106115221553312) (lf 106115221553312)) (node (lf 123709957996704) (lf 7305766411889671651336) (lf 123709957996704) (lf 123709957996704)) (lf 3391835)) (node (node (lf 2617548835) (lf 1026920777309929512) (lf 2617548835) (lf 2617548835)) (node (lf 729097) (lf 9150503900445091135552) (lf 729097) (lf 729097)) (node (lf 1630363545428901930) (lf 7305793441184017317910) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 1035913685531148316))) (node (node (node (lf 1269899) (lf 136347495333895) (lf 1269899) (lf 1269899)) (node (lf 4228243499) (lf 7822284272944942678060) (lf 4228243499) (lf 4228243499)) (node (lf 48933972254741) (lf 8486529212276024311894) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577781943) (lf 7969876249829001691198) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013756563) (lf 1117018061242564708) (lf 12013756563) (lf 12013756563)) (node (lf 12953526455) (lf 954863182198259764) (lf 12953526455) (lf 12953526455)) (node (lf 1558297154224275482) (lf 7674521149379438624776) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3277083)) (node (node (lf 1946329101) (lf 9371810766343270563868) (lf 1946329101) (lf 1946329101)) (node (lf 5704818755) (lf 1053968763756265524) (lf 5704818755) (lf 5704818755)) (node (lf 6778560549) (lf 8191327221019652587528) (lf 6778560549) (lf 6778560549)) (lf 3424613)) (node (node (lf 55528894275589) (lf 954875276826345512) (lf 55528894275589) (lf 55528894275589)) (node (lf 42336231399437) (lf 9371909865326282195008) (lf 42336231399437) (lf 42336231399437)) (node (lf 1876173) (lf 882806692772347936) (lf 1876173) (lf 1876173)) (lf 117656804573224)))) (node (node (node (node (lf 1204359) (lf 918828891312324652) (lf 1204359) (lf 1204359)) (node (lf 22542605918217) (lf 1117012562409111592) (lf 22542605918217) (lf 22542605918217)) (node (lf 6376005711) (lf 9372026958916594040896) (lf 6376005711) (lf 6376005711)) (node (lf 1080995317913796782) (lf 828755801064947750) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 385041) (lf 1144019867529101376) (lf 385041) (lf 385041)) (node (lf 91880723694654925561987088) (lf 7896161321232462676012) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 103367511432038939215151126) (lf 8855473108646722584676) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140204243140798) (lf 8781650092559614853200) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 12282159251) (lf 954848888546983964) (lf 12282159251) (lf 12282159251)) (node (lf 1564735) (lf 954875276826345524) (lf 1564735) (lf 1564735)) (node (lf 140202833862875) (lf 6493992579054663139336) (lf 140202833862875) (lf 140202833862875)) (lf 3244351)) (node (node (lf 12819112095) (lf 819749693805658152) (lf 12819112095) (lf 12819112095)) (node (lf 5839052867) (lf 9150539923744552026166) (lf 5839052867) (lf 5839052867)) (node (lf 1108016365720617126) (lf 999900281742016524) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3252619))) (node (node (node (lf 4630683653) (lf 1053936879865249836) (lf 4630683653) (lf 4630683653)) (node (lf 15771984035) (lf 1117024657037197352) (lf 15771984035) (lf 15771984035)) (node (lf 132506252353741) (lf 9150666036628746534988) (lf 132506252353741) (lf 132506252353741)) (node (lf 811059) (lf 7305703380186586021930) (lf 811059) (lf 811059))) (node (node (lf 1140957193) (lf 1080980466318344203) (lf 1140957193) (lf 1140957193)) (node (lf 3691421747) (lf 8265123224305089069100) (lf 3691421747) (lf 3691421747)) (node (lf 9076770979996205891734) (lf 5903588682303826657288) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3211529)) (node (node (lf 14564139157) (lf 8264916049926136627228) (lf 14564139157) (lf 14564139157)) (node (lf 17114325167) (lf 1080980466318344244) (lf 17114325167) (lf 17114325167)) (node (lf 53332689952801) (lf 7453250292487068925960) (lf 53332689952801) (lf 53332689952801)) (lf 3490125)) (node (node (lf 123705863954589) (lf 117653515960360) (lf 123705863954589) (lf 123705863954589)) (node (lf 729159) (lf 9150639002936354357302) (lf 729159) (lf 729159)) (node (lf 8120999977) (lf 7969876226739257507860) (lf 8120999977) (lf 8120999977)) (lf 85770966892555))) (node (node (node (lf 581639) (lf 117656804573236) (lf 581639) (lf 581639)) (node (lf 11611234469) (lf 7527091331768779194412) (lf 11611234469) (lf 11611234469)) (node (lf 14698586323) (lf 8486529211176512684116) (lf 14698586323) (lf 14698586323)) (node (lf 8523800631) (lf 936856486981271620) (lf 8523800631) (lf 8523800631))) (node (node (lf 11879587985) (lf 1026943867054456843) (lf 11879587985) (lf 11879587985)) (node (lf 11437512784544503578646) (lf 9150611975841031946284) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14564384981) (lf 6493920521460625080328) (lf 14564384981) (lf 14564384981)) (lf 3195157)) (node (node (lf 10537361555) (lf 1080949679992504348) (lf 10537361555) (lf 10537361555)) (node (lf 13356277955) (lf 1144034160575987764) (lf 13356277955) (lf 13356277955)) (node (lf 7181475939) (lf 7674728314962298044424) (lf 7181475939) (lf 7181475939)) (lf 3211615)) (node (node (lf 11208532131) (lf 1144014369366392872) (lf 11208532131) (lf 11208532131)) (node (lf 99739700883462732043010058) (lf 8265096213702441074752) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15772246187) (lf 8191327228716233981974) (lf 15772246187) (lf 15772246187)) (lf 1116978478823964700))) (node (node (node (lf 42334217707533) (lf 139647037456436) (lf 42334217707533) (lf 42334217707533)) (node (lf 7449600047) (lf 8412580083304722071596) (lf 7449600047) (lf 7449600047)) (node (lf 1531272257522401300) (lf 9150666042126304673878) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 136905775325369) (lf 8191327250706466537534) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 46732801122323) (lf 1080990361923141643) (lf 46732801122323) (lf 46732801122323)) (node (lf 136352328261814) (lf 1026920777309929524) (lf 136352328261814) (lf 136352328261814)) (node (lf 122610245001371) (lf 7305604282303086018568) (lf 122610245001371) (lf 122610245001371)) (lf 3244321)) (node (node (lf 720662262378037388) (lf 8265105201110486532124) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 6778691653) (lf 1117021358502264884) (lf 6778691653) (lf 6778691653)) (node (lf 1892455) (lf 6125012663782550487052) (lf 1892455) (lf 1892455)) (lf 3391851)) (node (node (lf 1026915284114751620) (lf 1117004865827602472) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1495239061920104460) (lf 9371927879724791709760) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1957999) (lf 7305766425083811184672) (lf 1957999) (lf 1957999)) (lf 125353654517800))))) (node (node (node (node (node (lf 286731) (lf 136348502523944) (lf 286731) (lf 286731)) (node (lf 56628540137507) (lf 1117009263874179112) (lf 56628540137507) (lf 56628540137507)) (node (lf 114912724082829) (lf 8486529200181396406336) (lf 114912724082829) (lf 114912724082829)) (node (lf 69826438324327) (lf 828753601907441700) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 95118293082253) (lf 1035927978913873974) (lf 95118293082253) (lf 95118293082253)) (node (lf 11745452199) (lf 9371810775139363586092) (lf 11745452199) (lf 11745452199)) (node (lf 118761551708308) (lf 9150612001129799385178) (lf 118761551708308) (lf 118761551708308)) (node (lf 16711876792) (lf 8191291225207982391364) (lf 16711876792) (lf 16711876792))) (node (node (lf 14295408787) (lf 1080992560946429963) (lf 14295408787) (lf 14295408787)) (node (lf 12752142506) (lf 918839882200645684) (lf 12752142506) (lf 12752142506)) (node (lf 120410617757850) (lf 6493974564656153624584) (lf 120410617757850) (lf 120410617757850)) (lf 3309863)) (node (node (lf 1302559) (lf 8486511165991677591580) (lf 1302559) (lf 1302559)) (node (lf 125908377247941) (lf 7527136373262611120182) (lf 125908377247941) (lf 125908377247941)) (node (lf 131407143526599) (lf 7305631306099873546252) (lf 131407143526599) (lf 131407143526599)) (lf 3211631))) (node (node (node (lf 1335443) (lf 981879285827190828) (lf 1335443) (lf 1335443)) (node (lf 26940786647049) (lf 1117015860944044072) (lf 26940786647049) (lf 26940786647049)) (node (lf 6375989319) (lf 9150548943038434689100) (lf 6375989319) (lf 6375989319)) (node (lf 7584211025) (lf 882806693175001126) (lf 7584211025) (lf 7584211025))) (node (node (lf 1187979) (lf 1026932871938015243) (lf 1187979) (lf 1187979)) (node (lf 106114751766673) (lf 8634031084182186917932) (lf 106114751766673) (lf 106114751766673)) (node (lf 122610110881943) (lf 9372026978707803340900) (lf 122610110881943) (lf 122610110881943)) (lf 3227907)) (node (node (lf 10805764245) (lf 1035913683047612444) (lf 10805764245) (lf 10805764245)) (node (lf 11732696719620923834398) (lf 1035940071326974004) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 140202699612375) (lf 6494001586253917896712) (lf 140202699612375) (lf 140202699612375)) (lf 3211591)) (node (node (lf 12819095703) (lf 981879282806915112) (lf 12819095703) (lf 12819095703)) (node (lf 117661100425350) (lf 8855401025763917086774) (lf 117661100425350) (lf 117661100425350)) (node (lf 6913040425) (lf 6125039689778361270292) (lf 6913040425) (lf 6913040425)) (lf 3506553))) (node (node (node (lf 13221568645) (lf 1116987274916986924) (lf 13221568645) (lf 13221568645)) (node (lf 26941055131661) (lf 954857684640104492) (lf 26941055131661) (lf 26941055131661)) (node (lf 123159329734800) (lf 8412679184486756958292) (lf 123159329734800) (lf 123159329734800)) (node (lf 2023603) (lf 7674755355251759988778) (lf 2023603) (lf 2023603))) (node (node (lf 3288473609) (lf 1026938369496236043) (lf 3288473609) (lf 3288473609)) (node (lf 1499315) (lf 9150566939844758159404) (lf 1499315) (lf 1499315)) (node (lf 5973401685) (lf 828739306377019400) (lf 5973401685) (lf 5973401685)) (lf 3195149)) (node (node (lf 828750302433935496) (lf 9150359765465805717532) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 4362477601) (lf 1026938369496236084) (lf 4362477601) (lf 4362477601)) (node (lf 1585320401054597152) (lf 7674638242969750470664) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3424597)) (node (node (lf 106113677893777) (lf 128649974415400) (lf 106113677893777) (lf 106113677893777)) (node (lf 5436383241) (lf 7822338327135587500096) (lf 5436383241) (lf 5436383241)) (node (lf 991273) (lf 7305631311597431685142) (lf 991273) (lf 991273)) (lf 85771235426332))) (node (node (node (lf 9740061023700435124228) (lf 125351036878859) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 792728653582860428) (lf 8412535047308448284716) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14430134419) (lf 9150666041026793046100) (lf 14430134419) (lf 14430134419)) (node (lf 16712130791) (lf 999907981276201030) (lf 16712130791) (lf 16712130791))) (node (node (lf 3422724115) (lf 1117015862219309152) (lf 3422724115) (lf 3422724115)) (node (lf 100617327796375) (lf 8855491092258906521644) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101272277) (lf 7674512142180183867400) (lf 15101272277) (lf 15101272277)) (lf 3227927)) (node (node (lf 8043492070650799079562) (lf 8264961085922410414108) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 14161600707) (lf 1117015860944044084) (lf 14161600707) (lf 14161600707)) (node (lf 15504023779) (lf 7969885227341442498568) (lf 15504023779) (lf 15504023779)) (lf 3408225)) (node (node (lf 12013887651) (lf 1008911876090232872) (lf 12013887651) (lf 12013887651)) (node (lf 1053954476615417994) (lf 9371900858127027437632) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1974507) (lf 7674737332057157451802) (lf 1974507) (lf 1974507)) (lf 9328558120)))) (node (node (node (node (lf 77978150488493595035746308) (lf 94561490010123) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005875364007) (lf 1035945568885194792) (lf 127005875364007) (lf 127005875364007)) (node (lf 14027432133) (lf 9371972915721065496640) (lf 14027432133) (lf 14027432133)) (node (lf 132507192090855) (lf 7305703376888051138596) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 112711552966797) (lf 963875882433953856) (lf 112711552966797) (lf 112711552966797)) (node (lf 16040452263) (lf 8265060173910305767468) (lf 16040452263) (lf 16040452263)) (node (lf 52232775721031) (lf 9150666044325327929434) (lf 52232775721031) (lf 52232775721031)) (node (lf 1720444884563640382) (lf 8191291226307494019142) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 14295408773) (lf 1117024658043895920) (lf 14295408773) (lf 14295408773)) (node (lf 104465551409306) (lf 1008911876090232884) (lf 104465551409306) (lf 104465551409306)) (node (lf 53332690001999) (lf 7305631303900850290696) (lf 53332690001999) (lf 53332690001999)) (lf 3309867)) (node (node (lf 2080595991) (lf 9150611967044938924060) (lf 2080595991) (lf 2080595991)) (node (lf 954875284410613892) (lf 8633941017687197483062) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 135805726941351) (lf 7969732107153134878732) (lf 135805726941351) (lf 135805726941351)) (lf 3457393))) (node (node (node (lf 872488965) (lf 1008900880973791243) (lf 872488965) (lf 872488965)) (node (lf 1400875) (lf 1117018059967332392) (lf 1400875) (lf 1400875)) (node (lf 7583965263) (lf 8855419052257054507084) (lf 7583965263) (lf 7583965263)) (node (lf 16175194289) (lf 972878685722574886) (lf 16175194289) (lf 16175194289))) (node (node (lf 1302667) (lf 1080976068271767563) (lf 1302667) (lf 1302667)) (node (lf 864788446912544912) (lf 8043744281021662281772) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 122609976631447) (lf 9372026979807314968678) (lf 122609976631447) (lf 122609976631447)) (lf 3326211)) (node (node (lf 14563942551) (lf 774704901304713244) (lf 14563942551) (lf 14563942551)) (node (lf 12953575583) (lf 1144026463994478644) (lf 12953575583) (lf 12953575583)) (node (lf 1144037465621479638) (lf 7453232278088559411208) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3162443)) (node (node (lf 1318945) (lf 1053936877918584872) (lf 1318945) (lf 1318945)) (node (lf 5436399685) (lf 8855419040162426601526) (lf 5436399685) (lf 5436399685)) (node (lf 991335) (lf 6494001592850987663380) (lf 991335) (lf 991335)) (lf 3416479))) (node (node (node (lf 11074183301) (lf 100064618266676) (lf 11074183301) (lf 11074183301)) (node (lf 26941055082509) (lf 1026915279751774252) (lf 26941055082509) (lf 26941055082509)) (node (lf 1728595) (lf 8486484175180238897236) (lf 1728595) (lf 1728595)) (node (lf 135255098540210) (lf 972878686393663536) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 9731940489) (lf 1117010364661170262) (lf 9731940489) (lf 9731940489)) (node (lf 1466515) (lf 8634085127377715462188) (lf 1466515) (lf 1466515)) (node (lf 8120901719) (lf 7969624018563054534664) (lf 8120901719) (lf 8120901719)) (lf 3162383)) (node (node (lf 972878685320429704) (lf 954848888547082268) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 106115624272048) (lf 1144031961552699444) (lf 106115624272048) (lf 106115624272048)) (node (lf 123709622460577) (lf 972878683709308936) (lf 123709622460577) (lf 123709622460577)) (lf 3424599)) (node (node (lf 15100813457) (lf 954863182198259752) (lf 15100813457) (lf 15100813457)) (node (lf 729169) (lf 8412634137495366893632) (lf 729169) (lf 729169)) (node (lf 58830516477995) (lf 936849887629803542) (lf 58830516477995) (lf 58830516477995)) (lf 963856091224653852))) (node (node (node (lf 352267) (lf 128649974415371) (lf 352267) (lf 352267)) (node (lf 4228259887) (lf 9150404810258172526636) (lf 4228259887) (lf 4228259887)) (node (lf 1744981) (lf 8412724221582542372950) (lf 1744981) (lf 1744981)) (node (lf 17114783959) (lf 999913478834339920) (lf 17114783959) (lf 17114783959))) (node (node (lf 14161191059) (lf 1053967664244621323) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651925142) (lf 9372026947921477763116) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1794139) (lf 6124994647185017716744) (lf 1794139) (lf 1794139)) (lf 3162395)) (node (node (lf 15944730714125) (lf 8486367050803601473564) (lf 15944730714125) (lf 15944730714125)) (node (lf 8338874188302428700867) (lf 1080989262411497524) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15504007363) (lf 7969903241739952013320) (lf 15504007363) (lf 15504007363)) (lf 3514795)) (node (node (lf 55528357437477) (lf 1080969471201902632) (lf 55528357437477) (lf 55528357437477)) (node (lf 1679437) (lf 8634040102376557953088) (lf 1679437) (lf 1679437)) (node (lf 1974501) (lf 7305658338692754096160) (lf 1974501) (lf 1974501)) (lf 112159246352424)))) (node (node (node (node (lf 1335429) (lf 864785690750451723) (lf 1335429) (lf 1335429)) (node (lf 1035927981531652230) (lf 1026940568519524392) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 936861435992506508) (lf 9150639008433912496192) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 140203773485287) (lf 999900283352629284) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 7527046286980976582794) (lf 1053947873035026443) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 62125695672361) (lf 8855355984270085161004) (lf 62125695672361) (lf 62125695672361)) (node (lf 52232641372183) (lf 9150639026026098540640) (lf 52232641372183) (lf 52232641372183)) (node (lf 140203773386943) (lf 8191291228506517274698) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 47832446984211) (lf 85765396955164) (lf 47832446984211) (lf 47832446984211)) (node (lf 434221) (lf 1080969471201902644) (lf 434221) (lf 434221)) (node (lf 105784551419033653416149022) (lf 8781370829800298774536) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3473717)) (node (node (lf 6375596055) (lf 9150638988642703196188) (lf 6375596055) (lf 6375596055)) (node (lf 1026937276964839556) (lf 8855355989767643299894) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1108016365720846502) (lf 882806691430170636) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3391859))) (node (node (node (lf 2483134469) (lf 1035922479140667403) (lf 2483134469) (lf 2483134469)) (node (lf 15772000427) (lf 1144040757645852712) (lf 15772000427) (lf 15772000427)) (node (lf 7584096337) (lf 9150611993433217990732) (lf 7584096337) (lf 7584096337)) (node (lf 974947) (lf 8191246172719034187814) (lf 974947) (lf 974947))) (node (node (lf 1433759) (lf 1026937272333533268) (lf 1433759) (lf 1433759)) (node (lf 1080969475564880016) (lf 8855401020266358947884) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 9076798002144061571270) (lf 9372063014101892137072) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3547567)) (node (node (lf 14563942549) (lf 7822194192156302082076) (lf 14563942549) (lf 14563942549)) (node (lf 12819292335) (lf 1026937269984591924) (lf 12819292335) (lf 12819292335)) (node (lf 1144036915530088606) (lf 8781397851398063046664) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 3391821)) (node (node (lf 10625756967207516225552) (lf 105557411659816) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 5973352519) (lf 8855464076158700388406) (lf 5973352519) (lf 5973352519)) (node (lf 925797) (lf 936849887495585812) (lf 925797) (lf 925797)) (lf 3441023))) (node (node (node (lf 73735) (lf 112159514787892) (lf 73735) (lf 73735)) (node (lf 97318390292645) (lf 1116987273641361452) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107619411) (lf 8486511196778003169364) (lf 6107619411) (lf 6107619411)) (node (lf 8121147447) (lf 999903583229689918) (lf 8121147447) (lf 8121147447))) (node (node (lf 10805715081) (lf 1080983764853276683) (lf 10805715081) (lf 10805715081)) (node (lf 1499191) (lf 8486529189186280128556) (lf 1499191) (lf 1499191)) (node (lf 8120967257) (lf 5903624711100845686792) (lf 8120967257) (lf 8120967257)) (lf 3293455)) (node (node (lf 85232590831888008332066826) (lf 1026906483658752028) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4765294659) (lf 1053962166686400564) (lf 4765294659) (lf 4765294659)) (node (lf 1013431976446263456) (lf 7969849198544423469064) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3440987)) (node (node (lf 2885984291) (lf 1035927976698888232) (lf 2885984291) (lf 2885984291)) (node (lf 1663051) (lf 9371864829330008408128) (lf 1663051) (lf 1663051)) (node (lf 1630361895557480490) (lf 7674737329858134196246) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 1053928081825431563))) (node (node (node (lf 1400971) (lf 136348502523956) (lf 1400971) (lf 1400971)) (node (lf 7449468971) (lf 7896071249239915102252) (lf 7449468971) (lf 7449468971)) (node (lf 1531272257522516036) (lf 9150611998930776129622) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 16577650871) (lf 7674737351848366751806) (lf 16577650871) (lf 16577650871))) (node (node (lf 14161240211) (lf 1144039658134208523) (lf 14161240211) (lf 14161240211)) (node (lf 136902151184567) (lf 963870381587218484) (lf 136902151184567) (lf 136902151184567)) (node (lf 1558297154224209946) (lf 8191029983444245594120) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3326235)) (node (node (lf 88521223397525) (lf 7896161312436369653788) (lf 88521223397525) (lf 88521223397525)) (node (lf 55531042021443) (lf 1080990361923141684) (lf 55531042021443) (lf 55531042021443)) (node (lf 1603336999258325028) (lf 8781623031379431981064) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3457381)) (node (node (lf 94569074278532) (lf 1008918473160097832) (lf 94569074278532) (lf 94569074278532)) (node (lf 44535388872717) (lf 8412697187890150195264) (lf 44535388872717) (lf 44535388872717)) (node (lf 1876141) (lf 891813892027105312) (lf 1876141) (lf 1876141)) (lf 123154362794024)))) (node (node (node (node (lf 1335431) (lf 954857688062918700) (lf 1335431) (lf 1335431)) (node (lf 2751782949) (lf 1144034160575987752) (lf 2751782949) (lf 2751782949)) (node (lf 7449747535) (lf 9372062987713613070400) (lf 7449747535) (lf 7449747535)) (node (lf 1144046262788374702) (lf 828759099599880230) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 647185) (lf 954875280248963148) (lf 647185) (lf 647185)) (node (lf 91882494582086001678942224) (lf 8043735273822407524396) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 122610110882003) (lf 9150621013826612281444) (lf 122610110882003) (lf 122610110882003)) (lf 140203706269886)) (node (node (lf 12282224791) (lf 963856087935942684) (lf 12282224791) (lf 12282224791)) (node (lf 69823350956087) (lf 963882476215304244) (lf 69823350956087) (lf 69823350956087)) (node (lf 123710025195679) (lf 828752500516749320) (lf 123710025195679) (lf 123710025195679)) (lf 3277119)) (node (node (lf 14966595743) (lf 864785690750451752) (lf 14966595743) (lf 14966595743)) (node (lf 5839118407) (lf 8043744286519220420662) (lf 5839118407) (lf 5839118407)) (node (lf 9076870067985174806694) (lf 7305793435686459179020) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3375481))) (node (node (node (lf 4630814725) (lf 1053936877918584843) (lf 4630814725) (lf 4630814725)) (node (lf 8633859947400709554314) (lf 1144046255204073512) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 123709085556881) (lf 9372026965513663807564) (lf 123709085556881) (lf 123709085556881)) (node (lf 679987) (lf 936849888971980842) (lf 679987) (lf 679987))) (node (node (lf 2214731789) (lf 1117009264881107028) (lf 2214731789) (lf 2214731789)) (node (lf 3557187619) (lf 8412697176895033917484) (lf 3557187619) (lf 3557187619)) (node (lf 9076798002144061472918) (lf 6051162634893771505672) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3227913)) (node (node (lf 12416458889) (lf 8412490002516081475612) (lf 12416458889) (lf 12416458889)) (node (lf 17114325151) (lf 1117009263874179124) (lf 17114325151) (lf 17114325151)) (node (lf 53332287299617) (lf 828759097586614280) (lf 53332287299617) (lf 53332287299617)) (lf 3244369)) (node (node (lf 15100813471) (lf 119852807651368) (lf 15100813471) (lf 15100813471)) (node (lf 5973270537) (lf 9371999931821271629878) (lf 5973270537) (lf 5973270537)) (node (lf 827433) (lf 7674737328758622568468) (lf 827433) (lf 827433)) (lf 9060024331))) (node (node (node (lf 1122439) (lf 119852807651335) (lf 1122439) (lf 1122439)) (node (lf 11611234445) (lf 7822239236948668891180) (lf 11611234445) (lf 11611234445)) (node (lf 14295916739) (lf 9150611997831264501844) (lf 14295916739) (lf 14295916739)) (node (lf 7986798679) (lf 972885284000301124) (lf 7986798679) (lf 7986798679))) (node (node (lf 14027071633) (lf 1035951068658057312) (lf 14027071633) (lf 14027071633)) (node (lf 101717107957927) (lf 9371972904725949218860) (lf 101717107957927) (lf 101717107957927)) (node (lf 136904298930391) (lf 828743704423596040) (lf 136904298930391) (lf 136904298930391)) (lf 3227925)) (node (node (lf 120407060603027) (lf 1116978477548339228) (lf 120407060603027) (lf 120407060603027)) (node (lf 13624713411) (lf 1026943867054456884) (lf 13624713411) (lf 13624713411)) (node (lf 6778806339) (lf 7969876220142187741192) (lf 6778806339) (lf 6778806339)) (lf 3277151)) (node (node (lf 11476967587) (lf 918839882200645672) (lf 11476967587) (lf 11476967587)) (node (lf 99740291179273090748661770) (lf 8412670166292385923136) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407411962059) (lf 6125039693076896153626) (lf 131407411962059) (lf 131407411962059)) (lf 94567060045864))) (node (node (node (lf 42334217805837) (lf 139646432870411) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879702699) (lf 8486367059599694495788) (lf 11879702699) (lf 11879702699)) (node (lf 119311307530437) (lf 9372062999808240975958) (lf 119311307530437) (lf 119311307530437)) (node (lf 16712122584) (lf 7674737355146901635140) (lf 16712122584) (lf 16712122584))) (node (node (lf 46732801187861) (lf 1080990363735162982) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819259563) (lf 1053942375476805684) (lf 12819259563) (lf 12819259563)) (node (lf 120410684874907) (lf 7453178234893030866952) (lf 120410684874907) (lf 120410684874907)) (lf 3277089)) (node (node (lf 87971467575444) (lf 9150548916650155622428) (lf 87971467575444) (lf 87971467575444)) (node (lf 55531042086981) (lf 1144042956669141044) (lf 55531042086981) (lf 55531042086981)) (node (lf 7449927751) (lf 6272586616372495335436) (lf 7449927751) (lf 7449927751)) (lf 3441003)) (node (node (lf 125355869642884) (lf 963886874261880872) (lf 125355869642884) (lf 125355869642884)) (node (lf 1495237412451287052) (lf 8412724209487914467392) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 62129856929895) (lf 7305793446681575456800) (lf 62129856929895) (lf 62129856929895)) (lf 126452897726504))))) (node (node (node (node (node (lf 548875) (lf 136348770959400) (lf 548875) (lf 548875)) (node (lf 88858040197222780681601030) (lf 981902372551442472) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13758980293) (lf 8634103152771341254720) (lf 13758980293) (lf 13758980293)) (node (lf 69826438324271) (lf 7305658340891777351716) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 112710479126669) (lf 1116992772206690358) (lf 112710479126669) (lf 112710479126669)) (node (lf 12819226795) (lf 7822338316140471222316) (lf 12819226795) (lf 12819226795)) (node (lf 117112082825364) (lf 8855473103149164445786) (lf 117112082825364) (lf 117112082825364)) (node (lf 2089087) (lf 8191327254005001420868) (lf 2089087) (lf 2089087))) (node (node (lf 117108525670547) (lf 1117021358502264843) (lf 117108525670547) (lf 117108525670547)) (node (lf 12752142490) (lf 954868679756480564) (lf 12752142490) (lf 12752142490)) (node (lf 1826911) (lf 828750301493461000) (lf 1826911) (lf 1826911)) (lf 3162411)) (node (node (lf 2214846491) (lf 9150593952646429409308) (lf 2214846491) (lf 2214846491)) (node (lf 117111747289221) (lf 7822284278442500816950) (lf 117111747289221) (lf 117111747289221)) (node (lf 131407143526567) (lf 6125057699778824273932) (lf 131407143526567) (lf 131407143526567)) (lf 3285391))) (node (node (node (lf 1597587) (lf 981879282806915083) (lf 1597587) (lf 1597587)) (node (lf 3288670245) (lf 1035953265466703912) (lf 3288670245) (lf 3288670245)) (node (lf 7449862223) (lf 8265123241897275113548) (lf 7449862223) (lf 7449862223)) (node (lf 7583965233) (lf 891813892429758502) (lf 7583965233) (lf 7583965233))) (node (node (lf 1187975) (lf 1035940073541779532) (lf 1187975) (lf 1187975)) (node (lf 132504104607917) (lf 8855392013067104190508) (lf 132504104607917) (lf 132504104607917)) (node (lf 135804250415303) (lf 9372063007504822370404) (lf 135804250415303) (lf 135804250415303)) (lf 3260675)) (node (node (lf 12416376981) (lf 1080949679992406044) (lf 12416376981) (lf 12416376981)) (node (lf 11732696719070564040734) (lf 1053954470104891444) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 122610245099679) (lf 828753600028393480) (lf 122610245099679) (lf 122610245099679)) (lf 3227975)) (node (node (lf 14966579351) (lf 1008900880973791272) (lf 14966579351) (lf 14966579351)) (node (lf 126457193447558) (lf 9150548930943806783542) (lf 126457193447558) (lf 126457193447558)) (node (lf 8121098343) (lf 6125057704176870785044) (lf 8121098343) (lf 8121098343)) (lf 3539321))) (node (node (node (lf 10000375941) (lf 1144008872412823596) (lf 10000375941) (lf 10000375941)) (node (lf 3020251173) (lf 963864884029063212) (lf 3020251173) (lf 3020251173)) (node (lf 131955422757008) (lf 8855401042256591503444) (lf 131955422757008) (lf 131955422757008)) (node (lf 1859795) (lf 8191264189316566958122) (lf 1859795) (lf 1859795))) (node (node (lf 3288604689) (lf 1035945571099918422) (lf 3288604689) (lf 3288604689)) (node (lf 12282388643) (lf 9371927868729675431980) (lf 12282388643) (lf 12282388643)) (node (lf 66526426882133) (lf 7231754255613330292744) (lf 66526426882133) (lf 66526426882133)) (lf 3244301)) (node (node (lf 972865490509791368) (lf 9371720694350722990108) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 106115691389105) (lf 1053959967663112244) (lf 106115691389105) (lf 106115691389105)) (node (lf 123710025179345) (lf 882806691161735176) (lf 123710025179345) (lf 123710025179345)) (lf 3473749)) (node (node (lf 123705863938193) (lf 131948911951912) (lf 123705863938193) (lf 123705863938193)) (node (lf 729157) (lf 7896125303430559924288) (lf 729157) (lf 729157)) (node (lf 1925227) (lf 828753600967917590) (lf 1925227) (lf 1925227)) (lf 774704900767711243))) (node (node (node (lf 79174032212100) (lf 125353654517812) (lf 79174032212100) (lf 79174032212100)) (node (lf 1433647) (lf 8486322023603420708908) (lf 1433647) (lf 1433647)) (node (lf 14698569923) (lf 9372062998708729348180) (lf 14698569923) (lf 14698569923)) (node (lf 16712130775) (lf 1071965575314260038) (lf 16712130775) (lf 16712130775))) (node (node (lf 1812127763) (lf 1035953267681312868) (lf 1812127763) (lf 1812127763)) (node (lf 105015642742935) (lf 9150638997438796218412) (lf 105015642742935) (lf 105015642742935)) (node (lf 16711885013) (lf 7969660047360073564168) (lf 16711885013) (lf 16711885013)) (lf 3277079)) (node (node (lf 1286173) (lf 9150404801462079504412) (lf 1286173) (lf 1286173)) (node (lf 15235342531) (lf 1144037459110920244) (lf 15235342531) (lf 15235342531)) (node (lf 15369789635) (lf 8191246156226359771144) (lf 15369789635) (lf 15369789635)) (lf 3440993)) (node (node (lf 15235113123) (lf 1026926274868150312) (lf 15235113123) (lf 15235113123)) (node (lf 1053962173263995018) (lf 8043744292016778559552) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 1925349) (lf 7969930273233320935450) (lf 1925349) (lf 1925349)) (lf 100064618266664)))) (node (node (node (node (lf 1106053) (lf 94567328546860) (lf 1106053) (lf 1106053)) (node (lf 819750800901554310) (lf 1080981565829988392) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 114912724033677) (lf 8634112159970596012096) (lf 114912724033677) (lf 114912724033677)) (node (lf 140203907735783) (lf 7674638258362913259556) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 6346382602072256233604) (lf 1008911878707740736) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16040583343) (lf 8412634126500250615852) (lf 16040583343) (lf 16040583343)) (node (lf 52232775720983) (lf 9372063002007264231514) (lf 52232775720983) (lf 52232775720983)) (node (lf 1720444884563509310) (lf 8781587036667273412678) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 117108525670533) (lf 1117024658312331376) (lf 117108525670533) (lf 117108525670533)) (node (lf 532533) (lf 1026926274868150324) (lf 532533) (lf 532533)) (node (lf 69825498701911) (lf 7453205256490795139080) (lf 69825498701911) (lf 69825498701911)) (lf 3522861)) (node (node (lf 4228112411) (lf 9371972895929856196636) (lf 4228112411) (lf 4228112411)) (node (lf 1026932878448541828) (lf 8855301946572114755638) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 131407143297191) (lf 828753600296828940) (lf 131407143297191) (lf 131407143297191)) (lf 3482023))) (node (node (node (lf 1409359877) (lf 1008900883859898412) (lf 1409359877) (lf 1409359877)) (node (lf 10994466657705893576714) (lf 1144039658134208552) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 6510223437) (lf 9150566957436944203852) (lf 6510223437) (lf 6510223437)) (node (lf 132507191877809) (lf 999900283486847014) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1433739) (lf 1117004867103031372) (lf 1433739) (lf 1433739)) (node (lf 1080969475564880044) (lf 8265105209906579554348) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 118211661586583) (lf 9372063008604333998182) (lf 118211661586583) (lf 118211661586583)) (lf 3350935)) (node (node (lf 14563860617) (lf 6715389547731715719196) (lf 14563860617) (lf 14563860617)) (node (lf 17114341567) (lf 963886874261880884) (lf 17114341567) (lf 17114341567)) (node (lf 1008928926708973726) (lf 7674593206973476683784) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3195211)) (node (node (lf 53330676293661) (lf 1080958476085461032) (lf 53330676293661) (lf 53330676293661)) (node (lf 5973270597) (lf 9150566945342316298294) (lf 5973270597) (lf 5973270597)) (node (lf 8121016361) (lf 828753600833699860) (lf 8121016361) (lf 8121016361)) (lf 3359103))) (node (node (node (lf 13221666949) (lf 105562176487476) (lf 13221666949) (lf 13221666949)) (node (lf 3288702989) (lf 1035922479140732972) (lf 3288702989) (lf 3288702989)) (node (lf 5839167571) (lf 8855419056655101018196) (lf 5839167571) (lf 5839167571)) (node (lf 2023543) (lf 7305766433879904206896) (lf 2023543) (lf 2023543))) (node (node (lf 10805715085) (lf 1144031962157006934) (lf 10805715085) (lf 10805715085)) (node (lf 3557187621) (lf 8855446056262632734764) (lf 3557187621) (lf 3557187621)) (node (lf 6510288981) (lf 8190984947447971807240) (lf 6510288981) (lf 6510288981)) (lf 3211535)) (node (node (lf 972878685320413320) (lf 963856087936040988) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 106115624272032) (lf 1008926169741606964) (lf 106115624272032) (lf 106115624272032)) (node (lf 123709958062288) (lf 999900281473581064) (lf 123709958062288) (lf 123709958062288)) (lf 3490135)) (node (node (lf 15101075617) (lf 963870381587218472) (lf 15101075617) (lf 15101075617)) (node (lf 5973352457) (lf 8633995066380284166208) (lf 5973352457) (lf 5973352457)) (node (lf 1630363545429098570) (lf 972878684648833046) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 1008892087498440732))) (node (node (node (lf 614411) (lf 131950455947316) (lf 614411) (lf 614411)) (node (lf 7449485359) (lf 9371765739143089799212) (lf 7449485359) (lf 7449485359)) (node (lf 48933972369429) (lf 8855446079352376918102) (lf 48933972369429) (lf 48933972369429)) (node (lf 17114783927) (lf 1071971072872398928) (lf 17114783927) (lf 17114783927))) (node (node (lf 10403111059) (lf 1080989262411497483) (lf 10403111059) (lf 10403111059)) (node (lf 9076626847213796245654) (lf 9372062976718496792620) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 52232909840411) (lf 7231799291609604079624) (lf 52232909840411) (lf 52232909840411)) (lf 3195163)) (node (node (lf 18143888187405) (lf 8855301932278463594524) (lf 18143888187405) (lf 18143888187405)) (node (lf 1613893) (lf 1117018059967332404) (lf 1613893) (lf 1613893)) (node (lf 15504007331) (lf 7969930263337716285448) (lf 15504007331) (lf 15504007331)) (lf 3375461)) (node (node (lf 55528894308389) (lf 1116998268757737512) (lf 55528894308389) (lf 55528894308389)) (node (lf 44535388921925) (lf 8855401031261475225664) (lf 44535388921925) (lf 44535388921925)) (node (lf 1974477) (lf 7305676353091263610912) (lf 1974477) (lf 1974477)) (lf 112155286634507)))) (node (node (node (node (lf 1597573) (lf 918828891043889196) (lf 1597573) (lf 1597573)) (node (lf 8486322024707295297670) (lf 1035947767908483112) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5436465227) (lf 9371999937318829768768) (lf 5436465227) (lf 5436465227)) (node (lf 140203773452463) (lf 7674737337554715590692) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 7527046286980775231620) (lf 1080969472745799744) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 62126769446957) (lf 9150503889449974857772) (lf 62126769446957) (lf 62126769446957)) (node (lf 65426780905495) (lf 9150666047623862812768) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204243271902) (lf 8191327260602071187536) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 10256632915856606773254) (lf 819740897712603164) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 434205) (lf 1116998268757737524) (lf 434205) (lf 434205)) (node (lf 105785658223678075989245982) (lf 6125057697579801018376) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3506485)) (node (node (lf 6375858207) (lf 9150666010240467468316) (lf 6375858207) (lf 6375858207)) (node (lf 1630279) (lf 9150503894947532996662) (lf 1630279) (lf 1630279)) (node (lf 1071983720075411622) (lf 909828289194442764) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3424627))) (node (node (node (lf 4630618117) (lf 1035922481624170540) (lf 4630618117) (lf 4630618117)) (node (lf 11745452195) (lf 1080992560946429992) (lf 11745452195) (lf 11745452195)) (node (lf 6510223377) (lf 8855473095452583051340) (lf 6510223377) (lf 6510223377)) (node (lf 974931) (lf 7969930279830390702118) (lf 974931) (lf 974931))) (node (node (lf 783713206245867654) (lf 1035944471588290644) (lf 783713206245867654) (lf 783713206245867654)) (node (lf 1080969475564863632) (lf 9150548925446248644652) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 8191327264458147414166) (lf 5460866824533992112136) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3383707)) (node (node (lf 12416360585) (lf 7895981168451274506268) (lf 12416360585) (lf 12416360585)) (node (lf 12819292319) (lf 1035944469373550644) (lf 12819292319) (lf 12819292319)) (node (lf 1843297) (lf 6494019600652427411464) (lf 1843297) (lf 1843297)) (lf 3440973)) (node (node (lf 10805829789) (lf 112155286732840) (lf 10805829789) (lf 10805829789)) (node (lf 663623) (lf 9150611981338590085174) (lf 663623) (lf 663623)) (node (lf 7584129065) (lf 999900282278887444) (lf 7584129065) (lf 7584129065)) (lf 3473791))) (node (node (node (lf 188423) (lf 116557292929076) (lf 188423) (lf 188423)) (node (lf 97318390292621) (lf 1144008871808237612) (lf 97318390292621) (lf 97318390292621)) (node (lf 5839151171) (lf 8855446078252865290324) (lf 5839151171) (lf 5839151171)) (node (lf 8523800679) (lf 891820490707484740) (lf 8523800679) (lf 8523800679))) (node (node (lf 11879456905) (lf 1117012563684425818) (lf 11879456905) (lf 11879456905)) (node (lf 30239992635415) (lf 8634103141776224976940) (lf 30239992635415) (lf 30239992635415)) (node (lf 123709622509781) (lf 6051198663690790535176) (lf 123709622509781) (lf 123709622509781)) (lf 3326223)) (node (node (lf 10404368998033136959498) (lf 1035913683047710748) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 5033730115) (lf 1080983764853276724) (lf 5033730115) (lf 5033730115)) (node (lf 123709555343520) (lf 7305793433487435923464) (lf 123709555343520) (lf 123709555343520)) (lf 3473755)) (node (node (lf 2886000675) (lf 1080963973643681832) (lf 2886000675) (lf 2886000675)) (node (lf 58829174317131) (lf 7896161332227578953792) (lf 58829174317131) (lf 58829174317131)) (node (lf 13355938164155175485482) (lf 8191246163922941165590) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 1080949679992307723))) (node (node (node (lf 1663115) (lf 136347495333899) (lf 1663115) (lf 1663115)) (node (lf 4228243495) (lf 8043645201829859950636) (lf 4228243495) (lf 4228243495)) (node (lf 1531272257522515988) (lf 8855473100950141190230) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2039929) (lf 8191246185913173721150) (lf 2039929) (lf 2039929))) (node (node (lf 7748434236364146507923) (lf 1053968763756265483) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16711622839) (lf 981884780365135924) (lf 16711622839) (lf 16711622839)) (node (lf 1558295504352788506) (lf 5903651732698609958920) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3178785)) (node (node (lf 88521223397517) (lf 8265096193911231774748) (lf 88521223397517) (lf 88521223397517)) (node (lf 5704884293) (lf 1117019159478976564) (lf 5704884293) (lf 5704884293)) (node (lf 15369543845) (lf 6124985642184786214924) (lf 15369543845) (lf 15369543845)) (lf 3506533)) (node (node (lf 125355869642914) (lf 1026932871938015272) (lf 125355869642914) (lf 125355869642914)) (node (lf 1495239061920104516) (lf 8486484164185122619456) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1679533) (lf 936849888300892192) (lf 1679533) (lf 1679533)) (lf 125353386082344)))) (node (node (node (node (lf 1597575) (lf 954857684640038923) (lf 1597575) (lf 1597575)) (node (lf 26940786663433) (lf 1026943867054456872) (lf 26940786663433) (lf 26940786663433)) (node (lf 5302214727) (lf 8043735291414593568844) (lf 5302214727) (lf 5302214727)) (node (lf 1144046262788341934) (lf 7305703377987562766374) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 385031) (lf 981896878013235276) (lf 385031) (lf 385031)) (node (lf 106114751783085) (lf 8265096202707324796972) (lf 106114751783085) (lf 106114751783085)) (node (lf 119311441748167) (lf 9371981942711529554020) (lf 119311441748167) (lf 119311441748167)) (lf 1148553160883421374)) (node (node (lf 14429708439) (lf 981870486713860124) (lf 14429708439) (lf 14429708439)) (node (lf 69823216672815) (lf 981896874993221684) (lf 69823216672815) (lf 69823216672815)) (node (lf 140202833862871) (lf 7305649318299359805448) (lf 140202833862871) (lf 140202833862871)) (lf 3309887)) (node (node (lf 10671579287) (lf 918828887084204072) (lf 10671579287) (lf 10671579287)) (node (lf 6912925767) (lf 8265105215404137693238) (lf 6912925767) (lf 6912925767)) (node (lf 7584145509) (lf 7674737324360576057356) (lf 7584145509) (lf 7584145509)) (lf 3408249))) (node (node (node (lf 9463472261) (lf 1080958476085461003) (lf 9463472261) (lf 9463472261)) (node (lf 1417261) (lf 819749693805723692) (lf 1417261) (lf 1417261)) (node (lf 132505178579089) (lf 9372062994310682837068) (lf 132505178579089) (lf 132505178579089)) (node (lf 1666396739890462770) (lf 7453367404769078444074) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 3288473613) (lf 1117009265149542484) (lf 3288473613) (lf 3288473613)) (node (lf 3691405347) (lf 8486484153190006341676) (lf 3691405347) (lf 3691405347)) (node (lf 9076798001593970114710) (lf 6124949611188743929864) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3260681)) (node (node (lf 14563942537) (lf 8486276978811053899804) (lf 14563942537) (lf 14563942537)) (node (lf 9371810785588483047582) (lf 1144030862041055284) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1585320401457315920) (lf 7231916385199915925512) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3342673)) (node (node (lf 10805813393) (lf 123151745187880) (lf 10805813393) (lf 10805813393)) (node (lf 581641) (lf 9150666024534118629430) (lf 581641) (lf 581641)) (node (lf 991345) (lf 7969885233938512265236) (lf 991345) (lf 991345)) (lf 112159246352395))) (node (node (node (lf 1237127) (lf 119855827861556) (lf 1237127) (lf 1237127)) (node (lf 97318390243469) (lf 7896026213243641315372) (lf 97318390243469) (lf 97318390243469)) (node (lf 14295916691) (lf 9371972926716181774420) (lf 14295916691) (lf 14295916691)) (node (lf 7986798647) (lf 999906881764573252) (lf 7986798647) (lf 7986798647))) (node (node (lf 14027202705) (lf 1053965465221333003) (lf 14027202705) (lf 14027202705)) (node (lf 105015777091751) (lf 8634112148975479734316) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101272279) (lf 7231790284410349322248) (lf 15101272279) (lf 15101272279)) (lf 3277077)) (node (node (lf 14698127515) (lf 1144000075715215388) (lf 14698127515) (lf 14698127515)) (node (lf 14161584323) (lf 1035951066443415604) (lf 14161584323) (lf 14161584323)) (node (lf 6778806307) (lf 8191237149027105013768) (lf 6778806307) (lf 6778806307)) (lf 3318163)) (node (node (lf 11476983971) (lf 954868679756480552) (lf 11476983971) (lf 11476983971)) (node (lf 120410282221763) (lf 8634031095177303195712) (lf 120410282221763) (lf 120410282221763)) (node (lf 131407411962027) (lf 7305631313796454940698) (lf 131407411962027) (lf 131407411962027)) (lf 94560953106443))) (node (node (node (lf 80999653353768227677749252) (lf 954863185621057590) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879702695) (lf 8633941012189639344172) (lf 11879702695) (lf 11879702695)) (node (lf 117112149942421) (lf 8486511200076538052698) (lf 117112149942421) (lf 117112149942421)) (node (lf 16712122552) (lf 7969885260326791331908) (lf 16712122552) (lf 16712122552))) (node (node (lf 10182836931262867980292) (lf 1117019160485757030) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12819259547) (lf 1080963973643681844) (lf 12819259547) (lf 12819259547)) (node (lf 122060489244874) (lf 7969687068957837836296) (lf 122060489244874) (lf 122060489244874)) (lf 3326241)) (node (node (lf 87971467575436) (lf 8412697168098940895260) (lf 87971467575436) (lf 87971467575436)) (node (lf 55531042021381) (lf 1117024657037197364) (lf 55531042021381) (lf 55531042021381)) (node (lf 7449927719) (lf 7305604284502109274124) (lf 7449927719) (lf 7449927719)) (lf 3457387)) (node (node (lf 30239321546787) (lf 1008922871206674472) (lf 30239321546787) (lf 30239321546787)) (node (lf 1495239061920055308) (lf 8855446067257749012544) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 69826572574827) (lf 7453376406470775062560) (lf 69826572574827) (lf 69826572574827)) (lf 126453166161960))))))
set_option maxRecDepth 524288 in
private def p25788 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd6c1c64f6380520e3a7b0c1190dc21b627afc6cd1e3d3d5e23981009e9304647a481548dbf1b7c3534f2986b60eaa5f8c01d03e91ec633686968f5b1a54147833e8f5712643d4c74f0c7d1e8e36186ed02a50d86069840f01250d7e1b0835f0c991e6e02482630826024a3ccc66d0a3e1a5a3cbc76b0a7d1e4e06e84448f1f0ddc23a41fd80b207f23c5c0bd1e510c9e02c83268f132fa45f8478783123d5a3bfc0631ea11c160c48704810701a4041406580aa01920a9c06b02a50556035815482af01ac0ab407f80d201fa1eec06f07b90e8602d83a084130164104411980ae046208bc057022d0f6e03783da810301a4040477388660fda3b6c7a30f2d1d363d1874c8e6b1e8c3b9472d8f5a1cd2352c79b0d491b763cd86dc8d9b1ea436646a18f521a82391c7a90e591c3e391870e8ed71db43b547598eda1d623a7c76d0e9d1d263b687488e771db439d47798f1e1dfa39cc78f0e711dd63c787748d5b1ec435647618f621de2390c7210f151d7e39087608e7f1c8439f475d8ebe1e22161c78705851c4e3c3875c8dfb1e1c37e46a38f561a8a31fc7990c7d1ab63c9863e85871c4c161400d8d5a0032353c6a700191a96352800c8d471a8c00646a18d4200327a3c0c300aa3d1a796c1871e593cee0308f3a9da701d47694ecf80ea3b3a04bc071012d024e0388092841f018410743e580ee0f921f4c07707d1085e030821684270184109421180c2084210ac061042908f603a823c8247017c091409180e20242047c071011d0256038809480cf01740334c6f80e631ba0b2c07302c90ea603183a89ebb199433e4f5b86c63ae225ec04309793a860308ea09eb30a3c05b4f479e8e0192796c06b01c605a40a94f13818a3cb21d5c06307551c7e29885330e37118428247038ebe1c7a193c277031e3c4c19387030f361c6a398c7210e611bb63d486ec9eaf038408b4f5580e6068c7a846d382e206ca08dc11b01ed028e36980a29ea7137c2ab4f5181be02da36fc7870dbd3d3e16c86a89e9b1c94397c7ab0e5d0f9e03b83e69e3b0aa405b471181461c4408c400185b20002041c02d01051e5635e870a8daf1b5c051470580aa0462366c6cd014507f60fe8208840f1eb43ca863e8013015410d803100c9000e1a082b480030154000875f0e0a081c00480031e39000602a86c10dd2000238ec7870e393d2e11f82ac9e931b943784f21801a028c79086a28e571c8439541dd809209640ee81f48d9f1b3c0514f479e5e06c2799c04d1e653d1635e86c69e87115428484f28f1b01843c64f4188a211d2117c06d045d1c3602a80c3031206c408b86e50df51b2e386875f0d953cae03880d104be3caa79fc1c102f93cf60e785568d5f1abc39f4f3b84fe083a3c6c27f0f193ce63d987538f5a1d4a3d0c7a30f411b5636a80a28e871eb43a14f3783920d4279ac6590a1e1a3a0bcc0cf02f11ebe3d887af1e093c9e0668f269e67076c0fa47078f521c1a798ca57061e2a12797c6fb0d7b1e6c35e4f2d80b2087c01780648d8b1eac3624f198c7e3c643b74f2b8092023a380c7010e131eac3844f2380b23c8a794c18702d6028c04086cd0f521b0a793c071007e023a792c5ff15c11abe05186af0dad1b4636880a28e4f1e6c3934f2383ae0822000c0650002045a787c077016d1aa635480a28dcb1e6c37247118dca1e6c36846a98d521b4a355c6ab0e2105e603881791e1d1b863d486e08de70a2c03082df041d1b9e3c386f28d531aa437381168ddf1eac3774f218f561b3a78fc6f703653c460d880a31e221bda78ec11700ca1b843d486b89e371be436dc7ab0db53c663d8879287d701dc1f54f178d561c1278ac7b30ef71eb43bd41fd8e0a028c35586d483ef07dc00a81fc9e27075c1034f118f521b32787c047011d1e360ed820e8d631ac43c64f0d802e00a40fa4eb1808a3ac2785c0d705611c6630786988d6b1ad438c41e383c2078c3264f0988ee1ace3a486790d661e9235bc6b70f5d3c1e09082ee9e0b194434746b78d6e1e7433c4f038cba3c061cf84989dff194433c4efd8cb61a3a77dc53f0e861eb43b24ef9837e3bde085817c9deb11542794ef388b2136c778c10b09093bbe53d8eed861e2932775c31712793a3e301839f1d1d3ba63338ee789c219f23cbc7970c7d1d163d187449dcb198c34c4ee38e821d463d887509dc307242ab4edf89e63b7631f87550f461e5a76dc4990e821d2e3d8874a9db30c1c18482cb04793b5e15582a3016d3b5604381c702fd3b4e0f3828904793b460e2808702fd3b3e142823c9d9b14fc3d087a30ecd3b2e2628ec9889e11d2763c013004e0e32762c307061601d40ee828704793b0e19783069d830d8c1f14ebf80ee0d8c1f543a7874e35bc1db8d64874f0f341dd8d62874b018c1d3867107493af63c386e69d77018c1d34eb980c60e9275bc6410c8e12e275ac19d0a5d1a0e3328682897b017406b806687c701dc1f144b7897a190c25b4eaf80ee0d747574eb380c60d6c1d34eb180ba03640334eaf88020f8a756c3d90ba51dc63d687709d570f6427b4ea98d1a1e74753c7b10f5d3a9632182f709d21a02637c0f502c9311e6238c57098e31ba623c4cb09a2311a751c6550cf1117e22e845f00553a860ef8285042d3a7e284845509e12fa626684d517d12fc65f884c918013a7621884351865) (q (ReplayFast.packedGroup 6 0x14cc86e84e7098219fc327866521b6437c1cf88dd116e14fc3b2834f0e8607047ff87d101fa21a286fc8cf1182231c29f87631d4e15f434550db8636437c1cf88cf21b6230286fc90321b6237286ec0631cc9436e32790d98f2e1a3a86bc68b0f2f1e5c3dc41fb801e00742f985f703f543560af817ca19f018c030860f0b3538860318061077e088c7194e0f865e0d42690c6630cfe13842738663098202cc053806300c2017417c82f70fee34843b3859b0c1e112c15a8d2f045638823b3c5b111ba22dc4638885089e198429f87650ece1d0c3a6847507621262690c7f71a42434c100887f91062204867887e9a4302cc053806300c20174007801d0b363c0c30781f908960ad410e8e0f04563482869c893061e21a2781c06300c243423fbc06300c21fd43f987f1089e14fc3b287670e861d347658f0306f61ff43fb90d18aca16623d4c65d0f523c0a867c44f1e0614fc3a5876283fb09ac0fe50cd858a0c1a865c56b0bc54326071816d02a9431e3378698a18b078c10750c386d619327a4c18d01ce05a47a45099819a019a2eec5dd06d60f92838c4d7211641c40929098a1831de43ab50bf85e60d3a85ec05f00ba073c0a350bb8c1e42e63358696a16f116433a864ca16b19a433e50b3833640ba858c50b216218e431b85cf1e2a1a2a858c50b202e42a2238c63908e215d2857c17f02fa011c04950ad8e761dda855c675096942a628584f0a14f17f42b085cea14b012c04b50a39a4e38941d98e26a14324042d58806a13f139c34047198cd61c6284ec6650cfd426e010820ea133116428f866d0971425e753868ca12b0df4849c63f21231d2423a508f87b23a7a30fc5e30bca187a846c5fb0d31421e0388073210d422e26b8fdc8ebb108c36ac60b0eba1b52844c07700e6146c2815087839205fa842c3d90b9d420e1ec84f0a103136483fc6670cf941ee03b807320f541f61ec85d4a0f7116c28250798b6e201a83bc50709e537763dc876b0a851e9e03880731bba368c0b78d7a8d6b0be483242db8caa0b6c33c86b50f4d41d63a490738f4a3a8a838c51f0aa141be28584f2a0db01dc039871aa0d707041a7506980e201cc833c1c302fd41963338680a0c71db43da5061852218a282fc66709c21a0282ec28503be084282dc04b012527ce500837913e507960f281e70c99416632681e70615415e0ed8210a0ab01640e986a0a0a7036c1a482aca0a302fc0638cbaa09f14e429e8d70a09b011c825c0d104ae024a824c6570d19411e06d9045833602da821c0db033a02da3d7c7af0f39410622884f2a06b017c81a503f88c23f2a81ec55b0ae940ee81780b700e60c2a451c37706f6228a81ccf3909e540de2f185e907c540d603184b68d97075c03f86cb045d40ce37386c9010140c60c680e702a53d5e01d8f56a05f01d414380b6a05b0a2c107502b8822024c2f884488e23015c38847958f2a08ba814c245204f075c117502583aa092411750238ada19cc3265021833e03bc091501f89420ea280ec53f0eca1d0c1d8847aa037174480cc31b045a0c1280bc7590f721d5c3bc85ff0b9e405631a868aa0270bfc7c042b784c2034404942af856e02ac157501186520b14182500f811a060a806c4470aa5402e805900d139216dc5b7500d8b8216cc4e0500b96fe271c2dd8b6c9ef33de41a95009807e024a803cea70d15401617c9000a0070be427386849ef33de42ab500189d21a127ffc44f098611da7fcc44f1ff13ff6261850f1e6a15047fdc76b0f713fe62618f3508ee3fde3a287b49feb13a42a84ff38cd219fa7f8c4610a013f5e2ff868c91f70a1c19f48f78f021cec037806911d310c41fd48a986c63aea41ac48307f3190c33e4395906a0e542fa88e8872b01bc03485f70be217ac45488fb11ee0de421883f887170e2c00b839487f30fe47eb886a9fdf034c0494fed809610241ae838c9fd7116c2424fe9889e1d0c23a4fe788b6121a7f2c72d0ec93f8e0908675097d3f8633a82ec9fbf1de42ea4fdd88b212127edc5ff0ba53f660e4834e9faf1d843994fd58e86143c7e9c7650a7d3f4633a812109b612e27e7c50b09e93f363cf86789f97057c2804fc9821e121a7e3c45b09fd3f1632184fe9e3b0a8478e4fc38882154a7e0c613016d3efe0e381bb016d3ef63d08ea29f77176430d4fb9827605f27dbc23506093ed639c87569f6701bc0348fb290d701bc0368726906b20d418a886a9f6710cc1fd4fb182be140434983069f5f3d0c7d6c7551f571e8433c4f17865e1a62394c441016d1c9e2ad85d48413114427b400580b21ca43938f170da200141044fa986b63ae27b8c1b11ee201fa7d3c04b01213e960ce8fa381ba02da7d0c03300ae02f47ce87871f3f1b843614f9d82de01fa7cdc03f012113e627c8c6e9f3319b434c4f97850217bc1584f9583260b6408b4f9388c2146427f4f9186b612c475c458b8b0a162c3264f8f80e206027c6c28105650d9e1b383650c993e2e22c84829f131db47c3c75509e13e1614186989f0719b428f869a9e3f1b8478f4f81867e3dfe162830a9efb17c415a4f7b865a02da7bcc28103523d427acc1a91eb13dde07481229eeb069402f8f589ee706cc0408f718d8a1be27b7c6dd0d8d3db636d81009e5f3cbc0d94f6b87ea0202016c02d00c93da601481f89ecf046475e86a69ecb) (ReplayFast.packedGroup 6 0x384a390c13b0e411f3e3e7860b0b36197c471805d1166134c434888f116f0ec46ae488f8b36197c47188b309a601744348d730c16018c00f800f071a0e9c1f6805d014e112c2008d6d00c20174698888f0b022372434c3bf0c151b5e031805d02763522368c5ad10d1182e2cd85490da21f3c214865f11c6018c02e88b309a622dc031805d0276182a368c59b0cbe238c2a487cf1166134c36b813b0da11b5e32f88e30dae239e2d688dc8f9f166c2a4810b0f9e0c5c43148d985b239d245bcd65114f0f441e98e8a8a93018c02e854919c2229c1e88dbc914f166c2a4805d00c633846e080b1014e0f4c6df85470cbe238c22585ad0b72237446c8cd308ae14ca2a4c3bf0a911d76272838c8a931d742a4865f10ff199c26e867c8a931d7402e806119b233a42cd854911c61604434c5b911ba115c46c454980be01742a484df028d15262a4854b0fdb339c1da8ce48ebb0174674805f19a233742cd875d19aa050467383b5092233942a588c08ebb0174674805f035a051c3ae85470fd91d7602e8ce90b3602c432f87c1118214cc29784eb073e116c46e84870eba1fb63f68ce48ebb1a1c02f805d19a206240308cd9014e014c22584450c46183c200840f19d6338c65b8279017a1d722cdc0b1014e017429b82d70b36197c434887f19ca33a4673844b088a0fb445b84eb0a5e116c2438401070a229c67148b780ba339c0308cd919d2018c670801f001e136c25183b10b02337c1c88f031b95229e02e806119b2018c670888f110f160447388fe90ff21a429b859b00c6017445b8d4902763592434c5370cbe166c058806300c2017c02e84c109aa133c264887f117a232c47f84b7114e21a429886751fd6221c45b8d2b0402201245bc65f197622da6edc3b11ab522de6ed859b05ae197c053806100ba04ec6b78d731a62112c22283b10b020fb46ae84011ada223c47f901d11ce0e1445b4ddb80ba166c16b8d4d00c2349c32f801f001e0ec42c08d47090213ac1c884571b97407445b48e78b5a16e447346418c8e190425d4d7f8276352a3c5c06b0f1532ee26a84cf117a042c43a83170fb121fe26a84cf0992232c45e867110d11b5e05880a700c63a44745844b19a614cc338887e8b37166c36b82d700c60efc1e9813b0fee3a2a2cdc3bf0b35223e1ac841f016215ec66985330a62122c2768cbb0741166e16b80630fee36f22cbc59b0c82165a3e1c3d3077e398a3d4c3cb077e395a390ce610766396a36bc2d7077e1b4603187f71cc10b5e031805d076e0b5c305c3d11a9118260b7888e8a7b14f46ef816d1b0914f60b781691afd115e3388f028857194434542d787a20edc32f806300ba0b5c26084d5099e14f426488cb117a34340998fdc85af10d421783b700ba018c6b387c300c234ac02f8cf1085610dc32f80b100a6007c6b2813b0282338468680e10312372c24584eb0a5e14cc276845b0d0e121c6ed86a90da21b3c36b82d705b21cbc3908d530d2a35a4304860b0b8e158410287a908ae1a941ed80331ac2332420483e49bb70184031805d1a5609e413b8d690d2a354a6e5c05d00c6017c678818901c2018469580b10e2209e413882771ad234e46a986950a6213b41808f4919f51f0e3df85ef0f8533d600f800f0bde17b41c74cd38cd6433a65dcf4d07b532e600f888a8b07160c30548ab88a211d43a087511e5a13ca453c66d10d1225e4498cd5196e05ac6694893912632ec0b68cf6912705bc0b48cb8911f02047b78100911717bc2f283e49107240c6a447fd80c601741db8d488fdb018c02e83b719c11fa6031805f00ba0edc678465f99ea197c44587fd11061fb444787e9086a225c86785b111251fb632f888b11061ff43f687f510de3c0c2de88d890df1fd42d888dc8fdb10d4217886f11561fb486785b1114d21be21a830f0bde21ba441c8830cbe222c05884e10a653486331867e99eb0be432f867f0ffa222a481c3b9078a395a467c66905ea19fa445c06300ba0edc1e88d669107220c445865f00c601746b9889b87723a42445c3cd0cbd22160f78d168fcf381c1128e1e8cbf197c3f388838ffa19f23f9c4cf098a23023f8c4c9099e1fcc43487f090ff02c4031805f0a66220c298486980c6017c22c84ba8ffb02c433388688fcf21fc17c865f0ffa018471c805f1bb62214445887f016602c417b82230fce0b644678e7a8ffb197c442889b00be018c6eb80611b96222c2c082231eba1ff244dc87f05f201840318885092238d432f888b10fe02cc05882f711361f9c16c8e77119f0cfc463c6630cf9226e0308063044638d2445c06300be01746b98cf50922359a442c87f05f2017c32f8063096e2234187885a90ff197c43f805f00c612dc0308e711cca374471784910d0219943348881918e220410087f29107118425d487f81621a0483288698cc614ca3fbc0a70fa3112c3b3c5ef0889197e69084c100c6018427384e10cbe0be433d82f70fee1d9c3e890d30b3621a42fd88cf118221ee32d90d690d3198403180610b3617ec434889b061e21ea434d0d7111e0c3c43147d180c6018444188811116221432c859b0a7e17ec80387628ecf15ec3b3465f89c2139c2608ff3213a197c43f88848cbf348484e8ff30162138429984c1016643743e8833f1caa21a432f839f21bd21a6449831d12051f460588d2109c2))) (q (q (ReplayFast.packedGroup 6 0x8fc12f82551b3e1b2c721450d83120384061802f00a61ae435d86bf0dc21b3436d86fd0e0a04040d9848b08da14dc286865f09d5095e0fd8039000e030c053806300c2017c007816702de05a43cd8e331baa367c6f28189011e08fc3848f2b04ae385c721800903a609c43ca470980be018c6ea80611c6639443848f13043e000435c8e750e0e0c048138e428f370f4401c470980c609ac13b82711c9e0c0471d442d800e03e402f805d028907ee0fd818900be018c0c58dd70072001c02e80f9085a151c0a3442d80be018c0308dc9018600bc053844507da0f2c1118dd300ca103c35d8d790d8a1f0a0fdc1fb0fed096610d8e0c83f709643e78039000e030c01786fb0d7a019407c805f00ba060c0fd814709d217143ec42d7801e2fc212cc5370072030c0d981fb80c6001c01c87cf02de228c1e58d9c8073018c02e800700be352467880e103f600e4686818902321b9437d825905ae358c21680bd11cd10b629b805d00c6017c6788189036605bc47342d78a6e0174031805f19e2062407081190dca1bec053800f019206cc0b3816f0f36332212cc05d00c6017c67880071a9207ec01c8d0d0312038408c86e50df61fdc6b180c905ae06cc0b3816f04b2332216bc53b05ad0966064805d00c6017c678818901c2046437486ab1d7a018469580a700a6003c047823f0e1234e412c8257086a10b46a087c104d6028a384c05d00c6017c678818901c20464371870900c234ac138902684b3029c007808f047e0184031805d1a56096412b8d1f1a82086413580c705391f0e0b787c284b3029c0078259011d201603681d70d451fd601987c3817a020201cc06300ba00e40a08d64813319d41784039807211b4031805d08e6182c6ab403980ba018c02f84c101f202c400d87f50132332401c8cfb02ca05dc0a3403980ba018c07c87f501323324053800f00721e6e04885f7011d00e602e806300be33c4070818d02321b8c36d80991992059c080803b0072355c68f80a70f35026602e806300be33c4070809919f606347b087c2813300cc02e806300be33c407080611a5602cc058801b02ca059c08086d90dba1b843638f950232354c04c8189060201fc6868d39047e09148298d408feb1304031805f1fd622c425b85070a32197c0fec8b309aa22f20fdc05d00c607f46b181fb079a35923e1c03302da04020fdc1fb09ca13a40fe87c30bde1fd2400c16f1ee51fd600f800f071a32da0fec1fb00ba018c00380f9003e003c0fe84e509d21f0c21d838d0e42355a3e1c7c30b8a16fc40047c3921a170c402467b8066123e05e860883fb07f41d9c05d00be051a0fec05d00c6017c678854b0a9a359c2478d6483f71fdc02e80631a92017c678800b1aca0504686801f001e358c0fd853b03fa19ec2738cb707223c0c43741fd80ba018c6b18d4900be33c40058d65028234340fd853b11c617143fa41fb80c6017424580b11ace197c16b853311c616fc47085ad19a62372005c48f0992133432f88e2800f018c02e81fb07661f0c447800702763382003c05d076223fa002c581044209ac06380050742001c00581fc911f1f0c1d9806300ba223a65bc06300ba240e45a8d570786358a47fc13b19bd223e4478d4891cf33243e7c0a708221f3c2234721814e111c2f68720916b0edc6ed47ed80be01741d88cee8fbb3cbc03247c387960efc1d981fb00c6395c09d8db888af14543af86ea87670ecc0fd813b0f86115c1df805d114633923e1c3b708ad1abe357843888af018c45184571b7a018c02e83d119c1115e1d9813b03f50ece45181fb00c60174305848119ba36cc1dc8db483f7018c02e81fb08ae0ecc6708ce7075e228c66f43b383f6115c3e183b3077a228c6dd47c380c60f4c6df445780c6115c3e18dbf079e36f23e1c3bd0772370a22bc06300ba1fb467041fb80c601740fd84570f8635246a683af1146351a3e1c0630f85115e03187dd08ae0ef41dc8e6a88af398c1e78e6083f7115c0fd489d87960f4c73f44578a0e018c09985510fee115c368c3bf00c601741d34457914e141c81a806300be01746868d65209e33c424788c083f707ec1df84568a9309c481244578a92115c36881fb00c622d447383cf113a3982473c063113a398a45ac6d103f6018c45a83cb114639fa45bc2711e4522d61e981fa9147029c2068cf5088d07ee36884570a9207ec3ee889d8266155a3eec06300ba35246a683b51a9507ee36880a700c601740fd84470fba0eec1e38cf51aad1f76053844700ba018c6b28cf5116d1f3e00785f11fdd07ee22b86d1081a018c02e81fb116e35920fdc1fb08760eec02e80631a3e018469580b3014e00742fb85e908220ac411e8cc91a821f3c10c87dc8f9f09141268d188daf185434c46d188ae152402e86d10dae151c09d8d4e8daf152422b86d10dae01743e783ad027613943058d468f9f1b4402e8d7f0a911c86451889d06f222d236bc6d10dae1522368c4570a921b441d983c506de018c39085470f9d1c8603187208da3115c2a480630da2151c09d84e50c16240c72d47cf82763992368c4e50c1604ec72f460b803e003c2cdc3910be60e3222bc59b0cbe238c47387cf0c16166c2a484570cbe0174368813b111f0ec46a346d191c6120436884ea88af197c031801f001e04ec3d4848109d6115c1c848698436) (ReplayFast.packedGroup 6 0x3c00f838f07da0e4423680e100c201740198053091e3402029c03300f2003c00f838f07da038405880a700ba014c0508d111a1e112c20f83590c46045c0318d0520a209540ca818d0326344c67b8d090a66095c34386950f0a160c68a406380c601843178597110d045e13582791a0a18bc68a403982820384030805d00a6007c007811700d200cc01c8d6b1a5e344420f8359031205bc05e80a107da0e3423684e509ce04040e986d90dc21a8410187868073045c1b7814100720fb41c281fb00661304070806100ba097c6808d2d017a077212fc03300f2038402e805301423414687905104d6107c1ac8255032a06340c98d1319ee34242a3865f09d6122c12b872504bd095e02e8053100a0c04681425580a60284019807900d2038402e86a904ae0b6436288051a120204681830111250286019806901c2062405e80a10f85045e451814101c2018402e8d6b1a5e3444665841f06b2062408b8d4504aa0464375872b04bf16041d04255801e122c24a82550cbe13ac1c282b6822f01746b5841f00de018469780e104d60b5c2458495022e0956272860a822f029c007865f09d60e142fa8092818f003c002801f018e0e3c2f383e4818f101c00240a18d8e1b143728257023202841cd8116813b13ec0b24005811e006c0d88141000e038400080a700c20174029825504be09c400283230312027422283ed080a0ec46948d3f198e09ac063816f0fea1b1412b409d828209c419180e10a6e151c272837106aa00ec390818900ba0fb4202829b013a10944008cce8537018402e80530536349408b8cc285370624070806100ba031c4008cbf0536333a1b8c18900c201746948d3f1abe09ac0638495084a1c42191c05d0762342a002c0010036023c12f827104aa06c40a0800701c2018402e8053000a0c8c20f83b11a52342c69f8d5104d606240638f4e864701741d88d58800b000400d808f04be09c412a81b10282001c070806100ba014c0028d0f1a5a35646a1818906aa00ec063826b04ae1bbc4028d3b060233f40b4903085af06240638710800b00041ac841f0362006c047825f04aa050400380a70f9e001416b8444800b050402e854709ca00140c481951a2500161ac841f000a0b5e1f683b100c201740298d291a16045c663400580c201743908d291a1634fc6af849500090a6e0ca8495018e09ac38842718f9e01a402e83b1198d095e37182570d9d097e0478cb683a7038438886cd09161b640e94257873a046212ac08f03f632da117c03302de07f605e8f7083f718c405384470bee02cc05382b08073029c00f800f007107763e18609083e0d6436386c30dca1bb4391800911560f6a0e9c10108da13aa00dc001077e000436880070036000424881b101f2074c0ee854b217a070c81a888d06261f320eec0a700c20174007801d088a07743f988c11162135424288cb0912190c17b8f5d070a216c0fc87f11102221446141dd80c6017c25b8fdd0a0e197c0fe84cf09a6238a0e9c0f90765006e00380f900be01740a380010da2000400387f701c202c4053805d0036003c29b854b206a35cc0ca8425092a002437581c30ebe1f3428a84ed02ca33fc0b684ef199a35b420280908363017404781b10ffa352a0d8c1b10fed045e019806901c206243e180bd0d8e1b0c37286a50d9a080c08b41b1885a001c07c805f00ba15340a5408f877e000201cc75d088900260ca849502310006031803900021ea401c806300020f444518e6080030004004803880030504000407f87960f4473e400b8bea0e3a004c063114e228c44e40018072001c031800b1bea023c6f8800104c2018c053800f03ba024a000c06300be371407080611bda00bc029801f001e361403480bb000206c4363807f010208fc1f682d71bd200240e986bb0d461b6c1b881011bfa075e236838c8363018c6c280bb00c237b401781b08003018c6c280bb00be371407080611bda00bc05980a70a7a07ec6fd819304ee0b647ca80010dd2086c3818de906460d04156823f04aa075c6f741fb8166029c0318347060237bc7a581d780c2018c6f681d704e202ec117870b03631af41118064811f001c031805f0016371407080611bda00e4789826b0d721c1c3708f951bf606c40478d850a7a0c048148dee811f001c01c800b00c606c40b380611bda3c4c36086ab04d6087c06280a7001e023c11f8313053507761e883cb1c02103c6fe41b180c6017c6e280e100c237b478986b90d761b6c36280c5005e014c080846d07a238040d88dfd06ee0dcc04088051b0a37bc0ee8de920aa01bc3df84051bfd06c6031801f001e0e341f6840f01023612005c03900c6017c0fd82570362002c0c483d11ba9002e01c8007018600bc031806100be1e6c7198dd51ca20384789821f04d61ae43ee86e10a6e1c140058e8b0f7a14320d8c79b0362095c0fd8039000e018c030805f1cc238cc6ea80e104be0d041a388d90e19097e07c805f00c6375407080c3005e02cc053801f001e0ab480783cb1c4239f4032838d0d7611b47b641b184ae07ec01c800701f2018c02f805d028e097c3cd8dd51bca40c40c480e1018600bc37886ed0dba1bdc07f830f0361097e01c800707a21eec03180611c66097c13b82711cea0c04721425f80be018c6ea80611c66030c017800f003a14340048e1703ea)) (q (ReplayFast.packedGroup 6 0x25c131c3e707ca0da47e5409784a6014c247849102f20adc1f6806f00d217d42f888ef10d61e0439d83fd06fa22ec18b85830fad01ae1298053091e14f403580d3019e154c06680d1015605e413182b707da025c35a8315072a103c416882706a20cbc2858848812f01bc03690a5012e005411e8e3f1a760f14722406b82f2098c1d082b707da024c023809520b601ac03785ed062a20c435a886b104e1e043ac84f704121134243881e8d6b057c2814263856e01bc034806d0bea17c4131825d11de382c2b9c86b0f021cec2b983fc8a7b094c029848f056e0fb429e83e707ca005c35a850d0c16025a35ac5f1010a0c5c3eb453d856e0fb429e86a981261a8e00b83e48c17057c28086098c960c2a1d9c3b303de07ac418453d82f20adc1f6806f00d217d42f888ef10d61e0439d83fd06de0df445d853d0122160e04783e682f30c540bc453d802e011c7f383e88a1b02ac11e802907c9123e02982530a0e0e521d9c7f903e21f7a1d3c4a11f510e5618b831502f20e543eb85f10f8d0e5615b806b00de01a41ca883f0bda20c443587810e761d641fe84f506de0df44138373103d0e5615b806b00de01a42fa85f111de21ac3c0873b0eb20ff427a836f06fa235445d837388b60c8e085848682f324142f8883c80a7094c15b806b00de01b419183950a0e0e9c02983b309ea234c0bc87330e723a9c3b483150a7a20f40af848f06e610cc2a181ad02fe097404280892056378a247c5070a3614640e4890b119205fc32c82610d1e0c6c79b442d886614fa0bcc32300de0e9c15b806902f10ece19182b700de01a43ab873902f33ecc1fd8373085214342ab81c90a79014e1ca82530bd60e9c283832300d601bc18a853d00a61ccc39c8ea70ea21da427a882702be05e440f845b0a0a176c808830910220c6c1978efd109105e6191848f056e0fb4216817906e610cc29f84c309a2208435a884282f307242ab817f01a642ba029c323091e17ac15b806f00d20ff4029837d103d014e0378069056e0fec21483fd06de0c8c7d983730bd601ac03683b30aae1224241819d02f2116c0298d810bb635f21cac253072a0e9a286c323056e0ecc28688b8874f0e9c2f5840f861e0c5440a43a786460c3c44a439584a60c8c15b840f06e63ecc39b87330e8a3a9c3a886090b060e9c351860b065e1a6c18a83948d47057c81f85010a06192c761830706160c6c2ed88c91e6a242a1d3c06b00de17ac1d388b906fa0824469815f207e1404464844d098611d22c1c323056e3ecc39c86090e761e443b487330ea210cc035806f0b06023c30585eb12163f3c469460b862a01ac03788491f9e209a2c1c32f0b061a6c0d686430c8a151476184c102ea1212304c3230a79174e32283048b070cbc34e83510bf6418229ec317062a1f542f587c689230c5c248440f84a6103c0e7855089230c543e3440f86460adc1d9840f085a12442f3850d80de01a4218837707f61cdc3a28ecb09be2322248c06f00d210c41bb83fb0e6e1d1476584df1189123e1d388310bce20f2216c4c1056e01bc034837d07fa1cdc39a874508f611d41688470881f22e42f58315103d0ece19184e30766179c2da85bf11e10ece2df8906874f17d42f588ec86e7237c2f5831510590c8e15b8323062a0dcc2fa83a700de01b44358fdb11e90e9e47b82b686e701bc034806d10920dcc7ed4323861e0adc18a806f00da0c8c2fa8815065e0e9c1d98781072a42342e943b38a0e01ac037873b0eb23ecc27a882d0a36209a1d3c69b072b19ac33183950b4e210a191c30f056e01bc034806d064617541b9c7810e7623a21b8c1c90aa5023e0af808e864701ac037806d0c7215842ad8395112219ac19786990d3617ec2e987810e761d647d984f70646236a15bc2b70bea17cc1b842b7856e22942fb831510610c8e28d88d0856f0adc19183730bde0e8618a883e86e70c8c1b8c31510310c8e2f885f711590ade18a82b70bee16dc3f742b78b6e1f7a13cc2c505d5094e13c887104a60c8c42985f7056d0c8e1b8832310ca09e4438825300de01a41fd87330ec221ac43685eb056d0dc612982790c4e21c2191c27910e2094c2fa82b7901a0a543f1429b9f5a3a7a13cc06f00d217942f785ed10da214c432886b0f021cec1bc83fc84a701a4036827910e217c42f285ed101a21b4432886b0f061c3c12981ed0fc509e63f1827910da179c14d42798fc609e440685f5053716dc43242798fc609e42e0887684f31f8c037806900da09e414d87830f021c3c39d825303da21942f988e910a50a6e037806d0ba6429c7ed85fb072a21f43328f1684f30c44428427184fe085212fc2dd042509660ed821284af19242cc42558512178430d42038a4a3fc20fdc04d022107761be903c83a70c5c18c8a54836316d405841938ce615942c940c7818e0e9a08bc0d70569031e1df88a68163170c2df8a2c814303347cd408f88b61402031c64d06be01862b7802a80bf077c767405382ea31ba01cc7e7043e096200dc4fb0a610016002801b125a07bc49e401b83d607b44aa40059226248c0f88914800300041df801b000a000445187ec8037017c002805d011e1fa4679400f8d6e1a2a003c0331001001600080070362006c0478005018e0edc0a0805d003e003c01c8391071e139427384db00a6228c2098cca80a7) (ReplayFast.packedGroup 6 0x236e1888a4891b30c3c18a8a8491ab295c1888b1891830c6c15c830491772d7445cc5bb137d22ce1878c028fe30f545608acd0fe205e455944b5845a12d2451c15106111436012823c89fb2b143dd8ad0896b0544237c2b906150bd623785ef04c60bd425a85f1118112d618b846f8be217bc13182f5148a0c644a642f58bde17b417a90bb096a098c23788db062e262c4ca85a1132111be2f782f502c213f419784b508de143418a85f111460c3c54148a3a17617c4451830f0b4229f2451c5ed0be20c3c53d450d82c213f419785ef096a42ec2f685f107aa143445188ad86222c5a451c5dd11b20c4412889490e4e08b430545dd86222c3a286c8d514a913f62f78cb90be201dc34e85d30c26143405b44b58cc61b3434b83e50bba0da428082ff0c9911ee116872688df0bd418b831908dd11c619785d288df17c42378a550d9a0cbc453446f8be217b485d88d485eb17bc2f8826305ea22e42f888b285eb228c18a88a30be217bc13182f5115a242c49689470be20c3c498846f12ae2512237c5f1197217bc0b1830f126213f4497865b05760df42ad887d08de11c43b787770d5a1d24226844f08f624dc26084b488e317c42f688ba88df0df42ad82d108e207742378f18925b0c5c451490b8be217bc131890b114522b62f885ef04c6228c2f68eea85eb17b42f883d5115a24cc18b893f125a251a175c2c520220ca433482f500be0baa4acc1ef136524ce2f785f112170c5c49948ad8bda17c477548a38bde098c2f683d5115a2434485837d04a21c9c1258247114509461be82509297005479d492d918a1df439a88ba921717bc18c894a8d470c4458244fd8ce601dc3f4901109fa1a8c0f28885005522b62f885ef04c624b44858313148222b452a89578cca1f5a456c5f10bda22b249ec50f0d1524d618c8956921b0c644aa490b8be217b45268a4f0b4a26620b0c161067a1404321869a8f5f1304463474f8ed61d3c3a48659089e143c3d749079506241618a8b1691ff2b9c47bc31516f523d6187895491e30c5453d48ef86222c4a402c087100923b633a8121097123a621d855291cf2e0c3028b7691c7198c34b48e1862a24c246fc92d0622252246ec3fd215a15d246dcb6b0b462dca46ccb250b422c8a46aca4d0b42293a469caa5062a2ce2468c315128922ce18b88b291970da486148c9898e134463648c58ac218142e748a78626229a461c3151549230618a8934917b0c3c18a8a72917700140ee42518efa1e0439a873b03ba09441fe48b992b20c544a048b5862a24f2459c31914a122c618c88ad949a16ec4cc48ab862a29fa453c319148122962d08b108f0722943c18784914b0c4c18b85df161d1e0e18787829147077485683fc913b0c3c4b6489586ba0f920b1c46902c61402238c6790f3e1dc43a1847108e9224e3228ec291230ce4337869a911f32442618c74911b191433e488786fa3b22442c2c5204522065b585bb138921f61b183e490e3192c183486f8c8a0c2a2e9c5d30d3521b6263897a90d717142d68a2690cb041c01547ef8a2613c23e0c7ef0f81216e2878c6890a30d744284853870e3f22428c4e7090521263a98fd290870c3c5fc483f97ea20c62db89e2905b0c3c6054821991a16dc50d481f861e305240cc65b063a1a3240ac5b316ad20460db80b68e572dbc5c1872b16c920160df817e90030dac1f5469f86721a7a25ac67109691ff633384b48d3f19bc34f46eb8ac2195c37547f98e921dda3e7cb310f9e2ce23fbc95706262c423fac4d10a161eec22887550ea61d143b284750fe70f0c29f47f19d3e3b8c7ff46d1865e1b423f7c317061e25c23e0c95d06262c5a384c7c10e111fb60a887e9865243323f3c31713291f3e3e78b3e8fc72d6429e8b828e571cac3dd47038f7a1c0a3efc31b02a20c1a3e3c5650f8d1f7677184788fb3054418d876d05720c1a3ebc2f90cfd1f5632b86030d151f3e59d853d16651f3619b82ec8f8f19942c947c39826180c60747bf862e1efa3e0c317061e25ba3dfc30f12d11ef618b830f12e51eee22890a88f5f11d424c83ad0a7d1eb626784c516851ea601582cd0f371194326479588a208243c8cee308e91e1e64a850b19151e164aa85bb12291e0e2dc896a8ec31d443b1475f85f605123aec01703f11cae2ad8fdf0ead1c96268847a8dd71bac2eb47218f5e19e22ebc5610c0a175a387c6511e111c3607e8ffe8e171adc79a470992b60c4c58a47078ef21edc34647058b662c52381c95f06262c62376c99701fa3192375c76d0ef91ba60cc80b68db30a2431946d18d3a1a6c33582548d9b198c34d46cb96fa2de45b98b47086a3a3a35fc5b90b6a265a35ec2890c391ae600080b68d5313442618b4a8bbf16ec4da4007817a001a2c1c0c3036515ce1df88b48a7b17fc85844f783863fd2248c0c11ed5123e1409046881f00cc7ce425f83c2097a00dc1a3003502760d1809c876700cc3e143a185f2427a15bc31d1df9096e0d487ac810702ec0414253807e42620bcc2f920bd025e0d184f880db177c769406b8a1a1aa2029c25300a601ac2f285eb074101ae029825302f201ac04b83b3074201a4036806f1b220adc2fa825b11de15cc6c543b380d6025c034806f0be217b412983b303ee362a1d9c5ed0be20eca1cac3e707ca116c1ae8486812f094c24782b707da)))) (q (q (ReplayFast.packedGroup 6 0x57c28285f307ca00a4680864514f220be1978ed9061220ae144869886db0fa44a084590cda120c2438829020e043c45184a10be60f9c18a882b105e21941b6802a914725041f4866d114525064a083229a8b0b1419c866f1a060bc24a0c94107d2303c1978a78981f192c1838a89834614ba098c64b0c860ce4182805f05e209e40988ccc92832504191494d860a01b4326494187d2190c451c87b14f1227e0808f1b036521ee197869a87d30fa40af808f20f635447798532909717fc43d47978bfe10cc3cb4847870a225241ac5ff08550fa61f48ef30a5920a616585690c99206e1ec853c8ffb0c5456846d185f21a121f4c3e91a8a206c368894d10520c544238aef10961ff42648ab890530e1418a884715d22bbc54c884b07b21ff421786191571206e2f68315102f16fc57646d1981e11f42f685f3062a2bb45638a9908660f6430c8ef31571186628488491d3d11f62608ccc87d320d41c28d4507d2250445185ed0886205c23e842f061e0c544148a77104a2b1456182eb0ffa17fc5308aad0cb6143c6ce447d87120e0c1c28c2f185a227c45087fd0bfe10d4611850f09923a6c74b861908fa15943328d590da1205e1c2850b062a360429e85ff07b22a5c40d88170ffa10d454486591b3b132486b48a38bda228a6c8c5bf1529362e2b08605203641224d6c3f71fca14fa41ac9411a8a26b41878315158229dc56282eb1aae17b453085f3155a2b0c32d8a8b0a1e17fc34584330f721dac29f84c1106926b64a08d4507d2142c2f6830f062a228c2f98d810bfe14f41ec8a9714e2355c1758a8914b6196422a82bb0d161ecc1038561152219941d048a3862a2b942e189ac8c6f18dc18d85d109e608b4451494187d235142f685f312820c546c2c5bf15851e5e3cb842a928325042df83151b032a541ec8a950a16110c6bfc42f1d2935f60e283509af34044339805f1ac532ee0858cba9adb0c545614d6b87b2337a6a2c9691a8a262a6b2c64308fa19f26b1c32905e609e2432c6470ad2159c43284869a8b32442f683e91abe35141c28443062a20ac567882f15a22a343fe83d908622abc2898e948ffb0e241c184590ffa13647ee81071ac6199c01582cb0c99358e2b28eba9a8b32446af85ed0be60c545678ad1151a355c1ec8d448c6b17fc1ec8ead0c6a173c116831b0c720c240a88eaa9abf17b418a8acf0b82269a6acc2cd0c99355e22c84d90905354e75c859887d301dc1f4801b0a62354605a81a91db135360fa85788f8f15943e343e9811e17cc1f4836906ba0c8a6a4c30f1501351e4628f350c6a31da6a2caaf1a871154289901709e134fe289868a94f30c541878a788f8f1f1c2cc8d3b851a18723f7c4550fdd344633482c5060a017c6884d1389ce333231ac5ff0b9e18d434644078f0a344c2034d31900a02da663c0f9129306b40be47f1858a0ce4183460b858a0ce4182440784c6101c64888c3062a22ac41d87f102be182c2808ed10c9625223f8c31511560f546638ae70fe2102c07c8cba9a5f19940af860b0a02017c35e86470b2934562f98262998f0c545528ac10fea2ba2203ccc7080d1b4601582cb00c5101e3c28d150bf2101c3688d2f0906139c6054d2f8c860c5445583a115cd34562f983e69a2711c445547fd88b21ff23a6c74d0ea9250618a8d128da31e144a08d1488e31b442384bbd8ca219545de4d15862a2b5c2d98ae4928317cc1f4836906ba121c18b831502162502689c5bf15c922ae18788aa999b042c2444cc7811e33323c2c785198d2afe18a8abe90b70c5455648518a16216a3c2c2f508b61e142f7885107c9344617b82789a1f07c40f789a68ffb13643fe4b17925e2c5a686c6730ade1932685c1f103de26c2684c5130a1631c249ac935149d257e52b831912bd34165b888c516d1340e02f830498db191c3218c6c8bbb17745264d0186160c1c143823c8f0b1e146634cff8cf21e7c18a875314f229dc74f8a7499fb10bc29f4cf7862a29f2679c1f1134931b6105859c916b1334636478585ea023c2f88785116a074e0e9895c916b1e1417a85f1011e22c618b88d08f0b0bd42f6808f116a1e1445a85ed0be222c2489c1ed139522d617a85ed0be2023c18b88b5062a16ec489493f862a24fa4c7c5b9131d33c6338864c99df07ac50f4ceb858a0cd418247df8fbe3c12462c605118a3c548244ce9858a19a43264ce7862a2aa2672c3151539338e162830c8537132c14d4ce18b722cd266fc8c51e2a2fc266ac30f11df23bc5284cd3857642523bbd0910eed33462278c6a914f238445348df83e207bc4ce48a7914e237a470c30f062e2382667c3171169333618a83171281332e1878a7085eb0bd4663c5ef07cd32fe5888311149d32ee0e08182996f1914107859c99230c545664c8d95820c545aa4c6996fa303e18a8ae898170c5457348c1841e166225ac4510ac2181432b88c5096a1df43d9876d11821a32499c30f1265300e18889709273070c2a945d7862a24e225ac56108a21d4c3bd8207041212d42eb4b0d8f722fc2496c92d16192fc630286570d152dce7d5873707ed2a1618a8ac493670c5456d49918576081c7e6498b862a2aea4bdc315157925ce18a8aee92d30c54569494d862a2b1a4a4c307065a40ba499c315150524c6187831514ed24be1888a54925b0c44525490b9616) (q (ReplayFast.packedGroup 6 0x92c2ea46e796720f6430c8b2f148a21643738b3f0cda1c943cf87531d560c440a8882f160d1c967518af28dcf142c42490a88d6735fc5908af916ca2ccc3598b4e8c1701b42f981670c161b9c3dd83150e4a2b145738a97150f11441ec84cf0f9f0ddc2178a868e4b0c3c18a84d10f9e2a2c530865506ee10bc33c879f0f4a1cb43a1876b07fe1c9429f85450066062c0fe47cf89a20c3c18a84510f9e1acc2288a6915230ddc21783d9150f11d41fb88178e721d1a3e7ca5b14e22a4c15d8655065e19e43cf82070ac22a4438c8d908f770c545688a8d14c62aec26986b386ee195435946e78c16029c6ef88bd062a2a9454e8a87155229741ec865509aa10bc33c86190f4a2a6c3b5866d0a7e141c43d460b814e059c3e786e7062a182c5628ae7152e1eec577460b861e0c54268860b14c22a2c563865506ee10bc33c879f0f4a1cb43a1876b07fe1c9429f8545006614440fe460b89a20c5440b860b14de2ba432a8377085e0f645b9460b89a21944285860a902f1144268831514b62a6454982bb0caa1fd42858fab0cf21ed43cf868b0b92081a3f6c5c90d151b9e05387cf062a2b445468ad31576194426983770d671acc7a0415382a61b9c35347cf9bbe339418a8aab150e2aa4328850b09aa182e21784ad9d9a19e2036c4ad0fe23514305815900d912b605384ad1afe17cc3e787ed102e2cac5c18b5916f61eee1ec8377085e1eec6c2cfb507ed205e2f68b8a8fdb2c845a78b6107b20ddc3ca87ed12591f3e0538b1b166213d659c83d90bda1f3a256c4ad12660bcc6c240cf82fa060406780928133048404c44ad8be637c427a87e91bfa054440b84ac9b0b0ca48354817862a17b46c2881709a237ea703c4511d55380600a8029071937ee3288dfa895b404402f87e902a20ca416280a7095a0c545468abb1bfe2b32256c373095a026227acdf109ea37f6808805f0cde358a27ac0a70be637c43f481511bbe0c545528a9d15562a1c28583d9085e135427a4df18be637f43f881511be20c541878a79115629c453b84d11bff0f641bb8794895b04841b9406d8cde0ce41628891218e01b429784ad0c9937f62f98df111b20c541878a79115629c453b83d90fe937ee7d68df588a241ba6f8c0a7117937be292903e9bdb24cc58b4de992662cf26f2c8bd1b89378e6738b3c9bbf0c5454f4ddb85960c126ebc6490ad234026eac4d517b53726183830907d20b2c4274dc5948a36ce1888b069aff35fc5b284cf167935fe26a84d3166535ae79a8efd174d310e0568d50970b1e146a885330f090fa603980191b790dce1f484cf09aa0dca266c2cd060907a600e81e9046e02da1f4c4cd09a60fa2427cdc51b3d133662184cd18b11f8e18a8be88f8f021c05b476180e60084680469f8622213a1f4c4c518e10dce2648c48814f3bcc34f80a70263139c46340a786e60e1434f85ed08860fa4053852d1b921f1c6e984350216139c4a0848502a2113432183a102621d942a181ad0306416c0668b89029e0bdc810469f9de60dcc1c283e90fc617b40538b850ec2042c6d9869e96fb2df42858b549283042c77c905b03011d8626a84c916950dce68983728947198c43d852f015a250223ecf430a1221221b9c3731de611f425183228d471a8c52144a3894617b405387610be624b434fcd6b16f62d645bf8b2b0d3e2d2a6b5c5bf1b85219632a865315e91d86321832f10ca21ea27ac53f0ec213d26a6ca4706222c22251cd6b08b641ec047815f0906121c6a8810f0a66128c4148d010c9235326b5cd130fc51f1e6e98d6b1afe199475f87c69aff2ca45ab8b7907b235fa6e9cdcb16b614245a64d6b96922ca45ab8b7917022dd42848d6a9b97143c2858b409b932d3c5a18b2116c22d9c5b18d4387b2350a4ccc9b5062226626e2c0b30479370e529831116293706680817d030200540e28092963b2c9c58e8b1e9b7f0c141a8827d1b7303441584b1d9e863aac58e47e38bda17cc0538b8517162dfc5bd8b5916560f643f14b8b8b7e17144e34b8596ca211e2df8b6282631d4c098831116262c147558b0a826329445218eab1491029e09880a707d3116c0af88470a09029e098838907060e141f485ed170a198c4638d65090213644148b8b014e367c75a8db911c536f6183830900ea0b326ddc07300ea0c226dcc0b31e06186a5c2c30f07d204c41c2810b1de636cc3c48a79126636cc2f68b85181f0ce43378c0f0d3536ce19781c103060d44068905a9b3f0b340158d9d82b63402607cd590fe12fa65628f43156d029e5c5818302fa416c0ad80a700550b3616582cd00552e2e0398f8e971306fc0c180cd028d04c61b9813086db19e432a8653171104c67798d1317d217cc60783e902620db42f68b8b065e35646c0c309060e01d4322882e9ab305642974be98be6303c1f4813106da17b4432832f061e24cc5f48b84981f303c1914b8b9716120a67fc89310f52e36197834e970b2e1432a8b8c981f17cc1f485ed0c8621ec22c813106da042c6898489171713044998b8b0caa0c3c5c6c315115633fc53b83d914e12e2e1878b8597162e145c48b8f171a1a7e21a83d90c3104c616283390cde1fc418281590d3e08f409881e48d3f0ce416283051a8a0a2434f88650a5e1294241494183463542451c22d0611219622c8c0e86db0fa41b6845b20f6) (ReplayFast.packedGroup 6 0x2c4a053c0a7150e0c5453847958b7a27aa23dc3d906fa3d043ca874702a21de423d830a979f0d7c1c74af195fa057c57849319262242a5bec8ab11dd2dce187890a964f0c445604b1f97be0c445524b1d86223bb242ac30f0d45150e538831516090fee53b81ed13c50796680830b004a00a423581e484072a741888bd8814f2a1c582406d840601b41fd80a70a86057c57e8dc48f2f3fbc7d2817e840701b410185438be61e5a101c20300da0fec0af8afd1259080e2f9854300da0fec3cb87af04051e5e2a1815f10aa310c3cb88550a8605e40af878f988614ca101c5ed02be2bf410187bb0a0e2c741888a4314a61e3c5234b1d960a2c54584878f8866113c29f87650e861e3a58bcaef1ff22ada586cea90cf101b62f9806c92d3194c7d7406d814e01b41fd854312d22bc4496496992d22bc60bc84a292d325a447749a189821baa4b4cdc512162a1c351484b851221267cc852f0d390ffe5498311179d01b61ff806c8fdb118c32643ff8be60ffa27ac5130ea213ca1ffc4f507fe0fec35144f587fe0fec05384f48f5b133c7ea8eca8c6b2f9c1888aac89eb24b4485845388a637121ffc3fb014e17cc1ff8b6716422ccc5a7837709ea130483f87ac89eb2d847a087470e821de475387510bda18d45b143ff919e0ffc5968af1163e2c6c593850b099e17b4594843510950ffe1ff84f508a7133c42443ff96b62cc41bb842f099e05e45a08dcb1df63b2a1fdc0a707f60ffc2f9845302be25a429ec6450fad114e1fd83ff152a26840538453062a14f45608aa515d2142c3e7c377085e133c3a7cefb1e8114f64d080a707f60ffc22983150e9e2aac54e83d90a7a17b4553474f950e0c544678a61158e196c15d874f02f22ab23a7c4cf06ee113c3a7850f21261f3c3dc87ec96071d543a28f40952b0be469049a18be617b418a8a950b86267a1ffc54313420ffc57cc15f1a4220d446343ff8a8626842f98453014e0ffc4634ae1819e2b2e025818087ff130418a830f117a22ac53b83ff14e126862a189a102be215462185f30f2f2b2c45686450f2e19fc0a0867c9597057c2a188550be60b143348d01002a1e5c06781330cfd26862298315061e23644558a770be629c41ec853d0bda2a024b4cdd71a023b1400a8029071a15e247dc5ff1031235645680a9033642ba456c30b11f60c1a42cc7591619114e2a180a708a617cc53c8afd02a2057c46384c1062a2a345668a9f1bfe2aea41ac1411f7120be19c8d1088a725a42a1883514f217b42f982eb014e324418a8a8d153e2b3c53182bb0cb6114c55d88550a0e296c3da882f0ac2337c3b683d510b1114e1ec845290b3113428248358a86029c0af8a7905d617cc6488ddf062a2a345698abb14c60f6415d845388a620be4ab8aca8d6f09f4182454380da057c1fd854314aa1adc57e88ac8d6f01b40af85f30bda0fec2a18b7f16ca2cac2198b7b14aa2e0c42a85ff0a0e1adc3f48b0114b61edc3588629052a272235bc3fb162e150e053806d02be17cc2f683fb1bae150c35b820315fa371426887bb0a0e370c35184330a7e35343b2844f0e8611dc23a80f906de033c0c080490af11eee0af82630a051ade2a180a700da057c2f985ed07f62154283882f0fd21eec268885911aa1adc5968b030866195425646b78ca21adc41a48d58fd22c9c5de8b1c90b3057c6eb8b810ca21adc5bc8f0517e210ac18d89a116e920be2838797035a235447786a31b8610cc6ee88348f2f310c0bf90af00e202ac76c8f8100d61c7a2a1c0a707f635fc036815f0f2e2bf42a187b50f420fec3f48ea315f11e5e1fd892c8a8701b42f683fb16c62d8442a882f16cd0fee2f980a700da17b40af88590fd22bf442a85070f2e1ff418a8aa915ce2a5c5778aeb14da10cc52d87b30f721cb43b5853f0a86130c0d68ab702fe118403c850507aa0fea52dc5ff0cb61a2a4d0c309060e17ec02f864b0c8a167443e85048f2f029c036815f10b22bf442a85070fd217cc2f68d5f062a26842688b7315c21e5c32a86790f3a1e94753876b106a14fc2198a988f2f296c3cb8a6e95c32dcc6eb8a6b15da195433c879d1d4e3bf42158bf1063617ec5708309060e017c322859496e72ef45728a93163b10cc25649a1954e17044d04afd865e360242cc85912652bce19f8ed8952303e40be49b986ee3b2a449c3e50a0921662f6830f062a16fc540485582be3454281482f8a0e20d2305c4d108a22154578860b0caa054433c879f0ea641041eb8b1c8f772cec2e089b88dd7141c29f46e782a2252236fc2bf0d671b7c07f460b912620ba303c1211a8914462b28578896b08b4237445388a212d411686ea80f70ca485f406d8be6182c0538d7f00da1acc03d8b2b167a2d645bd83ff88a22a4203dc60b0be6029c03686b31afe1b9c3dd8b1f15ee29245aa8377085e0c44585807b16b63a8c3cf87a50e861dac765853f16820f5e28382db8cda21ea03dcb1f085e0ddc430907508ea3b2c31c863d08a621641eb86550cf21e7c3d2872d0ef61dac1ff853f00f6092c28885d10c0e1a2438882da90b30ddc1fb8fbd0e6d1eee3dd845106ee1f3c7a083d90e9241cc57e484988a20ddc21787cf1e820f643a18b7d1fa51eee2df85ed16511b9e30585f3014e01b43598d7f16362cc459c8a45085e0f6437386390e4a1e7c396877b07f6))) (q (q (ReplayFast.packedGroup 6 0x2d0a175c2eb0ab61154289892d198e2362496c455062a2a3453183d903e63e1a46cca4b16422ccc1ec837d09e209443aa87270e6a091c81e43a18a86177425182eb014e17bc3c7855b0fe6236418a8aaf14c60e8456748d996c616dc4df47f393162d3a3c7cad3062a2d9a3b8c65908aa144c81c868e8d9700946ce43a18cb2115428983a08cbf29e449645438a8605e481f85070cbe11840af8667080e0b146f785270e3e41b457980ab08c2057c333840720da13841ef887d07ca12ec00b80cf01261e3a1efc15f07be1b2a2a1c15f00da177457e85428d03007405b45dd814e29e4053892c89b307bc67941f3857619843b640a7814e05e40f943a1857633f20f9c0a705d6177403681f303fa316c46c8851059e0be40e08353069e0a0418d868f0f661d0c3a983a1062a2b5c5588f431d3e05441ec8a8f0bde3b4415843a1968a3d0c0a8817d01f2042c7ff8b34859f25ec5a841fd95ba0c545b841f3814e0bac2ee806d11b214b44d282cf0fe6142c0f982f903820d3c18d8b850f661d0c3a984d9062a2a4c5598a690cb2115415d82070ab22b7c33283a10d022a94260837d1e8107ce17587f30a160d040b382f903820d3c1a9832d0ee20c544ac81ef03e60b446fc8db702123ddc6e881891e8e07f46a78d9b01ae024a4acc2f90a1625623b8c2f903820d3c18d850b05d62bd434787b30ea61dec3b8899b148e423c521499b83da091c4db83d90e4d1dc628582f90ee21e140fb867f1c3219941ec8b250b4a26da3f9cc690ab61fcc18a8ab9153229bc22a83d90576198476e8e9e8fe7156c5a68a57165a0f6474f87550eae1cd43bc85d5048e40f40ee836f1a262cfa167c9a50bba029c17582cf18d2142c17c81c1069e0d4c18d8b850f661d4c26c831515663d0c0a88ed11f2d13665a38f4302a23bdc26c42cf8bde269405382eb0ab62e8c2858771059e16d45d2477185f207041a7831b0a16156c1758771062a16d455a8a6b1672196422a82bb20c51dc617c81c1069e0c6c28582eb15ea1a3c3d987b90ee21dac81e868509821fca167c31503de0b3c4d789a31336196459b4cfda0c6296a5d2ca5303da271a5d1c8d9134a177429680a700da2e8c5d24cc78742190c45e4ba592260be44acc1f71c29244e4ac8315122525664ac8a56974714246e9831515712e1679a8efd17452ce679a8efd1749269646c8b19062a16f44d24b198b7a26f2443c4c3110d2be617c906a926335b45ab48d9814e1774036815f0a872f64325876106160c1c680832d003a150c2fc87bb170a1c7a2a1c32d02be3b4481744d9968e2ce4229cffd198e3fe21a1c8051e2a1a42092d0150ba1029e4d68d050bba04944988343014e21541878311163223bc28583d908a6337c26c8f5d149d029e2ee8d05126204941a188d90a86029c57c45438a86142c58983d908a6337c26c8f5d197d0d0e67e8d311632142c187831111de35341ec8cdf1d3e293c3ac87531eba1ee43b284c11e6a0d0c2a04d3190aa33f2697c2f70cfd33f646c850b0a8634bc53a8a7f07b2337c74f8a7d0ea63d743b284c119f934be18a88ef1a9a156c1ec865908aa3a7c3aa87570eb21db43bc87b90572175480c8f34926304944984d0580da2a1c2f78d0518be17bc188830f14a52bb6576831118353416697830f1a0918de285855b0bfe1a4431b868a9a5f34bc2db899c9a5f0c54682c5b7133133961878dc298bf339458a4b1986223cc246cc8d91631316e32c865b17412cde52d845520c52bd632c865b15e922f608584e709091c1e38388058ab6174217ac6051e4904962ee815f05ea3544333906d207e11842938505080e21f41f282c5002e2bcc06780ab012613840bf812509751e3e092817e85eb057c17a866720da40fc23085070a0a197c1ef84070d9734c41664407a0b2340217ac15f0bba1e3c0af85dd17b2192c680845b100a0c1c18d830b045a0074226806d0a060f5417a8d2f04aa112c859817d01f2101c45e8c5b099e1b2a45ec15f0a0603e41ea87270efa1d1445e84cf08ed22f645e8b3698b7341436584770e8e1d043bc8ea71a8e2362365cc5f118a316a203cf5b080e1b2a6a8c15f0f1e1eea698c1090116060259bcb3f1672231459b4af182be1d8445681b71aa22bc25ecc15f0f1e3f2a578c5030ed3102c0bf45dd95e21da42f7806d0bba2f641878ce497b301b43b485dd061e0c545ec45dd8bde17746e14d1586f63d022eec5b50bb9339618a8a8099ab30242de89ec97b316d453d474d8ec234041858307003a0a1c19e8d3089371d3424d420984122df686085ce960700a4235476995e21da24f5cb0320811da63b489ad80da2a1a478c30f11e11da65be89eb00da1da45ec8855061e0de42178311121629140af8def08b6023c4d68d4c97b32f6445e831514ee29c40af8def08b6023c217837914ea26b6282850713592f665838b0b160a116c047815f1bde10bc1bc85050a0e2c244d6c3d5099226b23b4c76910aa10bc1bc83d907ee1ccc3a883111d3e0c3c5238a45163b136446347698ed22be645e83151de6344c4a08a7114ea054421784c908f926861ec83f68ed32c14217837907b2168c1fb85f916221ce47ae90bb0ed22682543cb1d11e22c3a4f5ca8713d60c3c57c890a950f27ac543831515f229da543caf9161527ae0538855150e3352053c0a71156) (ReplayFast.packedGroup 6 0xcac77e80b70f663b440e2872d152e05fc1be807907f90b060538ae715de0b0456284510a160f5c0a88df50eaa1d5c3ac87790f72362c57186b31af229b2359c2bb0cb61db21ebc7e9060e29b418d82bb0cb6418c77e42c1814e21140af830706163b14680831b00be0b040f4c15f0616079c0148307065a118428281e91da20f92160caef162e2adc07c89491ff90946123836d001a0b0416282b90c96029c1eb8315014e2dec580855b0cb609445ac84510a161db43aa877d0f6a13c431b84a387b219545bf4251814e2dec2ad815f1f9614142838c4307aa128c1288b2a894721d443c8ed10bde02dc5bf832b11460afa160c24706da029c00684a3058223da303c31b1df90b0605383d70ab60b04808805f062a1fa40a89011045a2d646fa87570ef2174447386731ac50b0605383d7062a029c0368b0116b2142c30381511bea0b043ac831b0f720c1452d822d16fe1cac1ec86558bde2caa303c50b060e0c6c77e87b30e86133c68a44a387ae0c540af830b00be0c1c18d8d011d8a1d842518dc101f207047fc817f169601ac38d44a382be0c2c0f38307065a3b440f443d7862a2e0a123c0a7048e1d32160c50b1bea3ce477e42bf8bfe296c78a85d0801b01b40068713057e003403682c115fa05440af84a30e4a13443038abd14ca19547d786b307ae2ac2392cdfd0581181e26886070cda21ec28386b30caa0c5457d46b389a20a6c16746078c0e2eac4b48ba08c0f19541678faf0bbf0c545a244a380da00341d0caa1062a2cd2160c00d00da3bbc036800d06220c5458742bf801a090e053806d022b2b6c18a8b6e801b00343368def057e090c08a82c115fa0cbc43d8f9900e605440ac85070c0e0e845668a4b1576298c2ad84510caa0aec76f43a18b660e843f9831510c50b0632f82bf801a37bc3368167022a090c26885df057e0b0457e887b0c0e3e64039815102b2141c35990410eaa1e842d086790caa16cc25146b3904a1fcc2d98ac28c1716cc52942c18c160c3c26886070581182e2d08a4f0b661c6452942bf89a20cbc19c82bf061e0b0653f8a7714b2156c22886a2857f13445248a51101a202451f84510ab61954751879f0e86081c7a08477057e0b041ba837f0d65177e12185df0c160c44392460b8bbe0454121800d1bde19b443d86071f32141c18a8afd02b2054403984d1102a114482089eb0eaa1d4c1be87a10e8a1d9430584770a8203e40d6835103060a0c0438679016e1954426481590be1fcc40a4725862a16cc6e187191149177e188831504860cbc2ef4243801a029c392824314aa24cc422884115fa3e640ac87f315d616dc4d842438486091e188885a84870454006872510ae1144053866d15fa21ec7cc807302a2056428384f30eaa1d5c39a87790d6217ec18a8b7b10ea156c10488050fe60f541ec824704862dfc59585750c52167c1b7842916ee105430b87c690b7029c4824857814e37bc40ec31516b11c96053832f0e4a1d364998a548e4b029c188832f12091c164998b588dcf22ac5bd44a394d61c64533429b9f5a4102128c37d04a2175412384a2822b0034336836d1bca2bf4197807302b21a6408a881d0fe616cc5534115862a16cc42b87f31675003600688d9053637f400681150dce131c22787050e4a0c5453147258d46156c6484705801a22e4373c0a708472b4418a8b64822b003454f8113862a2cca006c29b1bfa2bf40af8113022a134400684230dce0c5455946e78ab6216c22886a3062a297a351c6551321108e2688afd02be05443298faf191a113c329855b13220c54530400d89a237f457e815f02a20cbc432800d168e2d042ad84511f9a1d4c3bd820709e60ae428383050d3a08b42fd85d0801b13447d78b5515ee156c22784d1065e21744308ea30f3e1d0c3bd82071ffe11d415c82bf01ca0df41ba837f060a003411687310ba2175421183da822b044c14d8dfd15fa057c0a880a702ce045435186df862a2ada351c44f0937126c2ad8c0a89370c545f4863514d904565a58b5910ee21cc5bd8b010d52113c2848f430ab619844f5849b0eaa0dd41bf81150e8a1db436f8ffe82270a6c6fe8afd02be05441b6811311ba230c2ad8315153a297422a8f430c6b07cc3aa411396622cbc22a85090ca6132c7a1849b0eaa044c3d08d450e490db60538de28537197c14d830f1bca0a6c1b686a3181e219435184d10622292451f8a471d46142431a879f0f4a03e43a9876b1e861b9c2a046a3861e1344477815f0fe221942ad8311147e291c751844f0f3e1e743568743057211d43a6837d0d450db614d80a7126624ba14dc92d1bca241c2688705181e0a6c455855b062a29d452c8653089e0aec103879f06d90a6e589886516122c2c14d83d90bde2c12496c15f0fe2379448384d10e0a17bc2ef831514ea29fc52c8a710ca6113c2ad8cd28e0b1c1418a85b31501241e053890691bb0c5454d474d82be1d3231ac4d10cf21e7c3a18fff08ee114431a47f38c263b5c6be80b68937126c279478f8ff240f23bbc5bd13b90fee5e48be707f60df422782eb8eee0772053c06d014e0bac389cac9062a2d72175c0a705d62b3418a8b608bbb0c6c3b8454381461c4c28a44a384962372175c2eb02f217721d0c31516c509e61628d0304f10bae2a180a70bba128c1d0878f0fe60bac46ccaaf062a)) (q (ReplayFast.packedGroup 6 0x340476a868084c72bc41014247867a05641834243978a2f7c5c38bd71d56156c31a406d8676184c34c401f801a1d8400f806d03922bf4197835102b20c1413e823d002a00740fed04b03060cbc182835104fa0d3c7a881538276155a043c311182901b6036801f010e0c54455815308f6332a0a9c30f14e5021e0438a51148a11ec2de899e810f021c1888794810f36cc23d83110eed01b600f806d0e0a01b44178087062a2b045308a9d155a2a2c2ad82bb0cc20456227909481f73efc2ab408780da242a00fc00d0ec207f400f80fb03922bf4197834f06a20564182827d047a00740478557016e021c09d818281f7198c499401f80da0034365824703fa0c5400f830f1025007e00685ef0ec21b2c03681e5003e19340ac80fb06760c546a4811502a60c3c2cf8a7c83fb01b400686cb048607f4123c1c9065e0d44182827d047a00a423580fa8487198c33585ef16ee167c5bf41fd80da003436587610bde07940ac801f01f6193419d81fd1016294c08a81530b3e293a0fec00d0ec21b2c03681e5003e03ec19d864d0bde1a7c6e18159001a01b43b0811502a60c442cf8b1082a700340ac856f1b3e022c7df88010306013c053412588a21154624411586be0dac05340fb929a1a6200fc1590c8611ac00f835f06d2029c059c33b10560c12053c08f0f8e1052047c43d016d01b6006876102be146c1838d0102c21ad419d801d04c63b5405b406ba1823aaa006c0fb001a01b4389400d80da03ec0068ad7062a2daa006c1151de601b404782b9014e03ec00681fd00d6091c16783a10a16114414d406b80da029c07d824700da03ec053800d011e07f408a903f0a0e41b432886790c96057c282879d0f4a3a9c3b5868f0a820c6c0d683091db205fc059806a822b01b408a808f0c8a0ae432580a701f619540a9874d04860b3c0fe82c10ca2214433c84550f3e1e743a9877b040e3a9c0928e9e82a703ec036808f0c96045432a80a70c8a1d340fe885102a60b3c15c83a10582113c14dc6510cf21fd43cf879d0ef6081c75381258b9a1724092408f85363bcc036829b022a023c05380fb063e132c160431f859e0b04329849b0a12115431b81fc8583177c558429b822a0b040f4800d014e03ec03681fd048e0b3c285865105360e82160c0fb00da0b04053800d02a607f442882cf063e194459a8b45089e18da18fc651062a19e45508ab1089e13f2160c06d01f6029c0a9800d02be0c1c18d81fd0ca20b0418a870b15610b0659a84531689091e26883a082a723242658c44822b03ec4d640a780da03ec053811481f7054c12380fb0e41054e0a98247814e03ec2114153917203ee160864b01f6054c121c4c11de1054e160824701f6054c1218395058a059c1ef8bbd11560d0418a8ac115d220f441c8a690a1619e43ce87a51d4e1dac2158f050a8214fc18f83210192107478843df8582091c07d8153072a19144558ef30e99090e0a98247014e302a0a9c247014e1f7c5bd40fb848e090c07d84d111a503ee16082c50486091c0068bbd02ce1f8c1ef831515822ba441e8839154a29a4228850b0d4619e42ae855f0f3e1e743a187531d4e3d0423b8df51e0a0dfc07d815287bf0b041238243001a1f8c3258bd920da192c7e5850702be14141628bbd062a2ba441d86790f3a1e94753876b1e0a150418d81ad061205fc035c3df00d5054e0c781528fc7091c12187df80da22023d0ced706a5091e2dc8246872b192c0af850502160e52123c2471de6090a396c3a30b25091e121855b05820b1415c864b014e091c32a872d14da2adc562866108aa1db43aa872517d11cb605382c105720b142ad8243048e192c32a83150e591d3657e8d5910f51cb65808b4b0cc22d6422a876d0eaa3d0c392c15102163cfa32ac15f15fa2f621cac487030210241ca42c18e4a195416080a70ff91cae338864d00c315b403047258caa0b04390c5bb062a269a047c1e9011d1c6e0af83068cab195416088b88cab0b040538b6480c719c4031463789fa19e22eac30f062a267227ec79f0f3a1d4c75387df09e5126e329849b1d85128e116877b1009126e0a88fae85370f5c18d830702a20a6a1ebc6510e410b062dc82431de60b0427680a7048e126c6fe90110fd2017c0a88d630ce60f5c28584a309fa1d643f144fd8f720c545738bf115c5128e2858b7b16962ddc42c8f4289370b0405384fd0baa054424d850b16961dc47a1831b0eae0c143bc822d09451756285830706160c6c1168d6b0f661ed43bd84a3062a2b9c5368ab70ab6115435944a396f62c042ad85d5057e128a27ec2470582090c05384fd02a218dc0a8849b8dbe13b422a849a8c6f2dec5a58b830ab63d0c1978757060a1de408581c1045a17540c183d90caa36fa27ecec307af25cc5c142c1814e0b041eb836d03d31d840af8ec51a020c2c02f81e887af090c053808f06db207456242c184863bcc05382c102be1c12047c15f011d0b0612180a70e0a023e183845b011e2f64349840684a32f941888aaa8487090c0538423014e0db4006824704a22bbc52a8ae70ab60b0432586450c920b1453683d7158a114435987550efa1ed427e863707b22bac2f78a9687af029c573855b108a2bbc0af8fcb0a0a141c62183d519be2b8c1eb8ed906120a24116805f057e167457585ef10f90f5e42288410636) (ReplayFast.packedGroup 6 0x41fc006805f09ee0c8417a405f801a017c57841299bda1ebc00e401f8ce2165200ec01d001a007c0dd85f9058607240948557088242bc0af8ef302e906ee09480fb801a07242ab8551081a1044190848302fe192c22d845901f60cbc11b401d8b720072094c4e50019007600f831f07420072036c15f0a09007600f806d001a17bc00e908b021e0c7c22c84831bda199c5e7401d801a007418f806d003e17bc09481c302eb00341ba855080db01b46f6412988b6057c6808029112503ee29a81fc80db007c036864b117901b618f90b5001a17e418f801d003e01b407d908b1aae05d4206855681f7003400f831f0bf2007403681fd02be056429a406d801a22b462181bb0251007600f800d063e0bac17f801d0c961914165848500da1a6411e862b048e0c2200ec2ff003a190c778401d860a1d84006806d0d3208f4315801d01f50bfe2f783710c960bfc4a0848286e30cf419d800d0ec233341ca848506e205d42ab8cf50e510dc619e833b001a3404203801d0d260dc42a74395999a00348388339067a1b2c09185ef08fe070c0a38b892012060a175c31f001a007c2fc8395046e192c242848310a60e042068dc9048f05d42ab4237801a1d84123830505d608dc14486990c86120c4298381109d0bae175837e83fb07f40ba8550872b007c2fc831f072a0e863258ef0872b0cf419d800d0ec200041bfc08f01f50dc6220903a86bf156c2e7431f801a007c2718dec83fb1224206854e814f00340e4832f06a22bf40af8159210e0c1413e823d002a007401481fd210e0fac1c880a6858700340e482c30c8a0a1a175c01d04790b0e00690870392091c197830506a20a8c11e801d1dad007e2dc801e85370a0419f424386721c62101cce518bd07661878b8082530a6c0bf401f801a007c32582b90c8a0b1410181d90bde37b40e482871bc6090c1618c0b0ab62a14228837b0252424c0f88aef0cb629b2161cb2b16f62c045ac8b8306fa156c228865b2125090e0af85051972421c0e4815f1f96147485787a10882090a143c32f06a218b434c42518a3e42ea0ecc01f040617e41438de304a2302c00681e703b10a6e2088552850f0b1432282b90c9600346f681c904a2339c143829b181600340e4855b063e0b5441081250d5a18fc3a0875908ee03e40c1817d0822054483b83708537057c3b48504850f00340728afd10f6141c0a88a85024a0b0a128c5b516fd080e00684e9111907a62748f5c81cb146c7e5405f8c96057c282840b20cd007e00f805f01ca23fa0a9c32f1f050396006801f02a6017c0f380e506da11ec54b83151655039600f805f01c9079e28c903e82a7007c02f88ff1bda07a40068de302a610ec0ecc82106f616d40948aeb03e22dfa0a9c00d03923d4a094c78f1e8103962de8a0480bf21fc006401f803e03940ec805f040604a40f38c79187232cc645844f06fa144c23a87410ea213cc0a8815283cf00340e4855b04a20a1c23d837d158a31ac0f38b58850f30bc6128b2b024a144c32c835f00f62e5a128cc8f08f630fa121c8350aad04a6006801f01ca076402f81c902be04a2101c01f01ca076402f8c4918c630842ad815302a2057c628812507b23aac3aa87570ef21c9c1169011173607cc59e4153801a0724094cd01061637040bf801520963fbc0a9835280bf37a402f8705025211ec3734129952e0c445e9405f82be080c456800d02be340400a80cf060e0c2c143805f005200743b087bb03861e5c2ab83e5025204ec282864305dd080e006851d0f75076600685f903b2080c0ac815f05e9080e00681c90ec20c1c680832d003a0be43d041d983b205440af8203191a2c7c634824317da0c44559424388a2144c27987550e8a3d041be83fe840707640af82030486094423d8855178d09465eb83111535090e0ec815108aa094428982c30486177468842438a26115412184f30eb21ee415b831114b9090e1218b0684a3094423d8bd506222a62101c20316e60fea0f3c44f03e20baa0ecc00d060e340418588d503ce3a9467440e5803e00340728ded0392076414d843b0aa60dd629a832182b2310a14dc8ff1bda0c7c190829b156e0c545a5435f83e60aec3aa863f09e61d240a88a9108ed0a6e32c829b0bfe0d06575831516fd0c860ec836c863f16d465a42d58cb2196c5d341e58b7a2862072c00d01ca13b40f282d502b20bd629a84f685ab00340e4817f08220b3e274855685830c544d741e581ca0b042f78b1f03ca193c33282d5059e16d457242cf88a20bd41bd815108ea0c1c188874106361f0c84b41e5963e114427681e502a20b5417a82cf15650bd6228837b08ea0c443a084f517d90b5660b831115d10b3e28982c386f61e4427942c18bde03942da82c10c9e199457682c3156a0bd414d42c38622168c60842c18bde03942da84ed03ca054457682c1156a2a043b8831b063a344453542c18622335214dc51304c61a2c0a887b309460c2a131c6590a26115481c868a81cb17bc07281d90b6a24c20ecc15f060e0cac196829a81cb17bc13182cf05aa344418d8335066e0a6c1608b270ab60c444118827158e2ab456185ff0cb2113c34687b30e861dec103847508ee2014187837f06ea03940ec82c30d4d0b3e2f78af105820c3c2f788db058320c45fc426384c6344419a833704060a6e3b0800d02be))))) (q (q (q (ReplayFast.packedGroup 6 0x1d403980650616095e3228256861b19141864127824e107e052801100cd0f6e03a80730672338a093c127076301d40398f7e824f1da423b80af015a20bc09381570b0224046dd87d7067d055e057807500e6055c31087010c3d055e0578021042e01dc696807300ea1fec69a857d11f21c042f14127815e008410b807700ea049c0ab8d2d0ff634d42be88eb11f217942da88fc824f049c0abc58111d616042de87fe824f02bc010821700e633e41d88ced02ae038c66c81271a4d055e0578021042e01cc67c80771a5a36ec34a8d3309de06440ab43b1815e008410b868707b61824699415780ee34b41ac841f00e633e4011801102ae1bd439883b087b701cc67c818d00ee34b41ac841f0046004424a84ef0a2e1d6c39783b187b60ec41f6838f1a5120be322847e8c3f02bc03b80750c3d1fee69185cb1a691da603a807310de1da2380c649061516660b581b28a93183c83c890e849b330468c824d1a6d11de3fd84770e02166433585490c131a546dd45998e0218242cc80ad0a6a19c43b4c0af004211fc32482c51181182603a80730c111c060398cfb00ee1da22a4c0751a7201dc6b08d690b26172c2b5890888ef01c405780a5002201d40108549119e07e468f84771efa099223bc071199201d469c824908ee1f841138d408a9315ec0578021041e34ac008882f00ea34e410e85490e0222da2a4c0751a7201c42a48cc88ff720d42d180af0022008441887fa8ed3140c3b488d6907335a42bf8d2a906b1ffc0578011004220c61088d2b043a20be0fc8d1e8f6314943d840839e8a020a08cc0e1032a0462415c9bf16ba07b4525482780a23da41c848259a1e33bc564482386a20bea410c15f0fd1207620280d3088d205e0e48550902b08d480848138d8a0eca408c0fd165520262208808901b03f4490480b8b4628ca404c1cd0aad177e0ce819919fd0c0e19786cd0bbe3b9204bc303012e25322efc5df171920062508f5a8ffb08cc18547f5802a3d8a3f9c28b05be4312211c423005511ee0d1847a8ceb116433a812109751fb627284888fc703840c4889e8abf00fc2af47df80923fba3eec4591fa1135e84584d70f8f013c24147c39d921eee2278eda8f5f115484140ed8bfe1742075c0eb01da14023d0c16f02d235ea3cec4e30cf91e563ca8d768f373ae400b80668f2b368c0b58da48b5f16bc3ca8a2d1476167c51941f1945a27240f889b08f2f07ac0f68b6e8b5f16bc3cb8a2b0b4e289a3cbc5a10b6628c22d7c5af0b76170464d47958f2a328c2d58c9c8f2b16942db8caa8f2316f46514065a13602da018c03100c91e3e147861c8eef008c1c7477381ce04623b4cd6709de3582032c22500c9069e06f844681e3422c272814f0aa2051c24282f3034e03c4091476189ca155a3a8c04303f21d362fa81f48e4f2594490820113090a160ef8285041d0ad606b827f05691c861b183aa8e3b146c280471382420532385ca970b8a267a347d0630d1d1c1632586450971145628a81550dde1d6a373c0dd0c651b2e2b585948d7b130c3b988171d911a9e16884788d470c2403a85e90bee3b6234fc19900e63e8a01ec357007a1a9a2c1c5390316160a077c0ef01391a4e06c854708891a362f086bc8d17057c43846798cf20bc2340c6450c863ec233cc31b07ad0c9638e83248933113c24c4667858a3eda207c0bd081d19560c4843c8c7f0a9414f80b68c6f198c34b828f0d9918d633586170d31148e29185528c5708c418440b38d320a24059830901e60592309c4e50909182e34c869b069e177e1a682832085177628d85528a8306bc2a045cd8a163bf22e4c0b50c39166603980770a09108e20384228b1b0484476864b1fc10fa60398075015a02bc7c083e88abf0334049455d8b1a193228cc1c9030513f6228847889ef19cc2cc44f5861e2cf2279c19b02f5056e015815b1b79046e33a87ec8207040c08d44a3833622b2190c1f503b60c8224dc5191fe1018e22c8062892319c43cd447f80e601d418541fd83fa39ca23dc1a9060d11de05280af055907f674386891d1105760ae81fc88d71c7c281431f863e42aa234c0a90889114e01b8490887b038408c436986d20f8a21dc0a90a690c9e16c8326836f04946688c508357056419b81b7035510ae33984070c990f7e1ef8e6c884719d43cd4407858e101a1b0c04b06c1107656884cf1551105675d84ba880f0b2401543ff861e2d321fdc6511619003e328800e87d722cc5b343df9cde1a2472943a18cea1194164864c872b117c015810709090dfe4e48375861e27ba1b8c11d028d0c8633a8f06863f3f8c27542ff85fe2f8c2678c0085ff134c6ea41ab823a06aa17ac42f18790b5632882d485d712140a081828587067429941bf837e20420ecc1d91c3a088c69e42478cd234ba11bc08502fd07f6234850083cf0c3c4f641d9844208ac69341bb885e2ca20bac1d9183504a65fd830f16b503ee1958f7a814f119c1f2405f8b72003400e84c100be07242a880a703ce155c21d850701f605e46f18821082211440bf818302a203e41bd87dd09e5029e00684c1039215441908557014e14d40af841102fd029e00681c90aa20c8407d9087065e0d4405380010c8a3e141bf405f8b7237b400e84c1216a17bc02f81290c1616cc6a4412980be16cc18a8dc280bf37b4094801d0982) (q (ReplayFast.packedGroup 6 0x217628d90b890b70c5c49b4859995e32d42cf8ca690070b3445647ff90061ffa42bc6450c9216523bbc66f0a361a6a1f4c4590d96136c1f4884d0c830d6c241454180221dda088c027002e044225dc5c50b72279a1b4cebb0c810ade7608369097500b605d802c81ef03dc03042778a820ada139c27704e6386a42ac2d50cc22f0a429c30f100d213e284842f0e012136082810d0055212e6dd8ed88b33061c2cc484181ba18220b5c5a902d520f632c893c81e3073c078405f8ae2017a00ec57100391cb605a883c86af0fbc1ab444b81be112a34ac6710e5911ee06b847a8ceb1a543c743e989b619d2011c02307d1135e22c84d681670cec05941e58b6a0792175c10b05d520f6199884a87d300441f441618a52058241dc5b910d520e61ad8365090d115e22b843c906f116477984ff02c91dce27d8a888b3302f42cc46d588123fb477980a0831b06343b942e985ca0ba41b3449b89361112344c1970d121b5241ac8831cc120ce1ad838e9063143c86c43f989ce0fe445e45419ff61502417c56521a234ec2c94807938a201c2e18b78859f070c167480f9ef23f62404c4e51de1201e2f68b6b0b7a2712402c5cf1d420c12401c8031956181465848038bfe180c65447ff995e32d42fe8cb28ff719c425d47eb8a9a1e4a3f2c56519e11f8610a87d785160c122e7c28b042d01ae1ec806b0b9d1e56197860a864304847868795080e0c823e9c52510f51f3677482fa8f97057c29a47c9831206ca3e2c7c513ee0ddc4f947c586f627ca3d7c5ff10090606335869a808f05fc023817c809b013402481808f5716a42da8a2682d7168c2d88a2a806f00dc05e816b206605523d3c1a90e311e8e08e82c50f991cb62b6872c8f2b0134021814a8ed32bac5688433152d1d6e153834c8e6335cc6ba86891aa91c061ec8d850f5d1bd640480b68d97136c7ee462f864e3f2a310c1a90a65187e2f485f700191826147904489e7068427945e18156083a2e5cf0d07550906134824085c31004223424184820a720a7c2e1029d16ee1418f508a5f151c297455d8b12164432645498b0e1572163c2c718da343229ec48b1d71112e317844a80630314018451783464332278c1a502450d5e20b835707b9129e02e80d7016d0a261b38eb884ab0a242f0825507ca00a42f8823c88f7252c0334477880222521f3c4fb07cd11be27d8ebe88d702140c14469894e127c326444988aa0922020c04100cd107e4f3830f13810f6e027811084471834365421d87b6088c10e8d1c87b738141148d26872f13a433e4347837a1542126c4690a6501962988065016d08861a3824d04420d1c1268d1a872326d446f89e6868f089c114821d1a4908861108d16864f11ec29940e781ce1e8a186c0d7048b01140334127802a00a41c840198032179c12285f1024d05ee22c8cf08033006418685bb064e1f8418a817a864f17c4122430d90ce09142f883151065049e09390690019095e30e8192848b00642e285bf1005049e1228317024d091612287ca82f700640bd8866848b0c64407417b8b761f92093c3150f91006600c8257024e008c75c8ef3068d006600c817b04ae049c0118ebb21760914487424b8c361a5a0bdc17b024e008c75d424987b22df4278417b84ae00640bd89090d0e22fc12488e5024e0294011807500e6092c186858f0c1e1a544878eb90896133c2e18435096212846ec8e491bce39e41938e36861b17b448788e5014a01dc01180751d72112c26784350942392474c85cb1d25092e2838257003205ec48488bf04922394093839711e6156c12583db119a130c227830c87b723cc45f80770046004403a84a10722133c1bd8e891c82172c740430d87b621e444482bb0cc21eaa125c01904ae15220bdc2570bce1794479890f0b3e240430a817a8033092412b80ad00ee01cc00c871f11ca244403288d70a16179c47988bf014a008c00885e50bd2243c22488af072610cc1be8e848033095c124801900cb02b403b807308d5006648488e5122202bc056807700e201d446b85310a16006430e85ef115e0f647238da1049617c44224019917e239448888d70a1611441868901015e02b400c80a500ea01cc1d8830b0c8a19240328594861b01d403986570ac22fc43d9846f040d095e09380231d76008c0938eb90cca3b9a124c1270046092443f8eb8849309248438346848b170c403417b80ee01d486541578c8a19242c9407f877e01fa093c127048a091c20f81570fd60c3c3f2415788ee231c111830d003202b405280af00ca01c403a8073027605040bd830b04ae055c28b4477815a02bc20f833f1b750c3605680af083e01d40398d21067e0c3433f441f80ea01cc29e830a849b088c11582291c05091605780ad0032029403a8073100e09341a38249210e00341d8830b0be2019412b8244868f1f6c18b8878849b179c47985b70bca243a093c3b1024d055e3d3879502d205b46c1412788ee049c20f807500e609346dd832f06160d1c0ab86450cfe2402126c41f049220bc03880730cfa19fc09d814102f6225c28b424990f20c3c44c4245a142243a093c41f024e11dc2fa8011004207d412288370b621f82122c07100ea09341228cbd0482330a122c2450492346a0abc0af024e179c3108021042e20e42c081568a2f1f142d887d288ef02bc0568019014a) (ReplayFast.packedGroup 6 0x2802045c60b000217ec85d84d7097619cc09082f106360fec37a4001897619cc00c869500020484045820d097e164c24f80110856157416e82ef01ef06fc084814481170944090860b097619cc00c822310ae0bc4045863301ee0bbe189830f0b8a245207bc33710ea0032045c4bb04a200041b882ef02760504090867310ae0bc400f860b044642ec045873100020bbc26b8eff0f4a1dac3058251024219cc1118597003e215c1788141027612ec1b8808b0852127c3c2830f1176151425681af12a1022e00c846b0d72022c0d080f681171ae4222808b09e511ae235800c86e304843398857066a0bc2172c5b9145d0006387800105ca1c12000c70f0d2a182c00c8121096e00441b882df0e26000424786e686e3048434a870f096e004426b82510c1600641058eb7023608342f783708e630c4c4c74371a1760e2c1b881470f2618cc06d86e9060d0dc608483710f7a22ca387c12110cd094626f82508deb0c3c45942518c16094430881210dea12dc2c7870e8deb182c00c85210de91c3e090860b0c2200642aa87050d720cdc04c425189be094225fc6470b1212fa177c6730b2e215c25482ee86e307f41e5873084a3182c12884d7097619cc1878ce111660dc429088b7041a165c42b867886e3048434a80190aaa23b425b8867089a083400886b9037a0dc407c870e916b17143e244d79172135c26a88ba89af130430585ef0ca2116444284d7116922fe00c88bf04160fa245fc019003e15bc1f447c78f8e121245cc30f097522de00c86f48ca317142dc84d3140112b6328850b095922d61c78f8a8cf3141c2588678825b153c09685528f0b1e1427f48b38b722dc2457c4d50b7222d234bc1a90d7118260e686088a3f147c34b460b8cee06c2083c10700550cc6198860a91570c4c18b8b0e8e570c4c4c4446388c61caa40bc317100d0236046817e901f0724843880f102d229622a8f88914717c43b3489f8cda149434d460b8cde0bcc305484188be121234bc8410d2d2266707832f1b7622640bf81590c7d2266197826104ba383c0bb830887eb22641fa83f107de36521face5907ea365a44ccd991cd20fcc72d48978cc6210447142eb9de205040858487201e0bac025838e90930cbc6dd83511afa21240dc868111021a62424c32f1b760d446be81b91102212212ac51b04a9223606880948b1b0034453400180021632374c0010dd103de00080f6816f000405b48418002210208dc00102350176000805c87d300041f4484d80022132401c00110050c0e000830286430004190480f8002203a305c0010c15018600080608e57000439546f580021bd2444c0011e1d16ee00085ba8c130004304442b800210aa032c00100c9133600084cc8c7f000431f488380023e8a34fc0010d3d22060008fc082b700040ad41bf800206fa031c00100c503ee00080fa872b00041ca408f8002023a203c001080d0b3600082cc90ff00046de48798002410a43bc001205d123e000848e90eb000478e486f80023efa394c0010e5120ae0008f58905300047aa482580023b5a015c0010055117e000845e904717c42f2801c8aab11040e68554901713a4463405f8bee17a402f40a78a361c7405385028faf12842cb47a98fe6165a3d1c4df0aa91b5e0128b028d1719ac36b406d8d1601b22e9c0010a36422442084718a361a5a12ac87b0c860cbc0c0869d0ba613fc23885ef04a91e7628d85508c2b185485c47958702120a3c8cd071a9e14ec6a547678bca003210dcdad19b6086c6d445918f3a138c321848487c713b41f1454b89da055211bc5fd100d07160e2823688f708ec1854465809e2b2a0efcccf121a2932082c943062e294a05bc32f1b761e52057c0af0b6216f464e40af901628b202ec8290f5100460ef8105016e036402081df020a3ae405b80d90b2211ec02e8021002202bc232405d83be041475c847b027e02dc2a580d900ba1d9c2c6c20d208a16323b3c1df020a3ae405b80d900ce005423d813f0256152c38282850fae083a2a5c0b701b2152c3b3447b83be041475c80b701b211ec09784b10bde1544222447b83be041475c80b701b2052426f8766816f16442c7863308f6017406b827f00ce00443d180b68ea3209441546f3814217dc793446580ba04ac09f8019005602dc232819d09711ba603986e88bc32cd41bb8b22817f02fc6cc80cb1b2502fe05f80c11c95041621181050a22077c75c81b109c21a0a0efc13d0286077c00a86f30bc211ec7ae88228bc30bdc1798253027a04dc21181050bc106c60d885b90162171451541b183621e4451d45e1830614440f0c8a70be2402c187831710de25ba0efc05d00ce029475c81df004a11942f084070ab9077e0a1806701b2035c05480a504a604f4211805d005607842ae81df04ca078475c85890b1e118425590370aaa0034637830a820b0d6c75d804500ba0d6c2cd85911d72116426d8751020a078c00c802a8ea33f742cd442383b61d42149c29305322baa08dc11b084503de32380f690e72f841878b3a90e3131c2688a08852f28ec4d8829713dd18a621986290bf6231c47184c10a0e10b2437c5bf12e1210634d85511082153a334c2f70cd2427a435cc47192e31ec2618c6490cf3adc00f4865865e0c12431c7851f8d21860f087e08bc317840334393808a0e4a42fc4610971))) (q (q (ReplayFast.packedGroup 6 0xcd619a85a70b66327a279c4510d590b666e68e5305b238aa26bc55701be18c422344cd8a422092248c4cd07a60f1c1e68d5a88c715ac24884630055135666b821919b1134e21889f4899b13341e183cb1add0ee61dc8d2689a313442bf85811ccd1346713857d1c610ee671383b91c55133674183d11ab9132e04785f8898f0e1422144bf93f60f6450d44bb885e30ea25bcea70c0d12c619c8776891f19bc238442b88b6123c1ae850480c3408c030842a895b0a3434c44ab8c7211e2253c2531a4d0c7e18f8b2f09962cca1fec3d907f9123e22d889288eb2c2418a8a7488d70c3c599417b8aca05ea234c30f138d117e1898914887f237c1c881ed148110ee29586b8883b0eac1b28482868f13941a342c78aca0b1a19bc3370a2d088e338822287f719b428f40af907602ba0c7c65310a9025e180809681cf063c07340b3816a02ca0c8c1910a2900f6037803c87470e8c20e43d79b7613321d1c4d309aa2a7a16ec2dd09a2132c4ba43a1874616721c0c5d5133109461288cf7197d0dc607d8f3686d317fc41e4367850236e21a3c10b1dc203c675880f0866b32942d08cac866319ac2e94321862e246a18fc4d1098e2d0a176c2ed17dd0bc63fb831711390bbe45588f512d50bb61878b4885d7109c34442e9854e2122172c0fb06a101fe03f8902841b21343654193841a17d417285c50b7e0b045c54105820a064c18c895a85cf0c5c48c42e58bda083213cc32b065a1ca2106c20d0cee095e2f881b0841b17142dc89a9062a2702000c2791716000400c8331061e16fc2e289ec83270c54082414f83ce271a04cc3151355000613c80010131052e4e3812d862e249a04cc5c50b7e16b4518406390e204b2000c0010bea018c00082790bce0264786814a813309e400085650bce053c00f878f0131053e03180010aca09e42f3820d0c3a064c00c842304f22e2c162846906420b940a74063800214442f3867304f2018c0a5835b03264344106861c80c7000428885e70ce609e4031835b105d052e2b286731aa63ae4106825680c70004288856500320e840a5859b080e018a0a5c0010bce09e40a5878f0c3a083404cc2c50131052e0008511009e01142b2812104f22e2c33980190326165410682c508d2051c0a582e5837e0bcc470414f9e66053c0a3427d88be2134309423d847a09f436c42e393ca0c3c4df42dd90da25da163c56706d10a2621f86b884f317b40004251861e32fa000c0011075090e4f4830f13850006305800105e619cc194875b0bca09e20fec4e51e7906f640689fe82af13644de40a9815214ca0a6cfe90f6504b64fe84cb13fd047619a83370d71022e18789ba801f272c18789f080030b14305814d0c1e0b942fd811d011600043398019025a141c296800f08b613040ab864c825b182c0a6860f0c1a17ec08e808b000204b20d5c1ab090a120c1c0884c8357117422f884d070e1222096c2e50c16218c09688af001d055e2b78156829b0b1408e80010c16053412185330c42145a0abc6470ada2134242414d8c1642ec08e808b000219cc00c82890b260b1c323856b0ada218c096884d090e17bc1c78045029a39941df8d4e829b12ec17782eb0019047604584e50116000430585ef029a06ac08e860f05c90476000808b0c1617bc0a681570356047400c8687058a152422d843b0a6a20ac28b41578ce6354c0ab84f6835719cc2c98eb902af1174320414d8c8e15b43e3838f0905047600c85510a9e047430881bd110504762aa85510ce60064008820d037a1ae2045c0010c16022c30785ef023904b617285c50b72214450f411d8ca20b9477f879f0e8617142dc8a0113ee26e450540f79f861ae2045c0010ca219cc3058677011613ac00880f705be17bc2e2838b0f8a397207bc673000203dc0088677011613ac30587190a5a04742c981570c8e12ec31782ee823b3ae4299801705d20d9c054819d00ce0b740a640f78cee000404584eb0ca219cc30590bb05ca03dc18d83d700220b8c17382df1b9e0a2473184950b8a16e450540f78c16000404590bb05ca17bc33b84eb0ca20e2c45a81fc81170004339860b003217bc04580110716083407b81a905c60b7c3948633094e0a24084c573106903de000810901ee3ae2084c0010c1619cc008859302ae15ac2f88d02811719cc045856d0b2603de1b288848117182c33980010022083425d808b05de17bc00c81c3127217c422090af03421ae2045c60b000219cc008820d1d72055c07b808b05d903de00c812d023a1ca2045c6730c160004008820d0976006404581410aa6110435c81ab05dd022e00c8555068e1ae2008c59710ae0a22000c00109ae182c00885fb0c1e0b9400785070fb9004645f80018002141c26b860b002217ec307800f05c90046000850704a2182c00882e50f6217bc2e285b9143e28044fb87cf1429004625d82ef0242022c1068695003204240ab840705ba004407b410989ae000428383d7063619cc1118121011609441768109028204ec28383d706361a1c28b90d50a61088e32384ab0b2504263fd85890c99022e00084d70ce6165c42b84b10cf20bc419c82e480030b1430580010c1a184485d825109ae12ec33b80190116082c2c78587063e113408d86f50f0606fc084822285cb171417242239dfe1e7c3a1800d201e17142dc87c508ea) (ReplayFast.packedGroup 6 0x10f41338dc7033e222201fce27005a02443288d270d26111c2228e2f049e363c01f85f10125024671381ad008236bc6f080e302d2061c04880c30df21bbc0aa84252145030e0d68e270122349c06180411b5e37840c38169005a06cc29b844481233784020802d0d26111471781911b1e00fc0be809087df01046d7816901c638b41f78f57082e349a240c0411b5e0fb420283b31b1d11de0208daf0de23cb21f7c3ef0b060f247178e251f221a22212c4ed1d5d0fbe0d6804109820522127c537005a0fbc6f5854d0dd238b4133824f032a371c095849e849f38b40348041049e02ec69383af082f38941c9c35d1d5e11dc2008feb0bce0e4a127c48d084a016c127854287df01a4212805b008236bc016818b017a05bc7af81b304ce1bec44486e5033e371c24a843c832301046d7853702da0644716854d1bd6166437c86ef1e5906460208daf01c610942468191049f13b4757824e878f371c070800886af13bc8644185891a125406e8e2c81bf3ea47158e2501be0f1c2c581851c4a14dc71580411b5e3d6c714806f082e0fbc09f8deb025e03240038dc71b1e015c37981670f923d7c29186f90dfe1cbc39f83570872171c30086230b9238c21e3c0df1c4a38ac1e383c5027e349a1e3c0df1c4a38ac6f5858b1eb603747128e2b1c520fbc20b806f019214dc0208daf005a015c0c480071b1e01c437981670c723d7a06fce251c560f04716404f878e38b2020c04f1c4a037c020440d875e38b2027c40d1c56013c71380df1c5a3ac424f440d809e389c06f83b51c59013e06f8e2d009e166c715404f881a013c016868681bf189c06f84811c490f461e88d268d5b0f1471246a9900238ba313c6271c4d1a5620880930be2111a345c2451a4d1a261de8e268d0f20cc2f684468cf338ac69383cf077212a47164571875e389a18fc31f0ae119de7cf818c8c73099c35c40419c5a010431c462782720efc6934041805a01022cdc02d07820f3c7128d27009e019a2c5c3c51a4d127e1de8d2687970eec716424f875e389206fc13901af0f2c69340d5875a3892066c6271c5502e62458fa8805b00b471580b9079a38b205cc02d1c56037c1e883c31a4e389406b80cd01aa0d6c7d483a71c3a363c6f58ebb091612a424f8e2f0c4e14ec0c58dc700ae02e4136826f04d2388c7188e1b05fa162a05cc02d1c56106c03480b90d5e150c1f683f109da3b04714422b82de3c7c32a40df805a38ac1db8e2681bb04bc6e3402d81be034c06c8e1d1b1e349c06e822b0059037606c8d2701ba37ac0698d8f01be38741e98e2d049e36bc3298641090312041ad804f0b35194e6938651877e389a127c6bb0d8a093c20746418796389231cc3c91a4d18d64e4862f862e24a2312c6ed16fd15f62be85f11956170c51944ab8aea1d24255457d96ee0c5457145319456287c50585310ec63a9c1b485eb145114c65158a1f1416143c2fb89f7099210b2296c6590bfe34fa26cc96701fa2e6a23fc6c9062a103a124c45504910ca6276852c85e713bc0c8423989b2295203dc2f300f60b1423f87e906520d341a782ab033215f20f8c53103e101ee8088239102a0bcc194807a8a6314c43cb8d0b14a901ee1a682b1039601ea298ca2d0f2e2b6a0e9c8b103a5144e0d48876887f11542898f888763139c7ae42dd85ba14c21c8c43f07222c3c0f58a7a80c30ec403045d39f8a174a309c55b1d5601ac3ab87390c4a2682308c10b0fd9182e46583e48947128c183416b8c16170c0b5860d8b7a326a232c46513cd182e0b587ab146102ae05584448c0f389c2128e2e8493142412445fb8a1e14fe29f8ffb0fa9164e07e8a0489b32aa407e894488cb0dec4ef415782ae13640f68a48821f043c2328486872b0dec58d43878b260e541c3810f0911175626285d48baf10d42c4437388860e2c2758372829b053441e45d5889e197484944cf899e195c2e7c39f0a1e1f0a27ac4f517c5170660c830f16fd16fe21787ac8ae32d943548b3c897730fc1be8c6686e7145c1b98e831d3a12ec64b4061858a018221fc571087d16ce1198dda8237192c08d4581a0160c542c045ad806a02f47b940cb828204ec80740c5819603146a545a78a761d4211dc0290eb9056e0ad823b07ad15be2b783170bae15ba2d0c02702c91126289844888f30df423c45878b0e257a2cbca470632253a2cac32f0d15063e245818e8b2711743ca40f780e603da175c27b05d5163e00681048b1319644184037830e00da2c3c315062e251a2c0c5b91352170456c457f842a0a2c1a6457d904a03ec1a642e5904a0b9210cc317130900e601c82191a3d15ce16687fc8adf292418c89508ad70c5c3934567862e24822aec95306320c5c52545558cda1f4a041c0830059115e610807d15510a5e0ca845685270a4c14b4295925227ec03e89b0843300e469582191a810a4e1498c1905260a522a8ca390b6e32c2199c3330c690a5614a8a828a9f2aa455b84c315a115264478c5c80c7018c5128a11098628122a2c51b0bba05042a74531930e25e4261897c8a4331641be8c328a3f3e3434e44ad8cb2195c6394217842e173c25643fb89be0fea28ac5151506145428f42b38a8e100c27f428385060aca28fc3131289145e28b8c5d06ee0dec61a451786f20dec6104335866a216228ac319180513de5758319132d)) (q (ReplayFast.packedGroup 6 0x9bc0488e1c80d300f47158e2707720ed4073400986b63acc75c86710b0a12bc166864c8007099c01e80371c5614ec064818b005a01a470e80810c46002437286fb000606d2004c0411b5e038402d8e25001200da048c03d000e363c02d8e25009609d470d8413209502060208daf01c2016c712803d006e38ac29d80c9003638a4210808080d301046d780e100b6389401b803d1c5614ec064801b1c521084034808188721cf4372800880d300f4066405b807a001c6c78e2b078a129a01ec0a11c4a035c034805b007a0284712801b1c5200dc210818b00de01046d780bd07e60244040405b8142013e0278e24807b00b401e848b0172349c02d879b1c4d016e0c28036807b028471280d700b6371c0208daf007a038c6f0819f013900f602d8dc701aa387425e8e05013e026c0508e25006e062c00d8e29008236bc01680df1c3609cc13a81d51c4638c401e8f7508961bf403980710a6e1e840d940df80b6371c06a8e1d04ce0284712807501be38c413d8e23034a1dfc71383af01cf04bc71640df803638a401b8421008236bc2dd844b033e14dc6f0816905e50356016826d04d209bc7118e1b1c6201d47ba405b8172349c02d806881731904050c1ad00820284758814481433ac401fc03f1a4d0276039802d0c7100fe1e983bf1c5a389c2548fa88013002432a80b91c4d00de01b8e2f035a027401f8e2a813b00dc71683d31a4e02747588e24813b00dc027408190261b3a01fce2d00820f041da8e251c4e3e440a440379c5e00dc01f8007077201a61298d8e807f38bc2a3802d0fa1001e0208daf02de001a01bc041005e128406f901f213a128475c836500820e9c24384ea805f12842a38eb9203e20e484e84ea8037006c017809d0d5100be0348d8f010237ac0208daf02de001c017801b007e00dc851409d810237ac0c580691b1e01046d7816f000e02f400d802d1eb6122c25480dd1b8e1b8c11586c50a6e1204222409180ae01546e3812f1a4d01a62058069010201040488d270142157c0be85eb07cd024604e8e2b005e1ab2034c0811bd6027471580c9008236bc717818b0a761b4c37b809100d200bc06a40c18be2157a04ec0811bd6006c060803e812300bc712801b0dc20eb471384a101ba38ba040c01b027e00bc06b8e2480d33d6c713402f803601046d7802f1b1e02447ad8081000e05bc6f5813f077100be0168409005d00960c68e2a8037009400d840b1b1d009600d80251b1d00be82d85eb1129009671683d5004a0f9403485eb0abd00961ae83630ae2389200dce2d008236bc03c8033004a37ac05e816f01ce001c717802f1bc213ec7578e2508e602746e380e10fc619ec29b83ed00361dcc33682b6813b060c077402f804a37ac0208daf02de001c71680e3030e11dc36e8f5707de389437c8eaf0dde152a012ce2d004a349c34480251a4e38b41e4802f1c49009608080ff020201046d7800702ce05b46f0819902560d8c7ad83a5004a027442f8164804b0d8c1d288a91eb601dc012801301ea03cc25c846308dd040602081731c4a0e4c0804173881a389a080c0411b5e05cc00340e787aa01a40208daf006638b401680bd031605bc29c8f73000e0fb41c98e25075e039c71340ff805a100c073c3631116111a060c36311162072034ce2d1c52349c03483cf1c5501a67168d2700d202061ae888b005a0b82034c3c91c49001e0c88119008236bc00380e11b8e06441dc86791f51001e0bb8e2b07a213040c8836f1c5603040208daf008a04fc6f5812f1b8e0404713841900d238a41ae800701220202003c1890066001c3f183ed03ad020603b8e2b018214dc29d8e2f0ee637842178057008236bc019802d01021e2c07382670d2e388a034c41900ae0304019806907e20d64040867b0d8e1b0c36e86e50d4a1c8c07f8655057a0f7424984970ac6424a080c191027e37ac0978dc7031238ac0208daf074e04047178f5b0a7638a41f88006832338ac1e18e24831b0f0471241779c5a0f347154101818201046d78033094212a47178dc701ba038437186c50db6114c04081011c4a0fb423680451ec9055609f8dea823300b412240dd808236bc24584a90232371a048c02f012238ac200803f0fd637aa048c35d0852122c71380411b5e0ed41dc8e2d008a1b5409f84db071a363c6f5812f07da0ecc6e386c70dca1952017c02d005e0244345402f805a38bc06e8245005d03761ae8f5b008200b406e8ec109da055471582e1088a17b4845838a82ab122c0208daf005a10a420d81551b8e0a5c21b853b085e030c6f58d8f02ee3e9a0aac041095219e47ee8045071903767ad848b005a0fb420084091c56363c060841b0186371c1228678818701a40208daf005a03840ca8711087a099c37186e90d8a0ecc6f5402f9a4e02447ad848b008236bc0178de101860fb420084091c5619e46c780c11b8e05b433b808081873d6c7f88ec081233d6c01688011c5a0f3c7158eaf080213ec24d405b808236bc070816f006619543718ebd0db611fc07f403787da01046d783d5080210142408e251b1e1b1c36486c500d202f437286fd006e378402d812f1eb6371c2458654806f01046d784c10852038c2cc80370c32063406e405b808236bc02d81a309f614bc24584a50caa371a02dce2700b601046d7802d1c5e181c0c581850d9e) (ReplayFast.packedGroup 6 0x4b65d58c8300a22852094ca1d025217146474129825a255c094412d943a16c464440ff86c60dac2ce40db8be242742fa816a817319ac33185ab0af9012e05c85eb032602e42fb804b0036198c06d866b1b7617d407f8351026605047f5837281ff0a7c152861b0d7214a434e40b9832602e2071c5ab068102e6331868103a5012e02583511b7602e4316869c817314a441240958b262722025c66f0cc6036c0e5866b026605047f581c1069204f400d85ed0bde17c40fb8095032615f40f880ff025a038c0258201047238246c380b905b9036e6dd834f069a053c0aa834f069a036c32285f50d6e0ac20aac66b069a0d3c6dd86630b5e053e151862d10f21a720a6c6630cd616ba096c063052a363204ec0b5065a056404e817d02fe1a8c826830880270594009812c80fb2cac4ae807d14a9052e2fa8ef303c1051658e81448293324c1008bb0828b064c77987c10cda0b6c19785250a5636ec059863f0876072c707412d87ae1684184402b8ae600aa090c1210257136c7c541218bee04843fa854107d1048616290b70242136c16341238b660032022c489008a210208cc19d0d71044e16a818f18f9044607d83068207197433089d4820307bc0f58a8e81ff3a8412f87e081cb07bc1be82d30e2a1c5c3ba84aa807f039401f8b4481cb07bc07240c7818e3ca424840f7862e247207ac31712c103ce2988a2e81df13242eb40eb87fe2fca073c597062a216a072c1eb1561038e10d84d5044a087c6d340df90d2352a06ec20117250366264809e81af130c0a6409f886a17ea034c14f01ae052c0348cc7147501a604f85b900d228aa06bc0d7032628ea06bc9c7025a280c06b8a0f013e288c06c8a3d01aa187c4fc40d988d22a544f640d7938e05e40f340d586ee16fa064c2c90205029e5c58b7e813f053c0a589c7013e280c1a38610813f029c51d809f02f2283a04fc0a71476027c0648a36819b0be4274880e8193113c18a89af119e17dc2fa89d713f228ac15d866106fa156c84984c10da1029e18a89af0bea16e4515409f8bd60b02047c561210900f64df803d0b862d8a01ec5f1011e179c4df803d16be16945ae403d8cbe027c01e909d16c9027e01e82f916c900f601e88ba811f00342ae403d8bda211a01cc339058a253427c87f0806f0804001802f84e215fa00dc193003600e412a87c0803700bc00d866b211200dc86a402f8036146c075803d005e3f1c35a83db03f6144201ec51b01d6006c42e86170c2a060419890bb211204d427285dd005e140c0d083010d7216ec069815f03f60994265402f80360cc409a85dd0a361854335802f0c96100c305402f8036217430b851b0c2a060419890890e3a068404780e50199006e017801b09d21e72017c161014e006c2ee9089013e422400d85dd07f600f412a851b005e190c337871d20420322017d089003617741fd803d04aa146c01786b901b212c40b181230ebd032617d814501b240342f985ae814f146c471803d00361a74247825508e2190c38e81a10f32408427f85dd0676222406c875e807b029c00d82550bca1e742f584e90079029e00d85dd0f3a146c05388e90192190c15940c9805e186c23840a78192006c06b80d5014d035e3ce851b0c8613fc066c0cd07c9035600d851b0d3600bc23881a101ee186a066c4e502210326340815f003611c4017851b0a0603242ec824a807b179c01e40c98a36179447480a68073146c84484e9112d006e258801b0072032484486088073179428d803908e1032600d85e50a361a6c01cc6430f09006e00d851b00721b342d74039839a066c19d90890d71006e12a851b0bda006c06d85f50506147a00dc51b01923f1c7c985d30a0613fc2a6864b08ce0eac0af85f3032613a40a0813f0afa04247008577100a076400d80388193146c06488e30f3211c434e87210c861c740c9833b0d3e15142be821509a103262f68fbb0bea146c31b82550187064c6f640bd846e2dfa05dcefb110d02e622b807d1021028615d85d4813f1104440404b89b22c0201cc929009600e204ec32d06a1026e4898a2f15ba07ac5b84005800a1d440d7839081230ccc35c408183521f2a037c23106560c22034c5f50bce163a02dc31b219901461008002809f01441c7404b873e25f2020c113153e17c4025804f0082314a027c1130bea2a7a025c04b12ae064c62c404b88d62f6a020cc550b3e315a01fc9bb03da291a01ec5811bd900de437802f8a3611c4147869a805b096482b905d19d5009618a89c880370c5c4e4400b801a074a004cdab1b62089466e4007861e26f2001c0091a4e1904003835b0a7a00246938007000637ac00d8e29008236bc016800b1c563ea40128dc7006e363c05d83d31c5a00bc3f58e2f07da10840ca80dd01861b8c6f086ef06ad00de0258694804b002401f400b87a2002608c800b1c5a0024012400b80060552004c0031bd604fc758804e800f194c71380031bd604fc1e54003808236bc0168037031600f47158007019214ec6c7805b1c4a000c1f68fa702ce06cc37d86e50012389c03483c6801300f40038d8f00b63894016800307da012c049835b0015000e01e80071b1e000c02a84a6800700dc01e8e2b0a76032400d8e290842062c03780411b5e000c0b88f5e800700f40038d8f00b6389402580710006371c03480091c62)))) (q (q (ReplayFast.packedGroup 6 0x7c000812d010e32cc0aa80e3192a1e1c0ab8c39085e1f3c6318ef318f21324392847c82af17dc096401f900e064c3f38193025a057c2f88087038a32c4071882102ae02c448480fb0b3e007c2be41578bea04b20aac193102e2652096c19311fd021e0c988070fce021c2f8812c810f064c57380870326055440380e3181505560068155025b17d409641558326003440382e9103d053631586b8825b064c05881930aa104a60c98bbb177e17fc5e1411b82ba000207fc45b000101b614288610425007e0af806f0e3601b409183090c961914324868d041e3f2c00f80ff058602341f241198bda01a208acb69061e3012077cbbf1776206c5cb40e38bea033412b40d5865e0c22058cb6f136617c40588ca2817b435400040b9861e02ca045c08b016502de00b8eb900fd02ce05985f108e902ce0598beb17de16dc4f040b38bea11d2008c6470235001e0af80018022001c00085ed17f2170c4f140018022001c5fa80b317f2001c00889e3017a02dc0c08ee9000102de0038011017a139c7ae8114800300440038be70002131441140b38022001c41f4011823203bc05e86d109820004059900302f22be40208c41063602dc2178589002204a2059c0b9025a02f40bc8a07000202f457c82f902f203bc1bb846d02320fb436884c101c626e43a187650166188c21885a90886063c763909d09e231fc7948dcd085a125473040b3823203bc05980d5142502ce05e812902aa004405940b9823203bc05e800101c62ea40bc81c105f22e741a989b901aa0a443a3874302521ac43b280110c5202e2096c0ef06ee11b41f680bd0002038c0e082f906a605341c5818f054e42740fb802f025a055c708418f823203bc1f684431cb610bc2188c80829b02f407185ed213a00bc00182010b86321a08cc0bd019a0002077c0bd0002033408c80bd0002187c6138c1f01de17b4614801106f604a40a68c2305f2133c84e8c2a829b05e405e40ef800202f430f8c2d02f2000405e861f184e228461182f915f20c0c18d80ef0251046605e8cc7000104562d28bf6800f0c3c0038b510bda2d5c2e189bc81c7091c05e40d99e6a3fdc44340078b7a001a05ec193017a32142de8a1a817b17d41b640b9975617b45d640b7a00602e4020401b803602da05cc17905f2400c6258c410bda42746278c4d152a036409440b38bda2852000c001062e15bc05985f516a102ce0008317163100064a887bf0166260c17c89510f7e00040598983017242744c040b992c6247c17c8036816715bc2dc85f512fd00064a887bf119e00044c140ad80e601dc056871e813b06e404e40378af600da050c085023a199a048c16b0079018e215832280bf0b2c23d401b8036179c00d85e50299006e02f8663032619ac00d85ae80bf17bc33781930036017c331866b0afa024433680b90a2e168c5db80a118e9017e33181930cd615f400d85a316dd006e00d86630bda02cc053401b8be602f4331801b0bea2b9a00dc66300be006c05e866d036e19ac2be866f0c9e018c2b0801b023217d453640bd80be006c331866d036e19ac2be85ed0c8a08fc18a8b59017a201c2b085f3165601ac0a88ec31bd902e633180b90326378a05cc5f50cc619ac0c9857d18ba1694502405f8326017a048c5590ac2328202fc66300be024405386630cd615f44e485a50bda2dba048c6630cd615f402f80638b56272202fc6630122017c05c8a2480bf0244331806300be038c18b88d10cc61a045428ded0c46198c33686df0c8a3b0c0a883150ed211f2071c0910cc6038c02f80910cc619ac2be866f0cda193c2f58681036e04542d58a38822b17f42b0811502330aec3b6877d214e16ac25f4115974e2ebc1248b9680bf17cc02f40e3817218ba048c05f0cc60244059c3150bea2baa048c5ed00bf198c02f8a2d0cd615f404885ab194502463318091062e2634174882c8123198c4d9405f812202cc3318a050cda284415d806300be198c335857d0ab2193c08a40b38cc619ac2d2857c8123198c335857d0cde16944ec405f93f6198c18b805f1251018e335866d0cc6018c43581930afa02442cf85488123198c336831f032617d436f831515a2130c5544063832617b4336866300c619ac2be85a50a91012e54a8193065e177c6dd81cf0382072c059889f012215f402580b70d32050409988811fd618d41b985f501c5012e19780b3113e012a059c32f1b76072c0e081cf0bbe02cc32288650e5a1ae2059c32f1b7621ec0598118831b179c00641218f12048417f4187830e31dc2e18a0c830f061c2f68c72830f16f45064185832615f20c0c18117c2170c4ef418193be17b42de8bdc82cb050c33e40138cda0b6c57e832f0aaa0034059852b02ca1434009405380a63d9a0bbc05305d505ce0298f2082e3014c16b416f80a641520b6c0530d41028e02980a282d710d40dd40e586fa07bc072863b0c7a15d43fc847882d30a2c13f834a82c30de41ca401183ca05a40b0866321761c647ae909d050200443f982df0262127436b820e80233d7430790bb0fae00420b4c5a302d62d4c0b48abe82d73484331867d02d6079485d87190c1e18cc297822309421ea20b5c1e502c21e9c85d41698be207920b1c1a103461b32008c6630c1e00420b0c5bd0b46285a0aacb5710862a54094414f89c61b4209ec5df1c1d) (q (ReplayFast.packedGroup 6 0x1ebc80c869081a30f647e787ef1c0e08ac779804080c717c40aa80d100c6187c0b68245038a064c3258110832701bc0e280650bd61fa40f1800110fa18741f280290ada32dc1934065827a019400040d180c6187c0d280d10bea02c42f5801f0ab60f6407881af0fd2067404b82bb03263bcc0cc828508a2268439b87350e8a1a9c0ee4193847a068408988a480c717ac00381510c3e06940d6819f0bea02c400f817b1de6018c0d0417b834a0664142822082db17d42f8833482ab06bc078c30f012d030613b830f0bfe06ba047c18504be03042b0830f035e112404780b302960602069c30b061206a4809406582aa0192068c1ad0866067a066c45104f5030618781ec816f001c0f8409985120a0a04ac24f0309024e0c9801e810305b43614049809203c480280810126170c1494093809240140bd4081812a0792024c0cd009203e428c80b70392154c07184110fbe0d8406980990bf1012607c8519009203446be80c1039205f426f8e0f0101012607c80b70a32024c0718049036217cc82d8099813215e2069c5e70361024e0608547059d01260fb80490be6024a060c1c90a323b8406083510822135a060c5191dc2034c84380fa816f03e484381fd016e3cdc13c8ee101f207240be81fd0982068c2f6800b1046001c05884dd042d02de15181c902fa20a484384cd0556038c28c85ef0182416c05b809283fb07242a986310392154c220908706e105ee2f881d281e303e43f680f103f904660f585ff0349026612781b10aca061200cc0190762026200cc0af00320e240d84019815e0a1c00c85f506c232ec08c85c304d9006604c82870aca0e0c139801904d20bec13e8673080e082c0bd8d5284d30a1c0578385034e3ac413984e50bea09a472683d31a790a262db829e850f02bc0d84277814e0a0c18b80e303c109ce05784c70361045618b86be815f17b405885bd0be2009204cc099022a02bc26385ed015d04660ab831903c9026608c8099022a42040058273050e168c5108187146a1324287900313d209dc1fc8924850f42042f6800b143e282c51784c9050e400c4f34287a102282c287827707f2248a139c5ed0b6216f48018c05062217c456a4119829e0454263824f0c1a01a204cc115013209cc33484c7023109ce04c85ed04e6233c2d185b1083d02660a78099177209ce2f682728133053c1438069138617c404c4287822a053c46785bd050e17b460288a30e550a1e22183851935053e31181150b86110c1c287aa823304642d585a517690466034859f13a5045608c814f07f20452139c2730b4616c44e9427393aa16f45d94115822a0bc4127c5a90b6201a208ac5ed022a168c1774115822a16f41214119830a02bc2d485b1023108f6127819f0a120682110c4510c25086e09e82b10001085e27685348003140400041f18a0600020f1c505000105961f0800082c7147400041558a4e00020a9c467000104f623080008143196421f401382a6004a038c0710141015e405861e80a7015c02940d58b86055204bc5f102aa170c053408f8ac2195c04783d908a21df410487d911890096012815680fb1104172407583d606941b480398bd6007a005c5f10072086c33185e5001500e61538039012e192c0f1821b00ea179400685ed03ee17bc0b2816301aa01f4446813c81ab19f433f80d50f9a0aca0b2c5ef00960a1a0b1cf2703ee058c33f8185016207c42d282911b1101f60fb81f105f6362410e829f00f90356098838a812f025c03a85e5047a219406a40978bca086c04b887b0b1903562f280d482c7059417d409784361794152821b0bca003434c8029002a0c1404b887e8073086c2f2800d0cde0ce444890c7066e00e203ac5f100e904f6110829480eb18c403a833d016a179409e8163109504f610d85e5001a01d409e827280eb086c03a85ef015501d603a8289042e17942f880d4842f012c4128e0e81ab086c2c64075843601cc03a85e501aa17c42c641e383c6085a159c3a9028601fa158c52500010a9e2f2821b0e3217c4152c32f0b19086e40585ed01620a94307821a854b202c2f880c31e2e17b4405866b015d086e2d1818482bf057c0f641d7861e06ba0c9c55b045a41f20afc30f0435018e00f8379109e000422d815f00c5007e00f885303ad03be0c980ee8163064c05840258326009214fc19306e90a5e0c9854e852b064c1bf400b8326002a03ec19300f902560c980948227064c0894293832618920f8c19303e10a460c98294850b064c25d42838326170213dc19309e9074e0c981d284eb064c290427383261452137c1930a2d09b60c984f684d3064c149425f83261ffa12ac1930ed104960c98124849f064c684424b83261f02124c1930fb509160c989108473064c63d423783262e9a115c19318e1088e0c98c20843f064c5cb421b83262caa0fdc193184907b60c98bd283d7064c61d41e7832630ca0f2c193125107860c9899683af064c60a41d583262e420e7c193144907360c98aa88397064c57541bb83262b420dcc193150506de0c98aee836b064c42241b38326325a0d7c193183906b60c98cb4834b064c61f41a1832631f20cfc193193106760c98bc28333064c6334195832629b20c8c193177d063e0c98ab682bb064c52a4157832626c20aac193139104b60c98a04810f064c632401f8326) (ReplayFast.packedGroup 6 0x17d408a80b0800f001c0e94013a102004c05885bd004a420412b80138d9617b42f9908100263bcc1254013a102116400987e50129004e0958383021a136c0098f3d088e02941664013803a136c382845902560e0c3228415021a009c0a285950025009e05682cc803b3bcc2f380270ad20072013c12b0706047c08685f301d21164013807300ba12cc1f28836804f42040958383021a03a400e80210056074a00ec12b070642041068249063217d40da4007862a004401c8001802200040e585c302ad0006000809d039200440da85ed0bca02c400e84c100fa3b82000c001004e007c00881bb001a187c2f285e70e16095405880070082141c28582db036d010600880270002187c385800d0bca09542f380b1039a0df40dd83a30e9d001e0e681bb031e0a5c28480ba8003009c00881cd037600342f2861f0bce072c385825501620df4000818f052e221c35e874307aa1d9437580b68003004400685e70162009c0e6861f0e160df400f85e504aa001c03d8195027a086c00081e3036e141c1ea85db07ee0c2425b8732804f004400681b50082187c0134041802200342f480110376007c451800d00f6095465d81c102163bcc2af817d031e40840a38151098211f2013c00701fe043c003802700be041c067403983720c3c0ae402782a605940f1401f8186004600f80110bee012c44c401f8bea02c4008809700160262008c0390022010407180070be2007c0a585f7004e021c228805a804f0104071801f029617d4058855b0022001c0a8817b0bfe009c1ec820904f5009e02080e302bd007e04b8027003e0c6c008800702a20104071830f0ee206ba013c04101c602e200fc04101c6009c0a58011000e007c22a80f10165007e02080e3004e052c008800702a217c42fa80b1003e0c1415c82c5022617dc01c855b0eda1d543da8eab008d007e02080e30296004400381510be217d4058822d046a007c2ad85f700ea1e043bc87590f6e3aac0fd81a50a5a07aa013c011000e17c42fa80b1004e3edc00f804d00b717d4058855b0022001c0a8804101c617c404b830f018201ac2fb81ec809b114404385b70259009e00880070082038c066804100220b1400381510be2009c01c87b50eaa038c75585f7008f069408c81ed1032087a013c0410bea025c16280e3016217ac00f855b061e06bc35981d48023010407185f10bea02c402d801106124334183822d046a025c15c801f0ab601bc03a877d0ef21d143db80470296070c013817c808f044c3b68455034208e405988fb046d009e07c827b061e114423c81ec802317dc0208063008e038c0d4805b0046009c325830b115a08cc0088216804f0104031804701c606a40118061004e032440140478352038c0118089009a011c03881c7023a22b2030c0410be217d407180630bd606a433a85070636016c01180b100560184456833f0c8a192410b828b012e0e84047801e80c3007c16280610616061412f822d0686167c0d640638082018c404806480e30b1417e829b04c90196020806500df070c04640658082070c18d80410be205fc0be808501f201bc03884470f460192038c0790bea016c2f880b1058a01c4185801f045a156c03a877d0f021d1439d84fd07fa088a03ac5d120fa0462037c5f504dd01962f5805b024a044c02080e30be217d4058801f0ab6019415c8207012e1ecc13b830f1fae06ba032c5f50162007c2ad805b024a044c02085f101c60c2c116809700ca1744383877d034207cc0ce40658182007a031c64b00820c2c12e906680b70104833804101c6008c044808500c6016c0b1814c80b7010407180230112018c042805a80c7046c00081530055016e02080e3012e17dc2f5851300b6075a020c61f0be217d405885eb003e156c020800700c601d403787e9038a019416a8093063601dc05b81e30a0e1134325868f061608b43838097057604a203bc0930082001c03a81c500ee03ea049c0750bd6007c020800700c60c1c32581e30002064c1ea850719be061203ac041000e008c03a8309046209740df817e80eb17ac020800700c60c6c02d825d05fa05fc251819b00ea1c7c05b4075803e0f5446281850ce6182a02dc31b003e001c185864b0c8a192416281e300020f5443e80d304b62314145859d030901062f585f1003e187c020809300c606cc02d81910fd20a0a02dc1eb07b2142c2fa80b10ab6196c050863d057242a4183875906361ee42e640418c3e018c04985f5016217ac00f85ff00b6079c1ec8d4306be08ac3be8ef30e6a1d1413a804103ba13f4168809680b7007c2ff85f50162156c285881b00ea07ec779822308a2034411682bf0686016c10f40d18a16188c184830b06360ae4162868f0cb603ba03ac81b0c46115432c80750f661dec10384b501d9024e04981cf0bea17c404981b30b6e02c2049c5f102a2018c2fa80b10126025c2f5801f0ab6187c00f850b01de196c15d80a1103617fc52d82630f6607ec3a98ef32082088a050c1eb07b23e24050845104723bcc04340938bea02c408880d10eae1de404987530eca018c2f8850b012e0a0c18781210859024e808807b01250346088815100c6034401c411180c6142c2f8815102223bcc30f81fb00ea3ce477a41118be2054403185f50162187c162850b044641043ab87590ef21ee401c81eb0232))) (q (q (ReplayFast.packedGroup 6 0x2f32033c0091811018e0048bfc80c3002419f405d80122c5202dc009136901660048b0e80ab0024609405380123012028c0091821012e0048b8e8093002453e404380122ffa01fc009181900ee271800080670bdc000403180120c3c173402d89ce0002012cee9000100760ad8122801f14243a7400580020144270802707523984012800100a21384007802d004e0ea473085ed00060164097813904a604fc0188dcd1b6a366405f8df71c960384019818904d6001401d8399073605c2002c00100a204bc6e6813f1bee04e46da82531b320014021800f09c2009c00181d103ea08fc7d0820503fe00740c3403b82e60e74029402d8002003c0018059000a014427084e7104e08ec0fb8e5b1d7208fc730810906aa04bc09c8253027e010c6e68db51b3237dc0fc80e10076103c0e88080801f0004002842300a2352c01680350f1a392c062857b00aa076c27484e1041e40b405a8267051a394c77285331cde39b41ef8427032e05dc00780a305320c9201ac247000100c600482af047e094c02d8d98800b002400285ed0062392c2fa82ae806300c41138e1280630004004805109c2022c000909d003b0024121800100a213841cf83a91cc1001600e8005005700241c0400580020024709801d000a352c02884e90ea2138406f803f044a000c725827f055e0ab400580a90092026a002c00100120144274813904a604fc6fb8183000900767098051047e00ac725801d1b3200c46a5812f027204fc6e68db51bee06241a2822e80630894025401d847e094c6a58225006201a4000805109d21384690801c806300046a580310d821aac11280c50c464274120829d1c7a09ac82e8002805700ac1308d988057000411f8e1300a2138401a805d213a0aa4150802b025e04e409f830d00ce37346da8df71cb6005400b80e1081e08441d586c3000639841aa816e8057000402884e109ce352c02580df0006084401481270055017611f8e1300b6352c114804b80020144273804b07da020a02dc00900a204bc09c813f022e0ad46e68db51bee0a0416c8fa080a30004341800100a2417c1d440519cc20eec73540498a1e39b2023c00f0b8600240ba404180a20104221801300920ca402340518012010400984c901d50126004804900263a5c023850901d5012621a82f4808f0024381800101fe22f2007c009001d010600483ea806f004c794841c805f0024453401b87620002004c00105f2000400d804702f2002407b80090082006c023832100020144004802700ba006c02386d1098200bc01b8fff0e1a17b4024892b124a17ec034402f8002014401786610012009c02e801b008e1b4426087410e960c5c49589250a1e0e7c24c405180020024038402f80020024802802f119e2742017c001005e0024013805d0036011c36884c1008201bc4e689db13aa245c081850f073e1eec38640378002011c36884c100c500be000800902f2233c4e74009800240140bc806f00a2002401b8b9e80130004004800300de4014013801b008e00bc2b54051800200248028179004e006c0238051030e00bc10c4009800201bc03b80270da209641388061027e04d40044037800205e4013802f030e01bc01b8001008e05e400d80f4805f170c037807700ea17b4013802f00f200040bc802700ba006c02386d109823ffc22787410e9601ec5e08bb900b6143c780407b862e01ea03bc00101b601da03dc051132501e6013804118c200dc5cc4077808e01bc03b80fd062a009c0208aa3006e297203bc00100ea40140bc805d0036011c36884c100ee01e418a8937128e027c49d40798bda006c0824077804e006c49f804680eb000400d80470b7a036c66740718036011c802856680930124023804100d210d40de40639d921c341bd892280c305a410a405d9a42000200dc1c10035016e32b8659030d012e1c587c51cb5006e025806100ba110c00080610082006c1c580db00e1006e000817906a6006c25e81090002427406d85ca8037000406d834f06a60a040258f0b0082006c000804100c201c41c583530096069c1a7836702ce011c0bc90050c42042402d8f5b0f8a0fd40808063078a384a038c001200a0632037c8cf000101ae75d810880c7353c68e8d070f2233140c585ac80c3018c000405b83ee38446f98e5b0b4e397a025c0010be240143b3404780020be402385ed213a012a023c001200a00f417c804700820e2c035806f00b605ac2218e5a80b700040358041008e0e2c802803d05f2016c005806116362cbc59f842f0a1e396c1268e5e80c3000417c909d001601ac802803d00b61b4426085bd00c101be00082f9138242742d189c280d7011c020806582c21782023c001008e018e802861e808f011c4ab800080bb401400040478bee0004020804705f2006a023c05d008e17b40ef40478002016c0739005007a24d42c380010da213042878047020901865a28b6916e212b42e7405d8bde000417c80010b4616d484e8b7480b705e4000404d8b6a170c4e0404b849e2dd42e189c2808f10d429f4041a006000201cc43509a500ae1d58108804f4274000401f8d0a0002008ce8d1d2e0ef46b84007800219f433280c68003001c06a8000800f00440034001815e007c0538317062a00040f0401f803e092a012c3bf076e352a00ec5c30b6a03ca008c5f10022) (ReplayFast.packedGroup 5 0x1c044802500260034002804d0982000404e830f086a01e403b8009001d0016034800d000a16f45b64005800e029400a800d0026022426080010042142400b808b061e1d3c02b8004802f0dec05c4015804a029a006c5f30032005400980250002005c03c8071000a14240068701005d005e0038019002a004c012808909820004187809116762d24007800d8002110c044801d004a0dbc03f83a91d7200a400b800c803300540008038802b170c2fa802a8027022400d8015017a00c2006c74d0a21001e00380130ec200ec02180190905001e0218007005a007c2424007806e00b400680070bee110a021c643005a0212002c00500ea10c40214013805a004a020c0231691009e01380b7006f17942f880a8806716f402d4027804e17c40504027804e181430188070bd6179404f40278b461814301830f004e17b4017c5e700a9009e03385e50101004e00980948007032c00140238132000a00fc137000500760a180028037050400140158276000a009c133000500460018141010d0036001809f005a003404d80b50266190c0418557029e120a006c08f005e14dc0168093021602c4008800d00462b8402f81aa8023000c03980130a6e00b477880ff01620ca422e8647021600cc0068159003a005402283870082110c00d850b006e004200ec06106020a3c2f483e30bc5000e0568002800b10d421780708007009c059808d000600142f8802a800b02cc00f808d000617b4002801d03ee08ec0ec85ed009e0aa4222806a803b02cc00f808d000617b410e8005842a084c05580290fea01aa001c443000a00740368002811b0234059861e803f007c0468139027e094c0c1401d815e02fc00e843501ba30c205fc069186e08045ca40af885e10c40a48068811b02342f680318116170c018408d804e00c404685a5015d02ee4aa831300b100e601e8021861e010a00ec0390886001200ac0290042005400e4095890a02542444011802202ec6b383b51ae502ee1e7889a806300c422f805a80df01dc1bd837700dd001e012800681730c3c03340019016000205bc1e9000102d61cb80008167400400040b18262000202bc057000100260048464815f002417740ad9fe60002054c0090b19029e00482ec814b002443940a380122a1a050c00904a1027e0048202813b0024171409b8b22000204cc0090f99008e0048022812f002447840959aca0002049cd130001023e004865e811b0024178408b80121c22044c8c70001021e7ae8000810b19f400040838cca0002040c009180d01f6004896c80f700244f34079801202ca03bc009030101d60048bca80e300245e8406f8012)) (q (ReplayFast.packedGroup 3 0x162f88008800700242d885bd0bda2da4043808300162dc401a80b5004e00f400385bd0012002c5b88b350022008c5a283110176035c52680030009000600580008023003c0198058801f17b4004400d81ae01e2004c009001a027c00785f516d9003e004800d013e17d405c4009800e0034045809f0bd601a40528009006a003c0f7830f0096015432d82bb0ab617dc03885a501ca077402880f90ede004427980bc801f003404f85f7000e0034004805d00d200d457f85a516ea020c05a8039063a029459480d9008100362e1802b0b6a003418785f500f500362fa89c0801300040234005800e0192000c0050b86) (ReplayFast.packedGroup 2 0x1e000c18780070012002c0008823000a000c26080870be20c54024400b816e0014001831700f9001e01b80088003001c000803e800f0014029800b000e01dc0048027016e0094037800d00c5001600285a3001e028a005c0030bee025a001c0030056))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25788 : (runProg 6 (evenMask 217) (s25788,get4 s25788 0) p25788).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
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
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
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
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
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
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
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
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h52 h64 h76 h84 h90 h93 h100 h103 h116 h118 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u54 := (R u118 Z2772 118)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u118 Z3197 118) 126)
  have u122 := (R u126 (R u118 Z3204 118) 126)
  have u110 := (R u126 (R u118 Z3207 118) 126)
  have good : Claims4 f s25788 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4178 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z926,(R Z5151 u84 84),Z926,Z926⟩,⟨Z1951,Z5636,Z1951,Z1951⟩,⟨Z2829,Z7469,Z2829,Z2829⟩⟩,⟨⟨Z269,Z4334,Z269,Z269⟩,⟨(R u71 Z1163 71),Z5244,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2177,Z5820,Z2177,Z2177⟩,⟨(R (R Z3120 u122 122) u128 128),Z7804,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨(R Z462 u12 12),Z4704,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u93 Z1487 93),(R Z5325 u90 90),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6780,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3500⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5031,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1743,(R Z5416 u90 90),Z1743,Z1743⟩,⟨(R u52 Z2623 52),Z6926,(R u52 Z2623 52),(R u52 Z2623 52)⟩,Z3808⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4219,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u52 Z977 52),(R Z5173 u84 84),(R u52 Z977 52),(R u52 Z977 52)⟩,⟨(R u7 Z1992 7),Z5715,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2877 u103 103),Z7583,(R Z2877 u103 103),(R Z2877 u103 103)⟩⟩,⟨⟨(R u7 Z316 7),Z4524,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1212,Z5271,Z1212,Z1212⟩,⟨Z2220,Z5858,Z2220,Z2220⟩,Z3317⟩,⟨⟨(R u76 Z529 76),(R Z4914 u84 84),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1572,(R Z5366 u90 90),Z1572,Z1572⟩,⟨Z2434,Z6801,Z2434,Z2434⟩,Z3613⟩,⟨⟨(R u71 Z745 71),(R Z5063 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1791,Z5475,Z1791,Z1791⟩,⟨(R u52 Z2668 52),Z7024,(R u52 Z2668 52),(R u52 Z2668 52)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4246,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1077,(R Z5195 u90 90),Z1077,Z1077⟩,⟨Z2076,Z5753,Z2076,Z2076⟩,⟨(R u121 Z2955 121),Z7663,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4594,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 Z1251 57),Z5288,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2242,Z6719,Z2242,Z2242⟩,Z3357⟩,⟨⟨(R u76 Z591 76),Z4933,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1606,(R Z5382 u90 90),Z1606,Z1606⟩,⟨(R (R Z2477 u46 46) u64 64),Z6832,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3707⟩,⟨⟨(R u76 Z796 76),(R (R Z5082 u84 84) u90 90),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u36 Z1829 36),Z5507,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u52 Z2684 52),Z7155,(R u52 Z2684 52),(R u52 Z2684 52)⟩,Z3947⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4283 u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u118 Z1118 118),Z5214,(R u118 Z1118 118),(R u118 Z1118 118)⟩,⟨(R u121 Z2121 121),Z5780,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3034 57),(R Z7749 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4662,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1375,Z5304,Z1375,Z1375⟩,⟨(R u76 Z2278 76),Z6741,(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3422⟩,⟨⟨(R u93 Z641 93),Z4957,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u65 Z1695 65),(R Z5399 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2518 57),Z6863,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3757⟩,⟨⟨(R u65 Z851 65),(R Z5118 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1914,Z5614,Z1914,Z1914⟩,⟨Z2761,(R Z7322 u28 28),Z2761,Z2761⟩,(R Z4124 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4189 u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z940,(R Z5158 u84 84),Z940,Z940⟩,⟨Z1957,Z5640,Z1957,Z1957⟩,⟨Z2849,Z7497,Z2849,Z2849⟩⟩,⟨⟨Z290,Z4364,Z290,Z290⟩,⟨(R u71 Z1171 71),Z5259,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2188 u110 110) u122 122),Z5831,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3231,Z7814,Z3231,Z3231⟩⟩,⟨⟨(R u76 Z477 76),Z4716,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z5343 u90 90),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2402,Z6784,Z2402,Z2402⟩,Z3519⟩,⟨⟨(R u7 Z710 7),Z5042,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1758,Z5434,Z1758,Z1758⟩,⟨Z2655,(R Z6949 u28 28),Z2655,Z2655⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4224,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u52 Z986 52),(R Z5179 u84 84),(R u52 Z986 52),(R u52 Z986 52)⟩,⟨Z2030,Z5726,Z2030,Z2030⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z7591 u28 28),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),Z4535,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1224,Z5275,Z1224,Z1224⟩,⟨Z2224,Z5864,Z2224,Z2224⟩,Z3324⟩,⟨⟨(R u76 Z576 76),(R Z4919 u84 84),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u93 Z1580 93),(R Z5370 u90 90),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2443,Z6810,Z2443,Z2443⟩,Z3649⟩,⟨⟨(R u71 Z751 71),(R Z5067 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1816 u100 100) u103 103),Z5481,(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨(R u52 (R u36 Z2672 36) 52),Z7084,(R u52 (R u36 Z2672 36) 52),(R u52 (R u36 Z2672 36) 52)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4251,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1082,(R Z5200 u90 90),Z1082,Z1082⟩,⟨(R Z2080 u103 103),Z5759,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R u121 Z2962 121),Z7678,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z343 7),Z4607,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1277 121),Z5292,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u36 Z2247 36),Z6724,(R u36 Z2247 36),(R u36 Z2247 36)⟩,Z3376⟩,⟨⟨(R u76 Z595 76),(R Z4939 u90 90),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1649,(R Z5387 u90 90),Z1649,Z1649⟩,⟨Z2487,(R Z6841 u28 28),Z2487,Z2487⟩,Z3713⟩,⟨⟨Z800,(R (R Z5086 u84 84) u90 90),Z800,Z800⟩,⟨(R u36 Z1833 36),Z5600,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2731,Z7220,Z2731,Z2731⟩,Z4056⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4294 u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1132 7),Z5218,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2128 121),Z5790,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3048 121),(R Z7754 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4675,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1387,Z5309,Z1387,Z1387⟩,⟨(R u76 Z2287 76),Z6745,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3428⟩,⟨⟨Z653,Z4983,Z653,Z653⟩,⟨(R u65 Z1703 65),(R Z5403 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2542 121),Z6868,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3761⟩,⟨⟨Z859,(R Z5122 u84 84),Z859,Z859⟩,⟨Z1922,Z5618,Z1922,Z1922⟩,⟨(R u126 (R u118 Z2806 118) 126),Z7404,(R u126 (R u118 Z2806 118) 126),(R u126 (R u118 Z2806 118) 126)⟩,(R Z4138 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4195,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z966 u84 84),(R Z5163 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u118 Z1966 118),Z5644,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨Z2858,(R Z7523 u28 28),Z2858,Z2858⟩⟩,⟨⟨Z295,Z4447,Z295,Z295⟩,⟨Z1182,Z5263,Z1182,Z1182⟩,⟨Z2198,Z5841,Z2198,Z2198⟩,⟨(R (R Z3235 u61 61) u64 64),Z7827,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R Z491 u90 90),Z4732,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5347 u90 90),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2411,Z6788,Z2411,Z2411⟩,Z3550⟩,⟨⟨(R u7 Z720 7),Z5047,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1762 u100 100),Z5441,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2659,Z6976,Z2659,Z2659⟩,Z3831⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4231,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1051 93),(R Z5184 u84 84),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u36 Z2042 36),Z5733,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u118 Z2920 118),(R Z7596 u28 28),(R u118 Z2920 118),(R u118 Z2920 118)⟩⟩,⟨⟨(R u71 Z327 71),Z4554,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1231 u84 84),Z5279,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2233,Z5869,Z2233,Z2233⟩,Z3335⟩,⟨⟨(R u76 Z582 76),Z4924,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1586,(R Z5374 u90 90),Z1586,Z1586⟩,⟨(R Z2451 u103 103),Z6814,(R Z2451 u103 103),(R Z2451 u103 103)⟩,Z3670⟩,⟨⟨(R Z779 u12 12),(R Z5071 u84 84),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u52 (R u36 Z1821 36) 52),Z5491,(R u52 (R u36 Z1821 36) 52),(R u52 (R u36 Z1821 36) 52)⟩,⟨(R u52 (R u36 Z2676 36) 52),(R Z7118 u28 28),(R u52 (R u36 Z2676 36) 52),(R u52 (R u36 Z2676 36) 52)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4263 u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u30 Z1093 30),(R Z5204 u90 90),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R u57 Z2089 57),Z5766,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3019 57),Z7713,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4627,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u30 Z1305 30),Z5296,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2254,Z6731,Z2254,Z2254⟩,Z3385⟩,⟨⟨Z599,(R Z4944 u90 90),Z599,Z599⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5391 u90 90),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R (R Z2503 u110 110) u128 128),Z6848,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3733⟩,⟨⟨Z811,(R Z5095 u84 84),Z811,Z811⟩,⟨(R u52 (R u36 Z1837 36) 52),Z5605,(R u52 (R u36 Z1837 36) 52),(R u52 (R u36 Z1837 36) 52)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7254 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z4102⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4303 u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1141 7),Z5236,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2145,Z5800,Z2145,Z2145⟩,⟨(R u121 Z3058 121),(R Z7763 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4687,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1393,(R Z5316 u90 90),Z1393,Z1393⟩,⟨(R (R Z2316 u46 46) u61 61),Z6757,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3445⟩,⟨⟨(R u30 Z664 30),Z4989,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u36 Z1713 36),(R Z5407 u90 90),(R u36 Z1713 36),(R u36 Z1713 36)⟩,⟨Z2560,Z6875,Z2560,Z2560⟩,Z3776⟩,⟨⟨Z882,(R Z5126 u84 84),Z882,Z882⟩,⟨Z1928,Z5623,Z1928,Z1928⟩,⟨(R u126 (R u118 Z2813 118) 126),Z7437,(R u126 (R u118 Z2813 118) 126),(R u126 (R u118 Z2813 118) 126)⟩,(R Z4150 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4211,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z971,(R Z5169 u84 84),Z971,Z971⟩,⟨(R u7 Z1984 7),Z5650,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2872 u103 103),Z7554,(R Z2872 u103 103),(R Z2872 u103 103)⟩⟩,⟨⟨(R u7 Z304 7),Z4464,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1200,Z5267,Z1200,Z1200⟩,⟨Z2210,Z5852,Z2210,Z2210⟩,⟨(R (R Z3259 u125 125) u128 128),Z7845,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4908 u84 84),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5351 u90 90),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2428,Z6794,Z2428,Z2428⟩,Z3579⟩,⟨⟨(R u71 Z733 71),(R (R Z5057 u84 84) u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u36 Z1766 36),Z5470,(R u36 Z1766 36),(R u36 Z1766 36)⟩,⟨(R Z2663 u116 116),(R Z6996 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3840⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4237,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1064 93),(R Z5188 u84 84),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z2054,Z5748,Z2054,Z2054⟩,⟨(R u57 Z2945 57),Z7627,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z334,Z4575,Z334,Z334⟩,⟨Z1235,Z5284,Z1235,Z1235⟩,⟨Z2238,Z6715,Z2238,Z2238⟩,Z3351⟩,⟨⟨(R u76 Z587 76),Z4929,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u93 Z1592 93),(R Z5378 u90 90),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2461,Z6822,Z2461,Z2461⟩,Z3675⟩,⟨⟨Z787,(R (R Z5078 u84 84) u90 90),Z787,Z787⟩,⟨(R u36 Z1825 36),Z5500,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u52 (R u36 Z2680 36) 52),Z7145,(R u52 (R u36 Z2680 36) 52),(R u52 (R u36 Z2680 36) 52)⟩,Z3885⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4276 u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1108,Z5209,Z1108,Z1108⟩,⟨(R u121 Z2112 121),Z5772,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3030 57),(R Z7742 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z367 71),Z4650,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1358,Z5300,Z1358,Z1358⟩,⟨Z2271,Z6735,Z2271,Z2271⟩,Z3412⟩,⟨⟨(R u93 Z628 93),(R Z4948 u90 90),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u1 Z1672 1),(R Z5395 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2509 57),Z6857,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3739⟩,⟨⟨(R u1 Z828 1),(R Z5100 u84 84),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1879,Z5609,Z1879,Z1879⟩,⟨(R u118 Z2748 118),Z7283,(R u118 Z2748 118),(R u118 Z2748 118)⟩,Z4114⟩⟩,⟨⟨⟨Z247,(R Z4308 u90 90),Z247,Z247⟩,⟨(R u7 Z1148 7),Z5240,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5812,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7787,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z440,Z4696,Z440,Z440⟩,⟨(R u76 Z1439 76),(R Z5320 u90 90),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2334,Z6766,Z2334,Z2334⟩,Z3470⟩,⟨⟨Z689,Z5019,Z689,Z689⟩,⟨(R u36 Z1724 36),(R Z5412 u90 90),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R (R Z2610 u116 116) u122 122),Z6910,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3801⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5145 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1946 u46 46),Z5629,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u118 Z2821 118),(R Z7450 u28 28),(R u118 Z2821 118),(R u118 Z2821 118)⟩,(R Z4167 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4180 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z928,(R Z5154 u84 84),Z928,Z928⟩,⟨(R u118 Z1953 118),Z5637,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨Z2830,Z7490,Z2830,Z2830⟩⟩,⟨⟨Z270,Z4342,Z270,Z270⟩,⟨(R u71 Z1165 71),Z5245,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2183 u110 110) u122 122),Z5823,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨(R (R Z3121 u116 116) u122 122),Z7808,(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R u76 Z467 76),Z4706,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u93 Z1490 93),(R Z5326 u90 90),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6781,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3501⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z5034,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1746,(R Z5417 u90 90),Z1746,Z1746⟩,⟨Z2632,Z6933,Z2632,Z2632⟩,Z3809⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4221,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u52 Z980 52),(R Z5175 u84 84),(R u52 Z980 52),(R u52 Z980 52)⟩,⟨(R u7 Z1993 7),Z5717,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2878,(R Z7588 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R u7 Z317 7),Z4530,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1217,Z5272,Z1217,Z1217⟩,⟨Z2221,Z5860,Z2221,Z2221⟩,Z3319⟩,⟨⟨Z545,(R Z4915 u84 84),Z545,Z545⟩,⟨(R Z1574 u29 29),(R Z5367 u90 90),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2437,Z6806,Z2437,Z2437⟩,Z3620⟩,⟨⟨(R u71 Z746 71),(R Z5064 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1805,Z5477,Z1805,Z1805⟩,⟨(R u52 (R u36 Z2669 36) 52),Z7055,(R u52 (R u36 Z2669 36) 52),(R u52 (R u36 Z2669 36) 52)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4247,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u30 Z1078 30),(R Z5197 u90 90),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R (R Z2077 u100 100) u103 103),Z5754,(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨(R u121 Z2956 121),Z7668,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4598,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1256 u29 29),Z5289,(R Z1256 u29 29),(R Z1256 u29 29)⟩,⟨Z2243,Z6720,Z2243,Z2243⟩,Z3372⟩,⟨⟨(R u76 Z592 76),Z4934,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u30 Z1609 30),(R Z5383 u90 90),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6833,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3708⟩,⟨⟨(R u76 Z797 76),(R (R Z5083 u84 84) u90 90),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u52 (R u36 Z1830 36) 52),Z5508,(R u52 (R u36 Z1830 36) 52),(R u52 (R u36 Z1830 36) 52)⟩,⟨(R u52 (R u36 Z2685 36) 52),Z7163,(R u52 (R u36 Z2685 36) 52),(R u52 (R u36 Z2685 36) 52)⟩,Z3963⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4286 u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u118 Z1121 118),Z5215,(R u118 Z1121 118),(R u118 Z1121 118)⟩,⟨(R u121 Z2123 121),Z5784,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3045 121),(R Z7750 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4666,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1378,Z5305,Z1378,Z1378⟩,⟨Z2280,Z6742,Z2280,Z2280⟩,Z3424⟩,⟨⟨(R u93 Z644 93),Z4958,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u65 Z1698 65),(R Z5400 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2525 57),Z6864,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3758⟩,⟨⟨(R u65 Z853 65),(R Z5119 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1919 u103 103),Z5615,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R Z2771 u125 125),Z7338,(R Z2771 u125 125),(R Z2771 u125 125)⟩,(R (R Z4127 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4190 u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z958,(R Z5159 u84 84),Z958,Z958⟩,⟨(R u118 Z1960 118),Z5641,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨Z2850,Z7506,Z2850,Z2850⟩⟩,⟨⟨Z291,Z4366,Z291,Z291⟩,⟨(R u71 Z1172 71),Z5260,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2189,Z5833,Z2189,Z2189⟩,⟨(R (R Z3232 u61 61) u64 64),Z7823,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z479 76),Z4719,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z5344 u90 90),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨Z2404,Z6785,Z2404,Z2404⟩,Z3521⟩,⟨⟨(R u7 Z714 7),Z5043,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1759 u100 100),Z5435,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2656,Z6953,Z2656,Z2656⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4226,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u52 Z989 52),(R Z5180 u84 84),(R u52 Z989 52),(R u52 Z989 52)⟩,⟨(R u36 Z2035 36),Z5727,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u118 Z2907 118),(R Z7592 u28 28),(R u118 Z2907 118),(R u118 Z2907 118)⟩⟩,⟨⟨(R u71 Z321 71),Z4542,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1228,Z5276,Z1228,Z1228⟩,⟨Z2226,Z5866,Z2226,Z2226⟩,Z3326⟩,⟨⟨(R u76 Z577 76),(R Z4920 u84 84),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u93 Z1581 93),(R Z5371 u90 90),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2446,Z6811,Z2446,Z2446⟩,Z3651⟩,⟨⟨Z754,(R Z5068 u84 84),Z754,Z754⟩,⟨(R Z1817 u103 103),Z5482,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u52 Z2673 52),(R Z7085 u28 28),(R u52 Z2673 52),(R u52 Z2673 52)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4252,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u30 Z1084 30),(R Z5201 u90 90),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R (R Z2081 u100 100) u103 103),Z5762,(R (R Z2081 u100 100) u103 103),(R (R Z2081 u100 100) u103 103)⟩,⟨(R u121 Z2963 121),(R Z7692 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4614,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5293,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2248,Z6726,Z2248,Z2248⟩,Z3378⟩,⟨⟨(R u76 Z596 76),(R Z4941 u90 90),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R Z1653 u94 94),(R Z5388 u90 90),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2489,(R Z6843 u28 28),Z2489,Z2489⟩,Z3716⟩,⟨⟨(R u76 Z801 76),(R (R Z5087 u84 84) u90 90),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u52 (R u36 Z1834 36) 52),Z5601,(R u52 (R u36 Z1834 36) 52),(R u52 (R u36 Z1834 36) 52)⟩,⟨Z2735,Z7224,Z2735,Z2735⟩,(R Z4060 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4295 u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1135 7),Z5219,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2131,Z5794,Z2131,Z2131⟩,⟨(R u121 Z3055 121),(R Z7759 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4676,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1389,Z5310,Z1389,Z1389⟩,⟨(R Z2289 u100 100),Z6747,(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3430⟩,⟨⟨Z654,Z4985,Z654,Z654⟩,⟨(R u65 Z1704 65),(R Z5404 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2544 121),Z6869,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3762⟩,⟨⟨Z875,(R Z5123 u84 84),Z875,Z875⟩,⟨(R Z1923 u103 103),Z5619,(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R u126 (R u118 Z2807 118) 126),(R Z7413 u28 28),(R u126 (R u118 Z2807 118) 126),(R u126 (R u118 Z2807 118) 126)⟩,(R Z4140 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4202,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z967 u84 84),(R Z5165 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u118 Z1969 118),Z5647,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨Z2860,(R Z7526 u28 28),Z2860,Z2860⟩⟩,⟨⟨Z296,Z4450,Z296,Z296⟩,⟨Z1193,Z5264,Z1193,Z1193⟩,⟨Z2204,Z5844,Z2204,Z2204⟩,⟨Z3256,Z7833,Z3256,Z3256⟩⟩,⟨⟨Z493,(R Z4904 u84 84),Z493,Z493⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5348 u90 90),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2413,Z6790,Z2413,Z2413⟩,Z3559⟩,⟨⟨(R u7 Z722 7),Z5048,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1763,Z5457,Z1763,Z1763⟩,⟨(R Z2660 u116 116),(R Z6982 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3833⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4232,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1054 93),(R Z5185 u84 84),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z2044,Z5736,Z2044,Z2044⟩,⟨(R (R Z2929 u116 116) u128 128),Z7613,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z328 71),Z4562,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1232,Z5281,Z1232,Z1232⟩,⟨Z2234,Z5871,Z2234,Z2234⟩,Z3337⟩,⟨⟨(R u76 Z584 76),Z4926,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1588,(R Z5375 u90 90),Z1588,Z1588⟩,⟨(R Z2452 u103 103),Z6815,(R Z2452 u103 103),(R Z2452 u103 103)⟩,Z3671⟩,⟨⟨(R Z780 u12 12),(R Z5072 u84 84),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u36 Z1822 36),Z5494,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u52 Z2677 52),(R Z7130 u28 28),(R u52 Z2677 52),(R u52 Z2677 52)⟩,Z3882⟩⟩,⟨⟨⟨Z88,(R Z4271 u90 90),Z88,Z88⟩,⟨(R Z1099 u54 54),(R Z5205 u90 90),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u57 Z2093 57),Z5768,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z3021 57),(R Z7736 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z364 71),Z4635,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5297,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u36 Z2256 36),Z6732,(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3386⟩,⟨⟨(R Z620 u29 29),(R Z4945 u90 90),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5392 u90 90),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R (R Z2504 u110 110) u128 128),Z6849,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3735⟩,⟨⟨(R u1 Z814 1),(R Z5096 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u52 (R u36 Z1838 36) 52),Z5606,(R u52 (R u36 Z1838 36) 52),(R u52 (R u36 Z1838 36) 52)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7265,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z4104⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4305 u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1143 7),Z5237,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2151,Z5802,Z2151,Z2151⟩,⟨(R u121 Z3059 121),Z7772,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4688,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u76 Z1426 76),(R Z5317 u90 90),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6759,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3446⟩,⟨⟨(R u30 Z669 30),Z4990,(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u36 Z1714 36),(R Z5408 u90 90),(R u36 Z1714 36),(R u36 Z1714 36)⟩,⟨(R u52 Z2576 52),Z6878,(R u52 Z2576 52),(R u52 Z2576 52)⟩,Z3778⟩,⟨⟨Z884,(R Z5138 u84 84),Z884,Z884⟩,⟨Z1931,Z5624,Z1931,Z1931⟩,⟨(R u126 (R u118 Z2815 118) 126),(R Z7445 u28 28),(R u126 (R u118 Z2815 118) 126),(R u126 (R u118 Z2815 118) 126)⟩,(R Z4154 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4212,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z973,(R Z5170 u84 84),Z973,Z973⟩,⟨(R u7 Z1986 7),Z5651,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2874 u103 103),(R Z7568 u28 28),(R Z2874 u103 103),(R Z2874 u103 103)⟩⟩,⟨⟨(R u7 Z305 7),Z4466,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1203,Z5268,Z1203,Z1203⟩,⟨Z2212,Z5854,Z2212,Z2212⟩,⟨(R (R Z3260 u125 125) u128 128),Z7847,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4911 u84 84),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1553,(R Z5363 u90 90),Z1553,Z1553⟩,⟨Z2430,Z6795,Z2430,Z2430⟩,Z3609⟩,⟨⟨(R u71 Z739 71),(R Z5058 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u36 Z1767 36),Z5471,(R u36 Z1767 36),(R u36 Z1767 36)⟩,⟨(R Z2664 u116 116),(R Z6998 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4238,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1067 93),(R Z5190 u84 84),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z2070,Z5750,Z2070,Z2070⟩,⟨(R u57 Z2946 57),Z7636,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4579,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1239 57),Z5285,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2239,Z6716,Z2239,Z2239⟩,Z3352⟩,⟨⟨(R u76 Z588 76),Z4930,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u93 Z1594 93),(R Z5379 u90 90),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2463,Z6823,Z2463,Z2463⟩,Z3677⟩,⟨⟨Z788,(R (R Z5079 u84 84) u90 90),Z788,Z788⟩,⟨(R u52 (R u36 Z1826 36) 52),Z5504,(R u52 (R u36 Z1826 36) 52),(R u52 (R u36 Z1826 36) 52)⟩,⟨(R u52 Z2681 52),Z7148,(R u52 Z2681 52),(R u52 Z2681 52)⟩,Z3899⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4278 u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u118 Z1109 118),Z5211,(R u118 Z1109 118),(R u118 Z1109 118)⟩,⟨(R u121 Z2115 121),Z5774,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3031 57),(R Z7743 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z368 71),Z4651,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1364 u28 28),Z5301,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u76 Z2272 76),Z6737,(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3413⟩,⟨⟨(R u93 Z631 93),(R Z4949 u90 90),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u65 Z1689 65),(R Z5396 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2512 57),Z6858,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3752⟩,⟨⟨(R u65 Z840 65),(R Z5101 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1893,Z5610,Z1893,Z1893⟩,⟨(R u118 Z2755 118),Z7287,(R u118 Z2755 118),(R u118 Z2755 118)⟩,Z4116⟩⟩,⟨⟨⟨Z263,(R Z4310 u90 90),Z263,Z263⟩,⟨(R u7 Z1149 7),Z5241,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5814,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3107,Z7791,Z3107,Z3107⟩⟩,⟨⟨Z450,Z4699,Z450,Z450⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5321 u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2336,Z6772,Z2336,Z2336⟩,Z3471⟩,⟨⟨(R Z699 u94 94),Z5022,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u36 Z1726 36),(R Z5413 u90 90),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2613,Z6919,Z2613,Z2613⟩,Z3803⟩,⟨⟨(R Z915 u90 90),(R Z5146 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5631,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2825,Z7454,Z2825,Z2825⟩,(R Z4168 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4182 u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z932,(R Z5155 u84 84),Z932,Z932⟩,⟨Z1954,Z5638,Z1954,Z1954⟩,⟨Z2836,(R Z7491 u28 28),Z2836,Z2836⟩⟩,⟨⟨Z287,Z4350,Z287,Z287⟩,⟨(R u71 Z1167 71),Z5246,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2185 u110 110) u122 122),Z5826,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨(R (R (R Z3123 u116 116) u122 122) u128 128),Z7809,(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R (R Z3123 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u76 Z470 76),Z4711,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z5341 u90 90),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6782,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3505⟩,⟨⟨Z705,Z5037,Z705,Z705⟩,⟨Z1755,Z5432,Z1755,Z1755⟩,⟨Z2651,Z6939,Z2651,Z2651⟩,Z3820⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4222,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z982,(R Z5176 u84 84),Z982,Z982⟩,⟨(R u7 Z1995 7),Z5723,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u52 Z2884 52),(R Z7589 u28 28),(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨(R u71 Z318 71),Z4531,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1222,Z5273,Z1222,Z1222⟩,⟨Z2222,Z5861,Z2222,Z2222⟩,Z3321⟩,⟨⟨(R u76 Z573 76),(R Z4916 u84 84),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R Z1577 u29 29),(R Z5368 u90 90),(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨Z2439,Z6807,Z2439,Z2439⟩,Z3644⟩,⟨⟨(R u71 Z748 71),(R Z5065 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1813 u100 100) u103 103),Z5478,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u52 Z2670 52),Z7069,(R u52 Z2670 52),(R u52 Z2670 52)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4248,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1079,(R Z5198 u90 90),Z1079,Z1079⟩,⟨(R (R Z2078 u100 100) u103 103),Z5755,(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨(R u121 Z2957 121),Z7673,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4599,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5290,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u36 Z2244 36),(R Z6721 u28 28),(R u36 Z2244 36),(R u36 Z2244 36)⟩,Z3373⟩,⟨⟨(R u76 Z593 76),Z4935,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u30 Z1620 30),(R Z5384 u90 90),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6834,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3710⟩,⟨⟨Z798,(R (R Z5084 u84 84) u90 90),Z798,Z798⟩,⟨(R u36 Z1831 36),Z5598,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u52 (R u36 Z2686 36) 52),Z7195,(R u52 (R u36 Z2686 36) 52),(R u52 (R u36 Z2686 36) 52)⟩,(R Z4052 u84 84)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4291 u90 90),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1123 u94 94),Z5216,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2125 121),Z5786,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3046 121),(R Z7751 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u1 Z395 1),Z4668,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1381,Z5307,Z1381,Z1381⟩,⟨(R u76 Z2281 76),Z6743,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3425⟩,⟨⟨Z647,Z4959,Z647,Z647⟩,⟨(R u65 Z1700 65),(R Z5401 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2535 121),Z6865,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3759⟩,⟨⟨(R u65 Z854 65),(R Z5120 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1920 u103 103),Z5616,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u126 (R u118 Z2800 118) 126),Z7378,(R u126 (R u118 Z2800 118) 126),(R u126 (R u118 Z2800 118) 126)⟩,(R (R Z4128 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4191 u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z961,(R Z5160 u84 84),Z961,Z961⟩,⟨(R u118 Z1962 118),Z5642,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨Z2852,Z7515,Z2852,Z2852⟩⟩,⟨⟨Z293,Z4434,Z293,Z293⟩,⟨(R u71 Z1174 71),Z5261,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2194,Z5835,Z2194,Z2194⟩,⟨(R (R Z3233 u61 61) u64 64),Z7824,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z481 76),Z4722,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5345 u90 90),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2406,Z6786,Z2406,Z2406⟩,Z3524⟩,⟨⟨(R u7 Z716 7),Z5045,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1760 u100 100),Z5439,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2657,Z6955,Z2657,Z2657⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4227,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1023,(R Z5181 u84 84),Z1023,Z1023⟩,⟨(R u36 Z2036 36),Z5729,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u118 Z2908 118),(R Z7593 u28 28),(R u118 Z2908 118),(R u118 Z2908 118)⟩⟩,⟨⟨(R u71 Z324 71),Z4543,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1229 u84 84),Z5277,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2228,Z5867,Z2228,Z2228⟩,Z3327⟩,⟨⟨(R u76 Z579 76),(R Z4921 u90 90),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u93 Z1582 93),(R Z5372 u90 90),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2448 u103 103),Z6812,(R Z2448 u103 103),(R Z2448 u103 103)⟩,Z3661⟩,⟨⟨Z758,(R Z5069 u84 84),Z758,Z758⟩,⟨(R u36 Z1819 36),Z5485,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u52 (R u36 Z2674 36) 52),Z7096,(R u52 (R u36 Z2674 36) 52),(R u52 (R u36 Z2674 36) 52)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4254 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1088,(R Z5202 u90 90),Z1088,Z1088⟩,⟨Z2083,Z5763,Z2083,Z2083⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7693 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z361 71),Z4616,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5294,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u36 Z2250 36),Z6727,(R u36 Z2250 36),(R u36 Z2250 36)⟩,Z3382⟩,⟨⟨(R u76 Z597 76),(R Z4942 u90 90),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5389 u90 90),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2498,(R Z6844 u28 28),Z2498,Z2498⟩,Z3719⟩,⟨⟨(R u76 Z802 76),(R Z5092 u84 84),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u52 (R u36 Z1835 36) 52),Z5602,(R u52 (R u36 Z1835 36) 52),(R u52 (R u36 Z1835 36) 52)⟩,⟨Z2738,(R Z7252 u28 28),Z2738,Z2738⟩,Z4086⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4299 u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1137 7),Z5220,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2136,Z5796,Z2136,Z2136⟩,⟨(R u121 Z3056 121),(R Z7760 u28 28),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4679,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1390,Z5311,Z1390,Z1390⟩,⟨Z2295,Z6751,Z2295,Z2295⟩,Z3441⟩,⟨⟨Z657,Z4986,Z657,Z657⟩,⟨Z1706,(R Z5405 u90 90),Z1706,Z1706⟩,⟨(R u121 Z2547 121),Z6870,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3763⟩,⟨⟨Z877,(R Z5124 u84 84),Z877,Z877⟩,⟨Z1924,Z5621,Z1924,Z1924⟩,⟨(R u126 (R u118 Z2809 118) 126),Z7416,(R u126 (R u118 Z2809 118) 126),(R u126 (R u118 Z2809 118) 126)⟩,(R Z4146 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4203,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z968 u84 84),(R Z5166 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1972 u110 110),Z5648,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2862,(R Z7528 u28 28),Z2862,Z2862⟩⟩,⟨⟨Z297,Z4455,Z297,Z297⟩,⟨Z1195,Z5265,Z1195,Z1195⟩,⟨Z2207,Z5848,Z2207,Z2207⟩,⟨Z3257,Z7834,Z3257,Z3257⟩⟩,⟨⟨Z509,(R (R Z4905 u84 84) u90 90),Z509,Z509⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5349 u90 90),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2423,Z6792,Z2423,Z2423⟩,Z3568⟩,⟨⟨(R u7 Z723 7),Z5052,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1764 u100 100),Z5461,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R Z2661 u116 116),(R Z6993 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3835⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4235,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1058 93),(R Z5186 u84 84),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u36 Z2047 36),Z5741,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u57 Z2939 57),Z7615,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z330 71),Z4566,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1233 u84 84),Z5282,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2236,Z5872,Z2236,Z2236⟩,Z3339⟩,⟨⟨(R u76 Z585 76),Z4927,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u93 Z1590 93),(R Z5376 u90 90),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2453 u103 103),Z6817,(R Z2453 u103 103),(R Z2453 u103 103)⟩,Z3672⟩,⟨⟨(R Z783 u12 12),(R (R Z5075 u84 84) u90 90),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u36 Z1823 36),Z5496,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u52 (R u36 Z2678 36) 52),(R Z7132 u28 28),(R u52 (R u36 Z2678 36) 52),(R u52 (R u36 Z2678 36) 52)⟩,Z3883⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4272 u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1103,(R Z5206 u90 90),Z1103,Z1103⟩,⟨(R u57 Z2095 57),Z5769,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3022 57),(R Z7738 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z365 71),Z4639,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1341,Z5298,Z1341,Z1341⟩,⟨(R u36 Z2259 36),Z6733,(R u36 Z2259 36),(R u36 Z2259 36)⟩,Z3388⟩,⟨⟨Z621,(R Z4946 u90 90),Z621,Z621⟩,⟨(R u1 Z1663 1),(R Z5393 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2505 u128 128),Z6852,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3737⟩,⟨⟨(R u1 Z817 1),(R Z5097 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1871,Z5607,Z1871,Z1871⟩,⟨(R (R Z2744 u54 54) u61 61),Z7273,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z4107⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4306 u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1145 7),Z5238,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5805,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z3060 121),Z7777,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4691,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1427,(R Z5318 u90 90),Z1427,Z1427⟩,⟨(R (R Z2319 u46 46) u61 61),Z6761,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3449⟩,⟨⟨Z679,Z5012,Z679,Z679⟩,⟨Z1720,(R Z5409 u90 90),Z1720,Z1720⟩,⟨(R (R Z2585 u54 54) u58 58),Z6880,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3780⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5141 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1937,Z5626,Z1937,Z1937⟩,⟨(R u126 (R u118 Z2816 118) 126),(R Z7446 u28 28),(R u126 (R u118 Z2816 118) 126),(R u126 (R u118 Z2816 118) 126)⟩,(R Z4162 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4214,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u52 Z974 52),(R Z5171 u84 84),(R u52 Z974 52),(R u52 Z974 52)⟩,⟨(R u7 Z1987 7),Z5652,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2875 u103 103),(R Z7578 u28 28),(R Z2875 u103 103),(R Z2875 u103 103)⟩⟩,⟨⟨(R u7 Z306 7),Z4514,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1205,Z5269,Z1205,Z1205⟩,⟨Z2216,Z5855,Z2216,Z2216⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u76 Z525 76),(R Z4912 u84 84),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1560,(R Z5364 u90 90),Z1560,Z1560⟩,⟨Z2431,(R Z6796 u28 28),Z2431,Z2431⟩,Z3610⟩,⟨⟨(R u71 Z740 71),(R Z5060 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u36 Z1770 36),Z5473,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2665,Z7009,Z2665,Z2665⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4239,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1072,(R Z5191 u84 84),Z1072,Z1072⟩,⟨Z2071,Z5751,Z2071,Z2071⟩,⟨(R u57 Z2947 57),(R Z7647 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z336 7),Z4582,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1244 57),Z5286,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2240,Z6717,Z2240,Z2240⟩,Z3353⟩,⟨⟨(R u76 Z589 76),Z4931,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u93 Z1595 93),(R Z5380 u90 90),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2472,(R Z6829 u28 28),Z2472,Z2472⟩,Z3691⟩,⟨⟨(R u76 Z791 76),(R (R Z5080 u84 84) u90 90),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u36 Z1827 36),Z5505,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u52 (R u36 Z2682 36) 52),Z7153,(R u52 (R u36 Z2682 36) 52),(R u52 (R u36 Z2682 36) 52)⟩,(R Z3903 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4281 u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u118 Z1112 118),Z5212,(R u118 Z1112 118),(R u118 Z1112 118)⟩,⟨(R u121 Z2117 121),Z5777,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3032 57),(R Z7744 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z369 71),Z4654,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1369,Z5302,Z1369,Z1369⟩,⟨Z2274,(R Z6738 u28 28),Z2274,Z2274⟩,Z3415⟩,⟨⟨Z632,(R Z4950 u90 90),Z632,Z632⟩,⟨(R u65 Z1692 65),(R Z5397 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2515 57),Z6859,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3754⟩,⟨⟨(R u65 Z843 65),(R Z5116 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1894,Z5611,Z1894,Z1894⟩,⟨Z2757,Z7294,Z2757,Z2757⟩,(R Z4122 u84 84)⟩⟩,⟨⟨⟨Z267,(R Z4311 u90 90),Z267,Z267⟩,⟨(R u71 Z1158 71),Z5242,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2164,Z5816,Z2164,Z2164⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),Z7798,(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z459,Z4700,Z459,Z459⟩,⟨(R u93 Z1484 93),(R Z5323 u90 90),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2339,Z6773,Z2339,Z2339⟩,Z3472⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z5027,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1729,(R Z5414 u90 90),Z1729,Z1729⟩,⟨(R u52 Z2619 52),Z6920,(R u52 Z2619 52),(R u52 Z2619 52)⟩,Z3805⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5148 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5632,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2826,Z7461,Z2826,Z2826⟩,(R Z4170 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z4184 u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z938,(R Z5157 u84 84),Z938,Z938⟩,⟨(R u118 Z1956 118),Z5639,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨Z2840,Z7494,Z2840,Z2840⟩⟩,⟨⟨Z288,Z4362,Z288,Z288⟩,⟨(R u71 Z1169 71),Z5258,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2187 u110 110) u122 122),Z5829,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3211,Z7812,Z3211,Z3211⟩⟩,⟨⟨Z473,Z4715,Z473,Z473⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z5342 u90 90),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨Z2401,(R Z6783 u28 28),Z2401,Z2401⟩,Z3517⟩,⟨⟨(R u7 Z707 7),Z5040,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1756,Z5433,Z1756,Z1756⟩,⟨Z2652,Z6946,Z2652,Z2652⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4223,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u52 Z983 52),(R Z5178 u84 84),(R u52 Z983 52),(R u52 Z983 52)⟩,⟨(R u7 Z1997 7),Z5725,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u52 Z2897 52),(R Z7590 u28 28),(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨(R u71 Z319 71),Z4534,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1223,Z5274,Z1223,Z1223⟩,⟨Z2223,Z5862,Z2223,Z2223⟩,Z3323⟩,⟨⟨(R u76 Z575 76),(R Z4918 u84 84),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R Z1579 u29 29),(R Z5369 u90 90),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2440,(R Z6808 u28 28),Z2440,Z2440⟩,Z3645⟩,⟨⟨(R u71 Z749 71),(R Z5066 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1814 u100 100) u103 103),Z5479,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u52 Z2671 52),Z7082,(R u52 Z2671 52),(R u52 Z2671 52)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4250,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u30 Z1081 30),(R Z5199 u90 90),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R (R Z2079 u100 100) u103 103),Z5758,(R (R Z2079 u100 100) u103 103),(R (R Z2079 u100 100) u103 103)⟩,⟨(R u121 Z2961 121),Z7675,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4602,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1276 121),Z5291,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2245,Z6723,Z2245,Z2245⟩,Z3375⟩,⟨⟨(R u76 Z594 76),Z4936,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1637,(R Z5386 u90 90),Z1637,Z1637⟩,⟨Z2485,(R Z6840 u28 28),Z2485,Z2485⟩,Z3712⟩,⟨⟨Z799,(R (R Z5085 u84 84) u90 90),Z799,Z799⟩,⟨(R u52 (R u36 Z1832 36) 52),Z5599,(R u52 (R u36 Z1832 36) 52),(R u52 (R u36 Z1832 36) 52)⟩,⟨Z2719,(R Z7217 u28 28),Z2719,Z2719⟩,Z4055⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z4292 u90 90),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1129,Z5217,Z1129,Z1129⟩,⟨(R u121 Z2126 121),Z5788,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3047 121),(R Z7753 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4674,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1384,Z5308,Z1384,Z1384⟩,⟨(R u76 Z2284 76),Z6744,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3427⟩,⟨⟨Z652,Z4964,Z652,Z652⟩,⟨(R u65 Z1701 65),(R Z5402 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2541 121),Z6866,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3760⟩,⟨⟨(R u65 Z856 65),(R Z5121 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1921 u103 103),Z5617,(R Z1921 u103 103),(R Z1921 u103 103)⟩,⟨(R u126 (R u118 Z2803 118) 126),Z7388,(R u126 (R u118 Z2803 118) 126),(R u126 (R u118 Z2803 118) 126)⟩,(R Z4130 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4192 u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z964 u84 84),(R Z5162 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1963,Z5643,Z1963,Z1963⟩,⟨Z2856,Z7517,Z2856,Z2856⟩⟩,⟨⟨Z294,Z4442,Z294,Z294⟩,⟨(R u71 Z1175 71),Z5262,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2196,Z5837,Z2196,Z2196⟩,⟨(R (R Z3234 u61 61) u64 64),Z7826,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z484,Z4724,Z484,Z484⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5346 u90 90),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2407,Z6787,Z2407,Z2407⟩,Z3534⟩,⟨⟨(R u7 Z719 7),Z5046,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1761 u100 100),Z5440,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2658,(R Z6961 u28 28),Z2658,Z2658⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4228,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1044 u29 29),(R Z5182 u84 84),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u36 Z2041 36),Z5730,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨Z2914,(R Z7594 u28 28),Z2914,Z2914⟩⟩,⟨⟨(R u71 Z325 71),Z4548,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1230 u84 84),Z5278,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2230,Z5868,Z2230,Z2230⟩,Z3328⟩,⟨⟨(R u76 Z581 76),Z4922,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u93 Z1583 93),(R Z5373 u90 90),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R Z2449 u103 103),Z6813,(R Z2449 u103 103),(R Z2449 u103 103)⟩,Z3663⟩,⟨⟨Z774,(R Z5070 u84 84),Z774,Z774⟩,⟨(R u36 Z1820 36),Z5486,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u52 Z2675 52),(R Z7097 u28 28),(R u52 Z2675 52),(R u52 Z2675 52)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4262 u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u30 Z1090 30),(R Z5203 u90 90),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u57 Z2086 57),Z5765,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3018,Z7698,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z362 71),Z4618,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u30 Z1293 30),Z5295,(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R u36 Z2253 36),Z6728,(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3384⟩,⟨⟨(R u76 Z598 76),(R Z4943 u90 90),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5390 u90 90),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R (R Z2501 u110 110) u128 128),(R Z6845 u28 28),(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z3722⟩,⟨⟨(R u76 Z803 76),(R Z5093 u84 84),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u36 Z1836 36),Z5604,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7253 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z4094⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4302 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1139 7),Z5221,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2140,Z5799,Z2140,Z2140⟩,⟨(R u121 Z3057 121),(R Z7762 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4683,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1391,Z5312,Z1391,Z1391⟩,⟨Z2310,Z6756,Z2310,Z2310⟩,Z3443⟩,⟨⟨Z663,Z4988,Z663,Z663⟩,⟨Z1712,(R Z5406 u90 90),Z1712,Z1712⟩,⟨(R u121 Z2548 121),Z6874,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3775⟩,⟨⟨Z879,(R Z5125 u84 84),Z879,Z879⟩,⟨Z1925,Z5622,Z1925,Z1925⟩,⟨(R u126 (R u118 Z2812 118) 126),Z7427,(R u126 (R u118 Z2812 118) 126),(R u126 (R u118 Z2812 118) 126)⟩,(R Z4147 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4210,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z969,(R Z5167 u84 84),Z969,Z969⟩,⟨(R u7 Z1981 7),Z5649,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2869,Z7547,Z2869,Z2869⟩⟩,⟨⟨Z298,Z4458,Z298,Z298⟩,⟨Z1197,Z5266,Z1197,Z1197⟩,⟨Z2209,Z5850,Z2209,Z2209⟩,⟨(R (R Z3258 u125 125) u128 128),Z7843,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4906 u84 84),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5350 u90 90),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2427,Z6793,Z2427,Z2427⟩,Z3569⟩,⟨⟨(R u7 Z725 7),Z5054,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1765,Z5462,Z1765,Z1765⟩,⟨(R Z2662 u116 116),(R Z6995 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3837⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4236,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1060 93),(R Z5187 u84 84),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u36 Z2048 36),Z5744,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u57 Z2940 57),Z7623,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R (R u71 Z333 71) u103 103),Z4570,(R (R u71 Z333 71) u103 103),(R (R u71 Z333 71) u103 103)⟩,⟨(R Z1234 u84 84),Z5283,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2237,Z6713,Z2237,Z2237⟩,Z3341⟩,⟨⟨(R u76 Z586 76),Z4928,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u93 Z1591 93),(R Z5377 u90 90),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2454,Z6818,Z2454,Z2454⟩,Z3674⟩,⟨⟨(R u76 Z785 76),(R (R Z5077 u84 84) u90 90),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u52 (R u36 Z1824 36) 52),Z5497,(R u52 (R u36 Z1824 36) 52),(R u52 (R u36 Z1824 36) 52)⟩,⟨(R u52 Z2679 52),(R Z7134 u28 28),(R u52 Z2679 52),(R u52 Z2679 52)⟩,Z3884⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4274 u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1105,(R Z5207 u90 90),Z1105,Z1105⟩,⟨(R u57 Z2097 57),Z5771,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z3029 57),(R Z7741 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4644,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1355,Z5299,Z1355,Z1355⟩,⟨Z2269,Z6734,Z2269,Z2269⟩,Z3390⟩,⟨⟨(R Z625 u29 29),(R Z4947 u90 90),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u1 Z1666 1),(R Z5394 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2506 u110 110) u128 128),Z6856,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3738⟩,⟨⟨(R u1 Z823 1),(R Z5099 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1874,Z5608,Z1874,Z1874⟩,⟨(R Z2745 u61 61),Z7275,(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z4111⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4307 u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1146 7),Z5239,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5808,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3071,Z7779,Z3071,Z3071⟩⟩,⟨⟨Z436,Z4695,Z436,Z436⟩,⟨(R u76 Z1430 76),(R Z5319 u90 90),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6764,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3469⟩,⟨⟨Z680,Z5014,Z680,Z680⟩,⟨(R u36 Z1723 36),(R Z5410 u90 90),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u118 Z2605 118),Z6888,(R u118 Z2605 118),(R u118 Z2605 118)⟩,Z3782⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5142 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5627,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u126 (R u118 Z2818 118) 126),(R Z7448 u28 28),(R u126 (R u118 Z2818 118) 126),(R u126 (R u118 Z2818 118) 126)⟩,(R Z4166 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4215,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z976,(R Z5172 u84 84),Z976,Z976⟩,⟨(R u7 Z1990 7),Z5709,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2876 u103 103),Z7581,(R Z2876 u103 103),(R Z2876 u103 103)⟩⟩,⟨⟨(R u7 Z312 7),Z4522,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1210,Z5270,Z1210,Z1210⟩,⟨Z2217,Z5856,Z2217,Z2217⟩,(R Z3263 u125 125)⟩,⟨⟨(R u76 Z526 76),(R Z4913 u84 84),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1571,(R Z5365 u90 90),Z1571,Z1571⟩,⟨Z2433,Z6799,Z2433,Z2433⟩,Z3611⟩,⟨⟨(R u71 Z742 71),(R Z5062 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u36 Z1773 36),Z5474,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u52 Z2667 52),Z7017,(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4243,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1076,(R Z5193 u90 90),Z1076,Z1076⟩,⟨Z2072,Z5752,Z2072,Z2072⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7661,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z337 7),Z4584,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1250 57),Z5287,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2241,Z6718,Z2241,Z2241⟩,Z3355⟩,⟨⟨(R u76 Z590 76),Z4932,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1604,(R Z5381 u90 90),Z1604,Z1604⟩,⟨(R (R Z2475 u46 46) u64 64),Z6831,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3696⟩,⟨⟨(R u76 Z795 76),(R (R Z5081 u84 84) u90 90),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u52 (R u36 Z1828 36) 52),Z5506,(R u52 (R u36 Z1828 36) 52),(R u52 (R u36 Z1828 36) 52)⟩,⟨(R u52 (R u36 Z2683 36) 52),Z7154,(R u52 (R u36 Z2683 36) 52),(R u52 (R u36 Z2683 36) 52)⟩,Z3931⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4282 u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1114,Z5213,Z1114,Z1114⟩,⟨(R u121 Z2119 121),Z5778,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3033 57),(R Z7745 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z370 71),Z4659,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1372,Z5303,Z1372,Z1372⟩,⟨(R u76 Z2275 76),Z6740,(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3417⟩,⟨⟨(R u93 Z635 93),(R Z4951 u90 90),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u65 Z1694 65),(R Z5398 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2516 57),Z6860,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3756⟩,⟨⟨(R u65 Z849 65),(R Z5117 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1902,Z5613,Z1902,Z1902⟩,⟨Z2758,Z7300,Z2758,Z2758⟩,(R Z4123 u84 84)⟩⟩,⟨⟨⟨Z268,Z4330,Z268,Z268⟩,⟨(R u71 Z1161 71),Z5243,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2171,Z5818,Z2171,Z2171⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),Z7799,(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R Z461 u12 12),Z4702,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u93 Z1485 93),(R Z5324 u90 90),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6775,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3475⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z5030,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1732,(R Z5415 u90 90),Z1732,Z1732⟩,⟨(R u52 Z2620 52),Z6925,(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3806⟩,⟨⟨Z919,(R Z5150 u84 84),Z919,Z919⟩,⟨(R (R Z1950 u46 46) u54 54),Z5635,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2827,Z7468,Z2827,Z2827⟩,(R Z4172 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25788 ok25788)
