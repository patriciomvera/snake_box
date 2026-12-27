import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s24253 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 774702703086764056) (lf 155653) (lf 155653)) (node (lf 1351717) (lf 918833287546896436) (lf 1351717) (lf 1351717)) (node (lf 129207314768067) (lf 128658296324192) (lf 129207314768067) (lf 129207314768067)) (lf 3506485)) (node (node (lf 1400971) (lf 1053967667331629080) (lf 1400971) (lf 1400971)) (node (lf 1417261) (lf 116560715481152) (lf 1417261) (lf 1417261)) (node (lf 981901281160872082) (lf 13154189380) (lf 981901281160872082) (lf 981901281160872082)) (lf 3473785)) (node (node (lf 12013756563) (lf 128653330137116) (lf 12013756563) (lf 12013756563)) (node (lf 12416622757) (lf 112157702848576) (lf 12416622757) (lf 12416622757)) (node (lf 61029942616135) (lf 828755799991205910) (lf 61029942616135) (lf 61029942616135)) (lf 119858848129076)) (node (node (lf 8043618172539877081226) (lf 981901278542725164) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 117111478853827) (lf 954875279242330188) (lf 117111478853827) (lf 117111478853827)) (node (lf 25233924200) (lf 108864000032838) (lf 25233924200) (lf 25233924200)) (lf 119860189790215))) (node (node (node (lf 1597575) (lf 1053941279052169240) (lf 1597575) (lf 1597575)) (node (lf 15369347237) (lf 1026940573888315444) (lf 15369347237) (lf 15369347237)) (node (lf 114912724082829) (lf 87970057289736) (lf 114912724082829) (lf 114912724082829)) (lf 3162439)) (node (node (lf 7527046280383705464964) (lf 774704905868115996) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3288719399) (lf 954875283671515212) (lf 3288719399) (lf 3288719399)) (node (lf 14564360392) (lf 747672311913824264) (lf 14564360392) (lf 14564360392)) (lf 900803497418096664)) (node (node (lf 14295670941) (lf 1053968767111708700) (lf 14295670941) (lf 14295670941)) (node (lf 12416622745) (lf 15705260096) (lf 12416622745) (lf 12416622745)) (node (lf 57731273498697) (lf 118757322981398) (lf 57731273498697) (lf 57731273498697)) (lf 102266795638795)) (node (node (lf 4228112407) (lf 1026915281094344748) (lf 4228112407) (lf 4228112407)) (node (lf 8412634141899923931268) (lf 128656551641164) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 3449251) (lf 118760544206918) (lf 3449251) (lf 3449251)) (lf 9060483158))) (node (node (node (lf 1122437) (lf 102264782913560) (lf 1122437) (lf 1122437)) (node (lf 15503646887) (lf 1035926878395613236) (lf 15503646887) (lf 15503646887)) (node (lf 14027448519) (lf 14496743446) (lf 14027448519) (lf 14027448519)) (lf 3473749)) (node (node (lf 1695903) (lf 8412535038512355262492) (lf 1695903) (lf 1695903)) (node (lf 16040452263) (lf 12483166294) (lf 16040452263) (lf 16040452263)) (node (lf 53332690001951) (lf 936823496263729160) (lf 53332690001951) (lf 53332690001951)) (lf 954848891969896476)) (node (node (lf 819738705199775878) (lf 810742498980167724) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12819325103) (lf 8053981248) (lf 12819325103) (lf 12819325103)) (node (lf 1957999) (lf 972886381901168672) (lf 1957999) (lf 1957999)) (lf 12483354710)) (node (node (lf 53328528793625) (lf 954865387664212020) (lf 53328528793625) (lf 53328528793625)) (node (lf 57729259987013) (lf 1026937271326900308) (lf 57729259987013) (lf 57729259987013)) (lf 3522835) (lf 9060679776))) (node (node (node (lf 1122313) (lf 918817894920978456) (lf 1122313) (lf 1122313)) (node (lf 10994466657705893576714) (lf 900819989085880374) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 62128917192777) (lf 12349390886) (lf 62128917192777) (lf 62128917192777)) (lf 3506533)) (node (node (lf 14026940557) (lf 1035913683047809052) (lf 14026940557) (lf 14026940557)) (node (lf 12550840499) (lf 15704998000) (lf 12550840499) (lf 12550840499)) (node (lf 15772442819) (lf 972870987395973132) (lf 15772442819) (lf 15772442819)) (lf 1026915282369413164)) (node (node (lf 14564139161) (lf 94564442964012) (lf 14564139161) (lf 14564139161)) (node (lf 15235326147) (lf 119860190117960) (lf 15235326147) (lf 15235326147)) (node (lf 1657386792662138928) (lf 8781587019075087368230) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 116557561364544)) (node (node (lf 88521290481808) (lf 98964100087860) (lf 88521290481808) (lf 88521290481808)) (node (lf 972891882211819716) (lf 15705260128) (lf 972891882211819716) (lf 972891882211819716)) (lf 3227943) (lf 8053981195)))) (node (node (node (node (lf 548875) (lf 1053936881005592600) (lf 548875) (lf 548875)) (node (lf 55528894275589) (lf 8412670159695316156468) (lf 55528894275589) (lf 55528894275589)) (node (lf 8634058123378647646346) (lf 15704457312) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 3522871)) (node (node (lf 80999653353768227677749252) (lf 1035911484695953432) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941055082509) (lf 125356808634432) (lf 26941055082509) (lf 26941055082509)) (node (lf 22817710148) (lf 14497218640) (lf 22817710148) (lf 22817710148)) (lf 3219847)) (node (node (lf 14295441555) (lf 128657491460124) (lf 14295441555) (lf 14295441555)) (node (lf 170428463505446) (lf 116554675683392) (lf 170428463505446) (lf 170428463505446)) (node (lf 1612349146718330950) (lf 882806692101259286) (lf 1612349146718330950) (lf 1612349146718330950)) (lf 98962489376779)) (node (node (lf 1279039888305635340) (lf 954857687056285740) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 125908377182403) (lf 119860458553420) (lf 125908377182403) (lf 125908377182403)) (node (lf 1958111) (lf 14497022056) (lf 1958111) (lf 1958111)) (lf 1026930675263766600))) (node (node (node (lf 1335443) (lf 819738699360550936) (lf 1335443) (lf 1335443)) (node (lf 125906229502117) (lf 119858848006196) (lf 125906229502117) (lf 125906229502117)) (node (lf 114362968260748) (lf 87970325725196) (lf 114362968260748) (lf 114362968260748)) (lf 3408201)) (node (node (lf 1187979) (lf 7527082315773431414812) (lf 1187979) (lf 1187979)) (node (lf 4228243499) (lf 1026932877709574220) (lf 4228243499) (lf 4228243499)) (node (lf 119311240331416) (lf 936849886690279432) (lf 119311240331416) (lf 119311240331416)) (lf 1026904286984699928)) (node (node (lf 954862087519273106) (lf 128653330415644) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 104466155454634) (lf 15704260672) (lf 104466155454634) (lf 104466155454634)) (node (lf 66528037642341) (lf 828753601639006240) (lf 66528037642341) (lf 66528037642341)) (lf 119858982346806)) (node (node (lf 10805829783) (lf 128654404157484) (lf 10805829783) (lf 10805829783)) (node (lf 56630687899719) (lf 1026940576035799124) (lf 56630687899719) (lf 56630687899719)) (node (lf 3178761) (lf 130856380121192) (lf 3178761) (lf 3178761)) (lf 9060679766))) (node (node (node (lf 1351813) (lf 119856968499224) (lf 1351813) (lf 1351813)) (node (lf 11208532105) (lf 102266795720758) (lf 11208532105) (lf 11208532105)) (node (lf 14966972619) (lf 111061009776666) (lf 14966972619) (lf 14966972619)) (lf 3408215)) (node (node (lf 1140957193) (lf 954865386053599260) (lf 1140957193) (lf 1140957193)) (node (lf 62125695688749) (lf 15705260218) (lf 62125695688749) (lf 62125695688749)) (node (lf 122610177917086) (lf 7453160222693544607756) (lf 122610177917086) (lf 122610177917086)) (lf 85768349646859)) (node (node (lf 18143619768329) (lf 900822191598796844) (lf 18143619768329) (lf 18143619768329)) (node (lf 860289795624386718) (lf 8412634141893413404744) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 16040943847) (lf 765702103586127908) (lf 16040943847) (lf 16040943847)) (lf 125356808921188)) (node (node (lf 35736342700049) (lf 1035930180957028404) (lf 35736342700049) (lf 35736342700049)) (node (lf 57729259986953) (lf 128657088512084) (lf 57729259986953) (lf 57729259986953)) (lf 3408153) (lf 128658162409572))) (node (node (node (lf 9740205143287027277830) (lf 83570400608280) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 102815948431523) (lf 119858982158390) (lf 102815948431523) (lf 102815948431523)) (node (lf 101553901283135817486237712) (lf 12349472816) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3285391)) (node (node (lf 11879587985) (lf 900805693824106524) (lf 11879587985) (lf 11879587985)) (node (lf 12282388643) (lf 954873077803057216) (lf 12282388643) (lf 12282388643)) (node (lf 57731139018789) (lf 101164465848332) (lf 57731139018789) (lf 57731139018789)) (lf 94567329103916)) (node (node (lf 102815008792731) (lf 7527172396562072010796) (lf 102815008792731) (lf 102815008792731)) (node (lf 14161633475) (lf 8486529204579442917448) (lf 14161633475) (lf 14161633475)) (node (lf 2023635) (lf 118758665158698) (lf 2023635) (lf 2023635)) (lf 9060483136)) (node (node (lf 2885984291) (lf 981894682009731124) (lf 2885984291) (lf 2885984291)) (node (lf 972891882211819656) (lf 128658163056740) (lf 972891882211819656) (lf 972891882211819656)) (lf 3260715) (lf 702645109048705048)))) (node (node (node (node (lf 1106053) (lf 810731500105793560) (lf 1106053) (lf 1106053)) (node (lf 10773348927599370608644) (lf 954862085102796852) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 44535388921869) (lf 128658162188388) (lf 44535388921869) (lf 44535388921869)) (lf 3350935)) (node (node (lf 112710479126669) (lf 83570937692184) (lf 112710479126669) (lf 112710479126669)) (node (lf 1351106279510409228) (lf 918844287629230152) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14295916741) (lf 972854494452875272) (lf 14295916741) (lf 14295916741)) (lf 9060401163)) (node (node (lf 10537345157) (lf 1035913683048071196) (lf 10537345157) (lf 10537345157)) (node (lf 7010591510958326464662) (lf 116555749425216) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135805189808295) (lf 999900282413105174) (lf 135805189808295) (lf 135805189808295)) (lf 128654941184052)) (node (node (lf 10537361549) (lf 119858311069740) (lf 10537361549) (lf 10537361549)) (node (lf 125908377215173) (lf 112158239883340) (lf 125908377215173) (lf 125908377215173)) (node (lf 16577847487) (lf 972886384317087812) (lf 16577847487) (lf 16577847487)) (lf 109960223391816))) (node (node (node (lf 1089541) (lf 918836588766134296) (lf 1089541) (lf 1089541)) (node (lf 56628540203047) (lf 98963563479092) (lf 56628540203047) (lf 56628540203047)) (node (lf 6376005711) (lf 107761535320076) (lf 6376005711) (lf 6376005711)) (lf 3440973)) (node (node (lf 1695889) (lf 8412526031313100505116) (lf 1695889) (lf 1695889)) (node (lf 11879702699) (lf 112162669264972) (lf 11879702699) (lf 11879702699)) (node (lf 120410684874907) (lf 7305793433487435923464) (lf 120410684874907) (lf 120410684874907)) (lf 83572212826136)) (node (node (lf 1237015) (lf 7527082324569524437036) (lf 1237015) (lf 1237015)) (node (lf 1564735) (lf 128658162090048) (lf 1564735) (lf 1564735)) (node (lf 131407411962027) (lf 891813892027105312) (lf 131407411962027) (lf 131407411962027)) (lf 128655075369014)) (node (node (lf 12819095707) (lf 981884786404933684) (lf 12819095707) (lf 12819095707)) (node (lf 127007486189767) (lf 119860995489876) (lf 127007486189767) (lf 127007486189767)) (lf 3326217) (lf 14630715403))) (node (node (node (lf 73735) (lf 83570400428056) (lf 73735) (lf 73735)) (node (lf 12416589961) (lf 102266796179510) (lf 12416589961) (lf 12416589961)) (node (lf 1712209) (lf 12349341728) (lf 1712209) (lf 1712209)) (lf 3408225)) (node (node (lf 3288473609) (lf 102265051283484) (lf 3288473609) (lf 3288473609)) (node (lf 62125695672337) (lf 15704997984) (lf 62125695672337) (lf 62125695672337)) (node (lf 193520556703776) (lf 828750301761896460) (lf 193520556703776) (lf 193520556703776)) (lf 85770967646236)) (node (node (lf 10805780631) (lf 102266124894252) (lf 10805780631) (lf 10805780631)) (node (lf 1441187619047604256) (lf 1053958874459701320) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 16040943791) (lf 118758262505508) (lf 16040943791) (lf 16040943791)) (lf 12483354736)) (node (node (lf 87045020344130017658339344) (lf 918833285130879028) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 57729796874249) (lf 125351037239382) (lf 57729796874249) (lf 57729796874249)) (lf 3440925) (lf 126452897808486))) (node (node (node (lf 7379382255801213173892) (lf 128657491427352) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 129204361715875) (lf 1053967669344895030) (lf 129204361715875) (lf 129204361715875)) (node (lf 114912791199888) (lf 13289062470) (lf 114912791199888) (lf 114912791199888)) (lf 3457393)) (node (node (lf 150634838016019) (lf 918820093944234012) (lf 150634838016019) (lf 150634838016019)) (node (lf 6863008549520194945170) (lf 1035937872303685696) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1603338648727093284) (lf 6125039690877872898070) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 98965106720820)) (node (node (lf 120409073885339) (lf 900814491527741484) (lf 120409073885339) (lf 120409073885339)) (node (lf 55530505150531) (lf 1053968770064498760) (lf 55530505150531) (lf 55530505150531)) (node (lf 1728691) (lf 1071975470382039088) (lf 1728691) (lf 1728691)) (lf 15704580160)) (node (node (lf 12013838499) (lf 1053952276047659060) (lf 12013838499) (lf 12013838499)) (node (lf 120410416455883) (lf 126458467909734) (lf 120410416455883) (lf 120410416455883)) (lf 3506477) (lf 981870490874511384)))) (node (node (node (node (lf 1597573) (lf 981883685014241304) (lf 1597573) (lf 1597573)) (node (lf 99517413499043) (lf 128654940749876) (lf 99517413499043) (lf 99517413499043)) (node (lf 12248998395249496195084) (lf 128658296471654) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 3506497)) (node (node (lf 112711552835717) (lf 981879287236100124) (lf 112711552835717) (lf 112711552835717)) (node (lf 792728653582860428) (lf 1026930678686318664) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 188022797295686) (lf 828750301493461000) (lf 188022797295686) (lf 188022797295686)) (lf 774702707851493400)) (node (node (lf 14295441541) (lf 8486529180390187106332) (lf 14295441541) (lf 14295441541)) (node (lf 9076653869361651826838) (lf 7516897344) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1108012517094375590) (lf 7674728322658879438870) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 98965107179572)) (node (node (lf 4228128799) (lf 94565516967980) (lf 4228128799) (lf 4228128799)) (node (lf 125907840311429) (lf 1053968770332934220) (lf 125907840311429) (lf 125907840311429)) (node (lf 3187075) (lf 118760409989188) (lf 3187075) (lf 3187075)) (lf 1026937272333533268))) (node (node (node (lf 2483134469) (lf 1026922979823222808) (lf 2483134469) (lf 2483134469)) (node (lf 12282290339) (lf 1026919678603984948) (lf 12282290339) (lf 12282290339)) (node (lf 6375989319) (lf 9396092940) (lf 6375989319) (lf 6375989319)) (lf 3178833)) (node (node (lf 1302663) (lf 810733702887145500) (lf 1302663) (lf 1302663)) (node (lf 11745452199) (lf 128657089052756) (lf 11745452199) (lf 11745452199)) (node (lf 120410617757850) (lf 7674737322161552801800) (lf 120410617757850) (lf 120410617757850)) (lf 819740903148535836)) (node (node (lf 84023517438318590189256710) (lf 8412526040109193527340) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1432179319744348190) (lf 126451354222656) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 130857656139946) (lf 101165808025632) (lf 130857656139946) (lf 130857656139946)) (lf 12483354688)) (node (node (lf 14966841503) (lf 819754096281436212) (lf 14966841503) (lf 14966841503)) (node (lf 1035941177416278150) (lf 116555749523540) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 3244303) (lf 126452897726560))) (node (node (node (lf 1122439) (lf 900803496411463704) (lf 1122439) (lf 1122439)) (node (lf 101166211170440) (lf 100062001102902) (lf 101166211170440) (lf 101166211170440)) (node (lf 62127843418185) (lf 14496825376) (lf 62127843418185) (lf 62127843418185)) (lf 3539297)) (node (node (lf 5436219409) (lf 85767678853148) (lf 5436219409) (lf 5436219409)) (node (lf 11879702701) (lf 125356808732772) (lf 11879702701) (lf 11879702701)) (node (lf 15369789603) (lf 972867688861040652) (lf 15369789603) (lf 15369789603)) (lf 94562295316491)) (node (node (lf 10805780617) (lf 918828887084367916) (lf 10805780617) (lf 10805780617)) (node (lf 5033746499) (lf 119860189986888) (lf 5033746499) (lf 5033746499)) (node (lf 62129856913457) (lf 1071957877524906022) (lf 62129856913457) (lf 62129856913457)) (lf 12483387512)) (node (node (lf 725166411895472272) (lf 1026919677798383668) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 119311039013063) (lf 15704391766) (lf 119311039013063) (lf 119311039013063)) (lf 3178789) (lf 15704580216))) (node (node (node (lf 352267) (lf 1035911484024815640) (lf 352267) (lf 352267)) (node (lf 8633859947400709554314) (lf 128655075246134) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14295916739) (lf 1507432) (lf 14295916739) (lf 14295916739)) (lf 3375481)) (node (node (lf 1728659) (lf 1053958871506911260) (lf 1728659) (lf 1728659)) (node (lf 20669964324) (lf 954875276826345536) (lf 20669964324) (lf 20669964324)) (node (lf 125909249589412) (lf 972867689532129302) (lf 125909249589412) (lf 125909249589412)) (lf 918833289358835764)) (node (node (lf 6862900449933387776138) (lf 8412634126500250615852) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 55531042086981) (lf 128656283205704) (lf 55531042086981) (lf 55531042086981)) (node (lf 16577781943) (lf 118760410644548) (lf 16577781943) (lf 16577781943)) (lf 8053587979)) (node (node (lf 15235080355) (lf 981896881033019444) (lf 15235080355) (lf 15235080355)) (node (lf 129207314784459) (lf 1035953265466703968) (lf 129207314784459) (lf 129207314784459)) (lf 3375413) (lf 1053928084912439320))))) (node (node (node (node (node (lf 286725) (lf 7822194189957278826520) (lf 286725) (lf 286725)) (node (lf 55528357404707) (lf 918833288083767348) (lf 55528357404707) (lf 55528357404707)) (node (lf 8043708269824413548682) (lf 126451354222688) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 3522869)) (node (node (lf 1663115) (lf 1026904285441196056) (lf 1663115) (lf 1663115)) (node (lf 26941055131685) (lf 12482953280) (lf 26941055131685) (lf 26941055131685)) (node (lf 1744981) (lf 14497136710) (lf 1744981) (lf 1744981)) (lf 3506553)) (node (node (lf 14161240211) (lf 85769423863836) (lf 14161240211) (lf 14161240211)) (node (lf 101167217918116) (lf 112158239719488) (lf 101167217918116) (lf 101167217918116)) (node (lf 61029942616103) (lf 828759098526138390) (lf 61029942616103) (lf 61029942616103)) (lf 119858847449099)) (node (node (lf 1286173) (lf 954857685445673004) (lf 1286173) (lf 1286173)) (node (lf 125907571876035) (lf 128656551362636) (lf 125907571876035) (lf 125907571876035)) (node (lf 2023663) (lf 1071965575314260038) (lf 2023663) (lf 2023663)) (lf 119860190306376))) (node (node (node (lf 1204363) (lf 810731503327019032) (lf 1204363) (lf 1204363)) (node (lf 12148056197) (lf 1035947773143072820) (lf 12148056197) (lf 12148056197)) (node (lf 112713566560397) (lf 12349145096) (lf 112713566560397) (lf 112713566560397)) (lf 3211591)) (node (node (lf 7527046286980976582794) (lf 6715425576528734748700) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 4228259887) (lf 112162668986444) (lf 4228259887) (lf 4228259887)) (node (lf 14564360344) (lf 972874285662470152) (lf 14564360344) (lf 14564360344)) (lf 954846692946640920)) (node (node (lf 14295670917) (lf 1035913683719208988) (lf 14295670917) (lf 14295670917)) (node (lf 101717040857240) (lf 14630649920) (lf 101717040857240) (lf 101717040857240)) (node (lf 66528037642343) (lf 1071939182069088278) (lf 66528037642343) (lf 66528037642343)) (lf 900819990092513334)) (node (node (lf 6375596055) (lf 1035922479812231212) (lf 6375596055) (lf 6375596055)) (node (lf 8412670170696942895236) (lf 112158240014412) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 3482023) (lf 118761215295568) (lf 3482023) (lf 3482023)) (lf 125353386082390))) (node (node (node (lf 1155205) (lf 900803493190172696) (lf 1155205) (lf 1155205)) (node (lf 8486322024707295297670) (lf 128654940962868) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14966989007) (lf 10067181590) (lf 14966989007) (lf 14966989007)) (lf 3490133)) (node (node (lf 1695919) (lf 819740901605031964) (lf 1695919) (lf 1695919)) (node (lf 16040583343) (lf 12483231830) (lf 16040583343) (lf 16040583343)) (node (lf 1576312652513787934) (lf 118756383457288) (lf 1576312652513787934) (lf 1576312652513787934)) (lf 85770967367708)) (node (node (lf 819742003801809030) (lf 981884785868062764) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 12819325087) (lf 7822338331533634011208) (lf 12819325087) (lf 12819325087)) (node (lf 62129856897103) (lf 891800694129475616) (lf 62129856897103) (lf 62129856897103)) (lf 14631256203)) (node (node (lf 35736342732825) (lf 119859251150900) (lf 35736342732825) (lf 35736342732825)) (node (lf 40136939708425) (lf 1035944470044786772) (lf 40136939708425) (lf 40136939708425)) (lf 3162391) (lf 8053850123))) (node (node (node (lf 9739988966106397196292) (lf 954846690329395224) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 10994466657705893576714) (lf 981896881167237174) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 62127843385361) (lf 14496874534) (lf 62127843385361) (lf 62127843385361)) (lf 3539301)) (node (node (lf 10805715081) (lf 128653329956892) (lf 10805715081) (lf 10805715081)) (node (lf 12148170915) (lf 15704998008) (lf 12148170915) (lf 12148170915)) (node (lf 15772442787) (lf 765688909446594572) (lf 15772442787) (lf 15772442787)) (lf 128654403534855)) (node (node (lf 119309428072601) (lf 128654403698732) (lf 119309428072601) (lf 119309428072601)) (node (lf 13624729795) (lf 119860190183496) (lf 13624729795) (lf 13624729795)) (node (lf 1657386792661942320) (lf 118758396723238) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 9060401216)) (node (node (lf 88521156264080) (lf 7527172400960118521908) (lf 88521156264080) (lf 88521156264080)) (node (lf 7969930299079227113608) (lf 14630649952) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 3309863) (lf 9329115248)))) (node (node (node (node (lf 286739) (lf 774702706307989528) (lf 286739) (lf 286739)) (node (lf 10773132750418740527108) (lf 8486457135990288580660) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8634058124478159274122) (lf 8053981280) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 3244351)) (node (node (lf 81000834017446539126980612) (lf 1035911485232824344) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1351106279510458404) (lf 15704997952) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 22817710148) (lf 13959495760) (lf 22817710148) (lf 22817710148)) (lf 3416479)) (node (node (lf 12147990675) (lf 119857237327900) (lf 12147990675) (lf 12147990675)) (node (lf 170428463505430) (lf 1026937269984591936) (lf 170428463505430) (lf 170428463505430)) (node (lf 131407143526599) (lf 891813891356016662) (lf 131407143526599) (lf 131407143526599)) (lf 98965375418420)) (node (node (lf 156132597514252) (lf 94566053756972) (lf 156132597514252) (lf 156132597514252)) (node (lf 117111747322053) (lf 119860458618956) (lf 117111747322053) (lf 117111747322053)) (node (lf 1958079) (lf 130854232637544) (lf 1958079) (lf 1958079)) (lf 1035937874518523976))) (node (node (node (lf 1597587) (lf 8412535036313332006936) (lf 1597587) (lf 1597587)) (node (lf 125905692565637) (lf 1026919677798645812) (lf 125905692565637) (lf 125905692565637)) (node (lf 112713499443340) (lf 90169349013516) (lf 112713499443340) (lf 112713499443340)) (lf 3457353)) (node (node (lf 1187975) (lf 7822230220953321111580) (lf 1187975) (lf 1187975)) (node (lf 4228243495) (lf 1035940076964331596) (lf 4228243495) (lf 4228243495)) (node (lf 122610245066955) (lf 118759604944904) (lf 122610245066955) (lf 122610245066955)) (lf 1035911486239457304)) (node (node (lf 954862087250788484) (lf 85769960947740) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 104466155454618) (lf 7516979264) (lf 104466155454618) (lf 104466155454618)) (node (lf 62129454227529) (lf 7305703374689027883040) (lf 62129454227529) (lf 62129454227529)) (lf 100064618610742)) (node (node (lf 12819112095) (lf 94566053969964) (lf 12819112095) (lf 12819112095)) (node (lf 98530627489893313900199942) (lf 1035947775290556500) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 3211529) (lf 14630518791))) (node (node (node (lf 1613957) (lf 83569326686232) (lf 1613957) (lf 1613957)) (node (lf 12416589991) (lf 918836590779400246) (lf 12416589991) (lf 12416589991)) (node (lf 16040714443) (lf 14496776218) (lf 16040714443) (lf 16040714443)) (lf 3424599)) (node (node (lf 3288473613) (lf 119859250954268) (lf 3288473613) (lf 3288473613)) (node (lf 62126769446959) (lf 14631256176) (lf 62126769446959) (lf 62126769446959)) (node (lf 193520556818512) (lf 7674521151578461880332) (lf 193520556818512) (lf 193520556818512)) (lf 128653330538524)) (node (node (lf 153933775577110) (lf 918836590108311596) (lf 153933775577110) (lf 153933775577110)) (node (lf 35738356162593) (lf 1053954476413124680) (lf 35738356162593) (lf 35738356162593)) (node (lf 131407411994831) (lf 972874287541518372) (lf 131407411994831) (lf 131407411994831)) (lf 125356808953956)) (node (node (lf 53328528744465) (lf 128655344173108) (lf 53328528744465) (lf 53328528744465)) (node (lf 57729796874309) (lf 116556286525524) (lf 57729796874309) (lf 57729796874309)) (lf 3490073) (lf 125353386180708))) (node (node (node (lf 13490004101) (lf 83570937479192) (lf 13490004101) (lf 13490004101)) (node (lf 129204227498147) (lf 119858982223926) (lf 129204227498147) (lf 129204227498147)) (node (lf 114912858317001) (lf 114361021104176) (lf 114912858317001) (lf 114912858317001)) (lf 3342703)) (node (node (lf 14027071633) (lf 1053952274437046300) (lf 14027071633) (lf 14027071633)) (node (lf 12282388627) (lf 109956934729792) (lf 12282388627) (lf 12282388627)) (node (lf 195720049893444) (lf 972881982512414732) (lf 195720049893444) (lf 195720049893444)) (lf 819754097288069172)) (node (node (lf 120407194837147) (lf 7822320301741961707564) (lf 120407194837147) (lf 120407194837147)) (node (lf 15235375299) (lf 1053967670552854600) (lf 15235375299) (lf 15235375299)) (node (lf 2023603) (lf 972881984928333872) (lf 2023603) (lf 2023603)) (lf 125353386082368)) (node (node (lf 2886000675) (lf 900818887963639860) (lf 2886000675) (lf 2886000675)) (node (lf 972891882211803272) (lf 125358956216420) (lf 972891882211803272) (lf 972891882211803272)) (lf 3391789) (lf 7379400274593406222360)))) (node (node (node (node (lf 1138821) (lf 7379508360984463310872) (lf 1138821) (lf 1138821)) (node (lf 11611185315) (lf 119858847727668) (lf 11611185315) (lf 11611185315)) (node (lf 42336231399437) (lf 128658162253924) (lf 42336231399437) (lf 42336231399437)) (lf 3408193)) (node (node (lf 112711552868493) (lf 6641602571436743295004) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318390292621) (lf 954873084648259656) (lf 97318390292621) (lf 97318390292621)) (node (lf 14564368581) (lf 5903633718300100444168) (lf 14564368581) (lf 14564368581)) (lf 9060483083)) (node (node (lf 12147990681) (lf 128653330219036) (lf 12147990681) (lf 12147990681)) (node (lf 9076653869361651925158) (lf 116556286296128) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108016365720846534) (lf 101165136936982) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 98963563118599)) (node (node (lf 10805813389) (lf 119858311135276) (lf 10805813389) (lf 10805813389)) (node (lf 125907571875973) (lf 8486529206778466173004) (lf 125907571875973) (lf 125907571875973)) (node (lf 16577716415) (lf 891820485338775620) (lf 16577716415) (lf 16577716415)) (lf 109960223457352))) (node (node (node (lf 872488965) (lf 954865385785163800) (lf 872488965) (lf 872488965)) (node (lf 10846928735012479320070) (lf 98964100350004) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 7449747535) (lf 114358605185036) (lf 7449747535) (lf 7449747535)) (lf 3457357)) (node (node (lf 1302667) (lf 8486313007608072929308) (lf 1302667) (lf 1302667)) (node (lf 11879702695) (lf 119860996030548) (lf 11879702695) (lf 11879702695)) (node (lf 122060489244874) (lf 7674728314962298044424) (lf 122060489244874) (lf 122060489244874)) (lf 774704900767711243)) (node (node (lf 47832447000599) (lf 7822230229749414133804) (lf 47832447000599) (lf 47832447000599)) (node (lf 35738356211759) (lf 125351842578496) (lf 35738356211759) (lf 35738356211759)) (node (lf 131407411765419) (lf 936849888300892192) (lf 131407411765419) (lf 131407411765419)) (lf 100064618741814)) (node (node (lf 14966579355) (lf 819754094670823476) (lf 14966579355) (lf 14966579355)) (node (lf 927851487757353094) (lf 1026937269984690260) (lf 927851487757353094) (lf 927851487757353094)) (lf 3244301) (lf 14630871160))) (node (node (node (lf 188423) (lf 83570937298968) (lf 188423) (lf 188423)) (node (lf 828759099600830600) (lf 900819985864589366) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 53331750412365) (lf 104464342564896) (lf 53331750412365) (lf 53331750412365)) (lf 3440993)) (node (node (lf 5435957257) (lf 102265051349020) (lf 5435957257) (lf 5435957257)) (node (lf 62126769446929) (lf 12483231840) (lf 62126769446929) (lf 62126769446929)) (node (lf 15504023779) (lf 7674566187574735667212) (lf 15504023779) (lf 15504023779)) (lf 85769960259595)) (node (node (lf 10268893321) (lf 1026922981165400108) (lf 10268893321) (lf 10268893321)) (node (lf 175926222913568) (lf 954873079682203720) (lf 175926222913568) (lf 175926222913568)) (node (lf 16040911055) (lf 972874287675736102) (lf 16040911055) (lf 16040911055)) (lf 12483387504)) (node (node (lf 87046200935750735069642768) (lf 954862082686713908) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 12101532530700077023300) (lf 8053850198) (lf 12101532530700077023300) (lf 12101532530700077023300)) (lf 3473693) (lf 126452897874022))) (node (node (node (lf 1138699) (lf 119856968892440) (lf 1138699) (lf 1138699)) (node (lf 129205167055019) (lf 1026920778115612726) (lf 129205167055019) (lf 129205167055019)) (node (lf 114912791167120) (lf 13960151120) (lf 114912791167120) (lf 114912791167120)) (lf 3482023)) (node (node (lf 1237139) (lf 981901277468983324) (lf 1237139) (lf 1237139)) (node (lf 1482805) (lf 128656282812480) (lf 1482805) (lf 1482805)) (node (lf 125909316706469) (lf 828750302432985110) (lf 125909316706469) (lf 125909316706469)) (lf 98960341893131)) (node (node (lf 102815008776339) (lf 7822338316140471222316) (lf 102815008776339) (lf 102815008776339)) (node (lf 46734412161093) (lf 1035937872975020104) (lf 46734412161093) (lf 46734412161093)) (node (lf 135255098540210) (lf 891817192172601406) (lf 135255098540210) (lf 135255098540210)) (lf 15703998475)) (node (node (lf 15235063971) (lf 900818889037381684) (lf 15235063971) (lf 15235063971)) (node (lf 129206509478091) (lf 15705260144) (lf 129206509478091) (lf 129206509478091)) (lf 3522861) (lf 702645111196188696)))) (node (node (node (node (lf 1138823) (lf 810731502253277208) (lf 1138823) (lf 1138823)) (node (lf 125905692565667) (lf 98963563397172) (lf 125905692565667) (lf 125905692565667)) (node (lf 1495239061920104460) (lf 126451891175526) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 3522881)) (node (node (lf 112711552966797) (lf 774704904257503260) (lf 112711552966797) (lf 112711552966797)) (node (lf 96768634470540) (lf 128656283746376) (lf 96768634470540) (lf 96768634470540)) (node (lf 188022797295638) (lf 972865489569316872) (lf 188022797295638) (lf 188022797295638)) (lf 810731499300257799)) (node (node (lf 14295670937) (lf 1053967667600064540) (lf 14295670937) (lf 14295670937)) (node (lf 9076653868811560468630) (lf 8053768256) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1108016365720617126) (lf 972886381230080022) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 98965375615028)) (node (node (lf 6375612447) (lf 94566053838892) (lf 6375612447) (lf 6375612447)) (node (lf 125908377182341) (lf 1035940071998275660) (lf 125908377182341) (lf 125908377182341)) (node (lf 3195139) (lf 972891882009526342) (lf 3195139) (lf 3195139)) (lf 1035944471588290644))) (node (node (node (lf 4630618117) (lf 1035930179077980184) (lf 4630618117) (lf 4630618117)) (node (lf 15503515811) (lf 1026919679140855860) (lf 15503515811) (lf 15503515811)) (node (lf 7449731143) (lf 87970996813846) (lf 7449731143) (lf 7449731143)) (lf 3342673)) (node (node (lf 1433735) (lf 819740898383806492) (lf 1433735) (lf 1433735)) (node (lf 12819226795) (lf 116560715710548) (lf 12819226795) (lf 12819226795)) (node (lf 999919527894007962) (lf 972886380290555912) (lf 999919527894007962) (lf 999919527894007962)) (lf 85770967187484)) (node (node (lf 100615582834835) (lf 8486313016404165951532) (lf 100615582834835) (lf 100615582834835)) (node (lf 105015911309487) (lf 126451891093568) (lf 105015911309487) (lf 105015911309487)) (node (lf 130857655943338) (lf 972881983854592032) (lf 130857655943338) (lf 130857655943338)) (lf 12482773003)) (node (node (lf 8191210140627843104918) (lf 102266661503028) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1035941177349128326) (lf 116556286394452) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 3260687) (lf 15704580192))) (node (node (node (lf 1237127) (lf 918817893310365720) (lf 1237127) (lf 1237127)) (node (lf 101166882275464) (lf 1026920777310011446) (lf 101166882275464) (lf 101166882275464)) (node (lf 62128917192781) (lf 10738270240) (lf 62128917192781) (lf 62128917192781)) (lf 3391845)) (node (node (lf 9731940489) (lf 119857236934684) (lf 9731940489) (lf 9731940489)) (node (lf 11879686289) (lf 125356808798308) (lf 11879686289) (lf 11879686289)) (node (lf 15772475619) (lf 738667311682322444) (lf 15772475619) (lf 15772475619)) (lf 900814492534374444)) (node (node (lf 14563942553) (lf 954857684640202796) (lf 14563942553) (lf 14563942553)) (node (lf 13356277955) (lf 1026940575230492744) (lf 13356277955) (lf 13356277955)) (node (lf 62129856716849) (lf 7674737338654227218470) (lf 62129856716849) (lf 62129856716849)) (lf 109960223064128)) (node (node (lf 725166411895472272) (lf 1035926877187342388) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 119310502125705) (lf 15704457302) (lf 119310502125705) (lf 119310502125705)) (lf 3195173) (lf 15704457227))) (node (node (node (lf 614411) (lf 128653061783576) (lf 614411) (lf 614411)) (node (lf 8633913991695816810634) (lf 100063612108854) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 14295916691) (lf 14497071166) (lf 14295916691) (lf 14295916691)) (lf 3408249)) (node (node (lf 10403111059) (lf 954848890426392604) (lf 10403111059) (lf 10403111059)) (node (lf 20669964324) (lf 119860458258496) (lf 20669964324) (lf 20669964324)) (node (lf 125909249589412) (lf 828753600967917590) (lf 125909249589412) (lf 125909249589412)) (lf 954862086109429812)) (node (node (lf 8043492070650799079562) (lf 8486421102795223040044) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 55531042021381) (lf 109959216758856) (lf 55531042021381) (lf 55531042021381)) (node (lf 25233924200) (lf 107764488405060) (lf 25233924200) (lf 25233924200)) (lf 9329115200)) (node (node (lf 12013887651) (lf 918833286473154612) (lf 12013887651) (lf 12013887651)) (node (lf 120410416439491) (lf 128658162090080) (lf 120410416439491) (lf 120410416439491)) (lf 3391797) (lf 702645112269930520))))) (node (node (node (node (node (lf 548869) (lf 774702705234247704) (lf 548869) (lf 548869)) (node (lf 55528894341157) (lf 981901279079596084) (lf 55528894341157) (lf 55528894341157)) (node (lf 8634004080183119200394) (lf 126451891093600) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 3359031)) (node (node (lf 1155085) (lf 1026904285978066968) (lf 1155085) (lf 1155085)) (node (lf 26941055131661) (lf 14631256128) (lf 26941055131661) (lf 26941055131661)) (node (lf 22817710148) (lf 13288407110) (lf 22817710148) (lf 22817710148)) (lf 3539321)) (node (node (lf 10537345171) (lf 85769960734748) (lf 10537345171) (lf 10537345171)) (node (lf 1499191) (lf 116554004594752) (lf 1499191) (lf 1499191)) (node (lf 57731273252903) (lf 972874286601994262) (lf 57731273252903) (lf 57731273252903)) (lf 98962489376775)) (node (node (lf 18143888236557) (lf 1053958872580653100) (lf 18143888236557) (lf 18143888236557)) (node (lf 117111747289283) (lf 1026940575498928204) (lf 117111747289283) (lf 117111747289283)) (node (lf 2023647) (lf 118760813297738) (lf 2023647) (lf 2023647)) (lf 119860189790219))) (node (node (node (lf 1335435) (lf 810731503863889944) (lf 1335435) (lf 1335435)) (node (lf 15369412773) (lf 128657491656756) (lf 15369412773) (lf 15369412773)) (node (lf 114912724033677) (lf 104462731952136) (lf 114912724033677) (lf 114912724033677)) (lf 3227975)) (node (node (lf 7527046286980775231620) (lf 837768497206820892) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7449485359) (lf 119860459159628) (lf 7449485359) (lf 7449485359)) (node (lf 119311240331416) (lf 882806691161735176) (lf 119311240331416) (lf 119311240331416)) (lf 83571944112152)) (node (node (lf 810733705035399300) (lf 1035913684256079900) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 105015911211163) (lf 14630715456) (lf 105015911211163) (lf 105015911211163)) (node (lf 62129454243913) (lf 118757591416858) (lf 62129454243913) (lf 62129454243913)) (lf 918834388602028086)) (node (node (lf 6375858207) (lf 1035922480349102124) (lf 6375858207) (lf 6375858207)) (node (lf 8412670172895966150788) (lf 116556286312532) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 3514795) (lf 1071975472529522768) (lf 3514795) (lf 3514795)) (lf 126452897726550))) (node (node (node (lf 11074117765) (lf 918817891968090136) (lf 11074117765) (lf 11074117765)) (node (lf 11879637157) (lf 128654941028404) (lf 11879637157) (lf 11879637157)) (node (lf 16040730831) (lf 93468823470106) (lf 16040730831) (lf 16040730831)) (lf 3539285)) (node (node (lf 7600842271574581133446) (lf 102265050890268) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1450033) (lf 14631256160) (lf 1450033) (lf 1450033)) (node (lf 14967070927) (lf 5903633720499123699724) (lf 14967070927) (lf 14967070927)) (lf 85768349646855)) (node (node (lf 819742003734659206) (lf 8412535047308448284716) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12819292335) (lf 981896882375196744) (lf 12819292335) (lf 12819292335)) (node (lf 62129856897071) (lf 118757994070048) (lf 62129856897071) (lf 62129856897071)) (lf 12483354720)) (node (node (lf 53328528777241) (lf 102266661765172) (lf 53328528777241) (lf 53328528777241)) (node (lf 57729796874311) (lf 1035944470581657684) (lf 57729796874311) (lf 57729796874311)) (lf 3227927) (lf 1035953267681312868))) (node (node (node (lf 79791760533807327459983364) (lf 954846691403137048) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 102816082665643) (lf 954863184077553718) (lf 102816082665643) (lf 102816082665643)) (node (lf 62128917192721) (lf 11140923430) (lf 62128917192721) (lf 62128917192721)) (lf 3457383)) (node (node (lf 11879456905) (lf 85769423683612) (lf 11879456905) (lf 11879456905)) (node (lf 12148170899) (lf 12483231856) (lf 12148170899) (lf 12148170899)) (node (lf 8634112179769926238370) (lf 972874285930905612) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 94567060668460)) (node (node (lf 7969822190145161576584) (lf 94565516705836) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 14161600707) (lf 128656283009096) (lf 14161600707) (lf 14161600707)) (node (lf 1657386792259289136) (lf 972874287944171562) (lf 1657386792259289136) (lf 1657386792259289136)) (lf 14630838336)) (node (node (lf 1335331) (lf 7822320306140008218676) (lf 1335331) (lf 1335331)) (node (lf 936859236700815496) (lf 14630715488) (lf 936859236700815496) (lf 936859236700815496)) (lf 3162411) (lf 6346382606463792283672)))) (node (node (node (node (lf 548899) (lf 774702706844860440) (lf 548899) (lf 548899)) (node (lf 10773348927599370608674) (lf 1053958873117524020) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1679437) (lf 1035953266137808996) (lf 1679437) (lf 1679437)) (lf 3277119)) (node (node (lf 112709673787525) (lf 128653061914648) (lf 112709673787525) (lf 112709673787525)) (node (lf 1351106279510458380) (lf 12483166272) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 119311307530437) (lf 1769576) (lf 119311307530437) (lf 119311307530437)) (lf 3383707)) (node (node (lf 14295474323) (lf 119857237393436) (lf 14295474323) (lf 14295474323)) (node (lf 170427993604118) (lf 1035944469373550656) (lf 170427993604118) (lf 170427993604118)) (node (lf 127008828350631) (lf 936849887629803542) (lf 127008828350631) (lf 127008828350631)) (lf 1026919680147488820)) (node (node (lf 156132798865420) (lf 119858310938668) (lf 156132798865420) (lf 156132798865420)) (node (lf 125907840344261) (lf 1026932871938179148) (lf 125907840344261) (lf 125907840344261)) (node (lf 1827007) (lf 972886383914434622) (lf 1827007) (lf 1827007)) (lf 128656283328584))) (node (node (node (lf 1597603) (lf 102264782454808) (lf 1597603) (lf 1597603)) (node (lf 8412526040113556504708) (lf 1035926877187604532) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 114362968211596) (lf 96766418878476) (lf 114362968211596) (lf 114362968211596)) (lf 3195211)) (node (node (lf 1302673) (lf 981883685282676764) (lf 1302673) (lf 1302673)) (node (lf 7449468967) (lf 128656552181836) (lf 7449468967) (lf 7449468967)) (node (lf 122610245066907) (lf 999900281473581064) (lf 122610245066907) (lf 122610245066907)) (lf 83571944325144)) (node (node (lf 954862087519223940) (lf 6715425585324827770924) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 104466155389082) (lf 8053850176) (lf 104466155389082) (lf 104466155389082)) (node (lf 66527500738633) (lf 972874287273082912) (lf 66527500738633) (lf 66527500738633)) (lf 1026920779927552054)) (node (node (lf 14966595743) (lf 837769598329077812) (lf 14966595743) (lf 14966595743)) (node (lf 98531217785703672605851654) (lf 128657491918932) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 3227913) (lf 15705260043))) (node (node (node (lf 13221798021) (lf 1026904284635594776) (lf 13221798021) (lf 13221798021)) (node (lf 12416508041) (lf 1026922981836488758) (lf 12416508041) (lf 12416508041)) (node (lf 14966972615) (lf 91270202834976) (lf 14966972615) (lf 14966972615)) (lf 3318163)) (node (node (lf 5435957261) (lf 102265051152412) (lf 5435957261) (lf 5435957261)) (node (lf 35737416605713) (lf 14631256184) (lf 35737416605713) (lf 35737416605713)) (node (lf 193520556818464) (lf 972859992279531532) (lf 193520556818464) (lf 193520556818464)) (lf 128653329661963)) (node (node (lf 1261025489527685128) (lf 954865387127341100) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 175926223028272) (lf 918844283200045128) (lf 175926223028272) (lf 175926223028272)) (node (lf 131407411994799) (lf 792723701350400036) (lf 131407411994799) (lf 131407411994799)) (lf 15704997899)) (node (node (lf 53330676293657) (lf 102266661896244) (lf 53330676293657) (lf 53330676293657)) (node (lf 44535120437257) (lf 14630518870) (lf 44535120437257) (lf 44535120437257)) (lf 3522841) (lf 125353386246244))) (node (node (node (lf 13490069641) (lf 119856968761368) (lf 13490069641) (lf 13490069641)) (node (lf 129205167038635) (lf 1026920777310273590) (lf 129205167038635) (lf 129205167038635)) (node (lf 114912724066449) (lf 11812012080) (lf 114912724066449) (lf 114912724066449)) (lf 3408241)) (node (node (lf 14027202705) (lf 900805695434719260) (lf 14027202705) (lf 14027202705)) (node (lf 12550824099) (lf 119860189790272) (lf 12550824099) (lf 12550824099)) (node (lf 195720049893412) (lf 7674737324360576057356) (lf 195720049893412) (lf 195720049893412)) (lf 102266662084660)) (node (node (lf 102814874558611) (lf 981894681472860204) (lf 102814874558611) (lf 102814874558611)) (node (lf 8338874188302428700867) (lf 1026930673720262728) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1859795) (lf 7674737344151785357360) (lf 1859795) (lf 1859795)) (lf 125351036977163)) (node (node (lf 11208532131) (lf 8412616116499787612212) (lf 11208532131) (lf 11208532131)) (node (lf 1663051) (lf 125358956281956) (lf 1663051) (lf 1663051)) (lf 3440941) (lf 7526974227183351070744)))) (node (node (node (node (lf 1204357) (lf 7527082313574408159256) (lf 1204357) (lf 1204357)) (node (lf 12148056227) (lf 98962489655348) (lf 12148056227) (lf 12148056227)) (node (lf 44535388872717) (lf 125352379547748) (lf 44535388872717) (lf 44535388872717)) (lf 3440961)) (node (node (lf 95118293049477) (lf 774704902110019612) (lf 95118293049477) (lf 95118293049477)) (node (lf 95119232770189) (lf 119860190724168) (lf 95119232770189) (lf 95119232770189)) (node (lf 118761551708356) (lf 828744803935240200) (lf 118761551708356) (lf 118761551708356)) (lf 9060679691)) (node (node (lf 14295474329) (lf 85769423945756) (lf 14295474329) (lf 14295474329)) (node (lf 9076653869361651925142) (lf 14630436928) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1108016365720846502) (lf 1071957876451164182) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 98963563118603)) (node (node (lf 87971467575436) (lf 1026915279752134700) (lf 87971467575436) (lf 87971467575436)) (node (lf 125908377247941) (lf 1026932872743518284) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040845503) (lf 972891881875308612) (lf 16040845503) (lf 16040845503)) (lf 112158239719435))) (node (node (node (lf 2483101701) (lf 119859250921496) (lf 2483101701) (lf 2483101701)) (node (lf 10847144907794593103878) (lf 8486529193584326639668) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5302214727) (lf 14496661516) (lf 5302214727) (lf 5302214727)) (lf 3490125)) (node (node (lf 1433739) (lf 1053941279320604700) (lf 1433739) (lf 1433739)) (node (lf 12819243183) (lf 116560715579476) (lf 12819243183) (lf 12819243183)) (node (lf 122060489244826) (lf 972885280778911752) (lf 122060489244826) (lf 122060489244826)) (lf 810733703893778460)) (node (node (lf 47832447049751) (lf 981883686356418604) (lf 47832447049751) (lf 47832447049751)) (node (lf 35738356211743) (lf 125352379449408) (lf 35738356211743) (lf 35738356211743)) (node (lf 129207851638955) (lf 118759605141536) (lf 129207851638955) (lf 129207851638955)) (lf 100064618807350)) (node (node (lf 12819095703) (lf 1053942380442861620) (lf 12819095703) (lf 12819095703)) (node (lf 8486430125394151096454) (lf 1035944469373648980) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 3162383) (lf 125351037239303))) (node (node (node (lf 319495) (lf 900803494800850968) (lf 319495) (lf 319495)) (node (lf 101166882275492) (lf 918834384642506806) (lf 101166882275492) (lf 101166882275492)) (node (lf 62127843434573) (lf 108862389141536) (lf 62127843434573) (lf 62127843434573)) (lf 3490145)) (node (node (lf 3288604689) (lf 900805692213428252) (lf 3288604689) (lf 3288604689)) (node (lf 11215908654132681342992) (lf 1035953271103864932) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 15772459235) (lf 972865489837752332) (lf 15772459235) (lf 15772459235)) (lf 810742494416699403)) (node (node (lf 12416393367) (lf 128655344107564) (lf 12416393367) (lf 12416393367)) (node (lf 1597507) (lf 954873080219074632) (lf 1597507) (lf 1597507)) (node (lf 1076488969238724782) (lf 891813892429758502) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 12483354744)) (node (node (lf 88521357631641) (lf 119858847547444) (lf 88521357631641) (lf 88521357631641)) (node (lf 114912455614661) (lf 128658162090070) (lf 114912455614661) (lf 114912455614661)) (lf 3490077) (lf 15704580208))) (node (node (node (lf 106507) (lf 119856968957976) (lf 106507) (lf 106507)) (node (lf 129205167022243) (lf 1026920778652483638) (lf 129205167022243) (lf 129205167022243)) (node (lf 114912656949392) (lf 1769656) (lf 114912656949392) (lf 114912656949392)) (lf 3539313)) (node (node (lf 1269907) (lf 954848889352650780) (lf 1269907) (lf 1269907)) (node (lf 20669964324) (lf 109958679560256) (lf 20669964324) (lf 20669964324)) (node (lf 15369781444) (lf 7305631311597431685142) (lf 15369781444) (lf 15369781444)) (lf 98965375156276)) (node (node (lf 120409073901723) (lf 981896880496148524) (lf 120409073901723) (lf 120409073901723)) (node (lf 55530505183301) (lf 1035937873511891016) (lf 55530505183301) (lf 55530505183301)) (node (lf 2023655) (lf 118760007991358) (lf 2023655) (lf 2023655)) (lf 9060614208)) (node (node (lf 11476983971) (lf 900818889574252596) (lf 11476983971) (lf 11476983971)) (node (lf 120410282221763) (lf 15705260152) (lf 120410282221763) (lf 120410282221763)) (lf 3178801) (lf 8412417942723020161048)))) (node (node (node (node (lf 1204359) (lf 8412526029114077249560) (lf 1204359) (lf 1204359)) (node (lf 12148121765) (lf 98964100268084) (lf 12148121765) (lf 12148121765)) (node (lf 1495239061920055308) (lf 15704457328) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 3547567)) (node (node (lf 6346382602072256233604) (lf 8412490002516081475612) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 95119165653132) (lf 109963645943880) (lf 95119165653132) (lf 95119165653132)) (node (lf 188022327394326) (lf 972867688592605192) (lf 188022327394326) (lf 188022327394326)) (lf 810731504870522904)) (node (node (lf 12147990661) (lf 1026906484464451612) (lf 12147990661) (lf 12147990661)) (node (lf 12416639157) (lf 14630518848) (lf 12416639157) (lf 12416639157)) (node (lf 62129454243941) (lf 7674755344256643710998) (lf 62129454243941) (lf 62129454243941)) (lf 102266795638791)) (node (node (lf 2080595991) (lf 8486529189186280128556) (lf 2080595991) (lf 2080595991)) (node (lf 8412670172896167502018) (lf 1035940072535146572) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 3227907) (lf 936857581124190278) (lf 3227907) (lf 3227907)) (lf 116557293158484))) (node (node (node (lf 4630814725) (lf 128655343943704) (lf 4630814725) (lf 4630814725)) (node (lf 12282355879) (lf 1053968768722321460) (lf 12282355879) (lf 12282355879)) (node (lf 7449862223) (lf 12349259798) (lf 7449862223) (lf 7449862223)) (lf 3391829)) (node (node (lf 1695879) (lf 981884784794320924) (lf 1695879) (lf 1695879)) (node (lf 16040452267) (lf 116560715776084) (lf 16040452267) (lf 16040452267)) (node (lf 1826911) (lf 891787499989942280) (lf 1826911) (lf 1826911)) (lf 85766202163211)) (node (node (lf 6715326495144419672198) (lf 1053941280394346540) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105015911309471) (lf 15704391744) (lf 105015911309471) (lf 105015911309471)) (node (lf 129207784521898) (lf 972885282389524512) (lf 129207784521898) (lf 129207784521898)) (lf 109963646165064)) (node (node (lf 1318945) (lf 900822192135667764) (lf 1318945) (lf 1318945)) (node (lf 1646665) (lf 8486529211176512684116) (lf 1646665) (lf 1646665)) (lf 3293455) (lf 15704260619))) (node (node (node (lf 1368199) (lf 8412634115505134338072) (lf 1368199) (lf 1368199)) (node (lf 101166882259080) (lf 100063074844726) (lf 101166882259080) (lf 101166882259080)) (node (lf 53331750395921) (lf 12349374500) (lf 53331750395921) (lf 53331750395921)) (lf 3424613)) (node (node (lf 10805715085) (lf 85768349941788) (lf 10805715085) (lf 10805715085)) (node (lf 97318457409680) (lf 126456320360550) (lf 97318457409680) (lf 97318457409680)) (node (lf 15504007363) (lf 7674593209172499939340) (lf 15504007363) (lf 15504007363)) (lf 119858311290924)) (node (node (lf 12416393353) (lf 94563771875372) (lf 12416393353) (lf 12416393353)) (node (lf 13624713411) (lf 1035947774485250120) (lf 13624713411) (lf 13624713411)) (node (lf 62129454063665) (lf 972886382303821862) (lf 62129454063665) (lf 62129454063665)) (lf 112159246352448)) (node (node (lf 88521290514584) (lf 128654940569652) (lf 88521290514584) (lf 88521290514584)) (node (lf 119311039013061) (lf 8053981270) (lf 119311039013061) (lf 119311039013061)) (lf 3227941) (lf 15704612984))) (node (node (node (lf 1155211) (lf 83570400690200) (lf 1155211) (lf 1155211)) (node (lf 8633913990596238000266) (lf 109963645616192) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14698569923) (lf 12751536190) (lf 14698569923) (lf 14698569923)) (lf 3424633)) (node (node (lf 12013723795) (lf 954848890963263516) (lf 12013723795) (lf 12013723795)) (node (lf 12416622771) (lf 112156629106752) (lf 12416622771) (lf 12416622771)) (node (lf 15369535652) (lf 972868789043773462) (lf 15369535652) (lf 15369535652)) (lf 98965106901044)) (node (node (lf 8043618172539944263818) (lf 918828889500385324) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 97926090784102505085681668) (lf 1053958874728136780) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 25233924200) (lf 936857586492899398) (lf 25233924200) (lf 25233924200)) (lf 954873081225707592)) (node (node (lf 15235113123) (lf 8412634130898297126964) (lf 15235113123) (lf 15235113123)) (node (lf 129206509461699) (lf 125351842578528) (lf 129206509461699) (lf 129206509461699)) (lf 3424565) (lf 702645112806801432))))) (node (node (node (node (node (lf 286731) (lf 8412490000317058220056) (lf 286731) (lf 286731)) (node (lf 55528357404677) (lf 954862083492184116) (lf 55528357404677) (lf 55528357404677)) (node (lf 8634058124478226456714) (lf 15704391776) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 3424567)) (node (node (lf 42334217805837) (lf 1053968766843273240) (lf 42334217805837) (lf 42334217805837)) (node (lf 24741897609229) (lf 12483035200) (lf 24741897609229) (lf 24741897609229)) (node (lf 2785365) (lf 13556842570) (lf 2785365) (lf 2785365)) (lf 3187075)) (node (node (lf 12147957907) (lf 119857237196828) (lf 12147957907) (lf 12147957907)) (node (lf 34638307581975) (lf 119860995194944) (lf 34638307581975) (lf 34638307581975)) (node (lf 61029808136231) (lf 855785094336987158) (lf 61029808136231) (lf 61029808136231)) (lf 98965106982964)) (node (node (lf 156132798865434) (lf 954857686519414828) (lf 156132798865434) (lf 156132798865434)) (node (lf 125907840311491) (lf 128657491853388) (lf 125907840311491) (lf 125907840311491)) (node (lf 2023615) (lf 114361558171728) (lf 2023615) (lf 2023615)) (lf 109960223260744))) (node (node (node (lf 1597579) (lf 837769596450029592) (lf 1597579) (lf 1597579)) (node (lf 15369281669) (lf 119858847940660) (lf 15369281669) (lf 15369281669)) (node (lf 114362968260804) (lf 9127657480) (lf 114362968260804) (lf 114362968260804)) (lf 3293511)) (node (node (lf 81605370723245044590002182) (lf 810733699129049116) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3154468903) (lf 112162669068364) (lf 3154468903) (lf 3154468903)) (node (lf 14564262040) (lf 891813890416492552) (lf 14564262040) (lf 14564262040)) (lf 83571944194072)) (node (node (lf 954848893111255172) (lf 128653330350108) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 102816351084699) (lf 125351037239360) (lf 102816351084699) (lf 102816351084699)) (node (lf 66527500755017) (lf 972867690203217952) (lf 66527500755017) (lf 66527500755017)) (lf 100064618528822)) (node (node (lf 10805829787) (lf 128654404091948) (lf 10805829787) (lf 10805829787)) (node (lf 8412670172896167501956) (lf 119860995293268) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 3547567) (lf 1071971067906293840) (lf 3547567) (lf 3547567)) (lf 9060614230))) (node (node (node (lf 13221601413) (lf 954846689523925016) (lf 13221601413) (lf 13221601413)) (node (lf 12416508069) (lf 98964100481076) (lf 12416508069) (lf 12416508069)) (node (lf 13893198023) (lf 12349292570) (lf 13893198023) (lf 13893198023)) (lf 3359063)) (node (node (lf 1187857) (lf 900822190525055004) (lf 1187857) (lf 1187857)) (node (lf 35737416622125) (lf 125358956822628) (lf 35737416622125) (lf 35737416622125)) (node (lf 14967070879) (lf 7231799293808627335180) (lf 14967070879) (lf 14967070879)) (lf 85770967449628)) (node (node (lf 1253401) (lf 819749698234925100) (lf 1253401) (lf 1253401)) (node (lf 12819292319) (lf 918844281589432392) (lf 12819292319) (lf 12819292319)) (node (lf 1648378493358686254) (lf 972870989006585892) (lf 1648378493358686254) (lf 1648378493358686254)) (lf 125356808634375)) (node (node (lf 53330676293661) (lf 1026922981702271028) (lf 53330676293661) (lf 53330676293661)) (node (lf 44535120453641) (lf 128657088446548) (lf 44535120453641) (lf 44535120453641)) (lf 3293463) (lf 128658162376804))) (node (node (node (lf 9740205138888510980100) (lf 954846691940007960) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 129204361732267) (lf 119858982027318) (lf 129204361732267) (lf 129204361732267)) (node (lf 101553310987325458780586000) (lf 12349423658) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3244399)) (node (node (lf 14026940553) (lf 85769960554524) (lf 14026940553) (lf 14026940553)) (node (lf 12550856883) (lf 918844280247222336) (lf 12550856883) (lf 12550856883)) (node (lf 1876069) (lf 792710507210866700) (lf 1876069) (lf 1876069)) (lf 94566053412875)) (node (node (lf 1269787) (lf 94566053576748) (lf 1269787) (lf 1269787)) (node (lf 15235342531) (lf 109959216627784) (lf 15235342531) (lf 15235342531)) (node (lf 2023651) (lf 792726999885283370) (lf 2023651) (lf 2023651)) (lf 14630256651)) (node (node (lf 2617548835) (lf 900818887292551220) (lf 2617548835) (lf 2617548835)) (node (lf 972888033719779464) (lf 1035953273251348580) (lf 972888033719779464) (lf 972888033719779464)) (lf 3195179) (lf 6641530511643681980440)))) (node (node (node (node (lf 77978150488493595035746308) (lf 837768496938385432) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10773348923200854310916) (lf 954862084565925940) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 44535388921925) (lf 1035953266674679908) (lf 44535388921925) (lf 44535388921925)) (lf 3309887)) (node (node (lf 95118293082253) (lf 128653061980184) (lf 95118293082253) (lf 95118293082253)) (node (lf 1351104630041640972) (lf 12483231808) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14564368595) (lf 15973679214) (lf 14564368595) (lf 14564368595)) (lf 9060220939)) (node (node (lf 14295670931) (lf 1026906483659112476) (lf 14295670931) (lf 14295670931)) (node (lf 105015777091751) (lf 128657088217152) (lf 105015777091751) (lf 105015777091751)) (node (lf 135805726941383) (lf 118759605059606) (lf 135805726941383) (lf 135805726941383)) (lf 1026919680415924276)) (node (node (lf 10805813403) (lf 128657491591212) (lf 10805813403) (lf 10805813403)) (node (lf 112713432342661) (lf 128656551444556) (lf 112713432342661) (lf 112713432342661)) (node (lf 16577847519) (lf 7674737355146901635140) (lf 16577847519) (lf 16577847519)) (lf 128656283361352))) (node (node (node (lf 7158066364012550996100) (lf 900822190256619544) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1368103) (lf 128654940831796) (lf 1368103) (lf 1368103)) (node (lf 5436465223) (lf 12349177868) (lf 5436465223) (lf 5436465223)) (lf 3391821)) (node (node (lf 1433745) (lf 810733701276532764) (lf 1433745) (lf 1433745)) (node (lf 7449600047) (lf 112162669199436) (lf 7449600047) (lf 7449600047)) (node (lf 122610245001371) (lf 101164197412872) (lf 122610245001371) (lf 122610245001371)) (lf 83571944390680)) (node (node (lf 954862087519273092) (lf 837768498280562732) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 102816283967642) (lf 1035953265466703936) (lf 102816283967642) (lf 102816283967642)) (node (lf 66528037642313) (lf 882806692772347936) (lf 66528037642313) (lf 66528037642313)) (lf 1035927978913873974)) (node (node (lf 10671579287) (lf 819754092523339828) (lf 10671579287) (lf 10671579287)) (node (lf 127007083520195) (lf 119860995424340) (lf 127007083520195) (lf 127007083520195)) (lf 3293449) (lf 14630838392))) (node (node (node (lf 1105927) (lf 128653061521432) (lf 1105927) (lf 1105927)) (node (lf 12416589989) (lf 102266796113974) (lf 12416589989) (lf 12416589989)) (node (lf 16040714439) (lf 96767761055776) (lf 16040714439) (lf 16040714439)) (lf 3342687)) (node (node (lf 2214731785) (lf 128655343976476) (lf 2214731785) (lf 2214731785)) (node (lf 62126769446957) (lf 125356808634464) (lf 62126769446957) (lf 62126769446957)) (node (lf 1585320401457250336) (lf 7453178237092054122508) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 85770967580700)) (node (node (lf 153933775577096) (lf 119859251085356) (lf 153933775577096) (lf 153933775577096)) (node (lf 175926223028256) (lf 8486457146985404858440) (lf 175926223028256) (lf 175926223028256)) (node (lf 16040943823) (lf 972881984123027492) (lf 16040943823) (lf 16040943823)) (lf 15704998027)) (node (node (lf 53330676293649) (lf 102266661961780) (lf 53330676293649) (lf 53330676293649)) (node (lf 57729259970569) (lf 14630715478) (lf 57729259970569) (lf 57729259970569)) (lf 3391773) (lf 125353654681700))) (node (node (node (lf 13490135177) (lf 1026940572009267224) (lf 13490135177) (lf 13490135177)) (node (lf 102816082649251) (lf 8486529194683838267446) (lf 102816082649251) (lf 102816082649251)) (node (lf 114912791199944) (lf 13154844740) (lf 114912791199944) (lf 114912791199944)) (lf 3441009)) (node (node (lf 1812127763) (lf 1053954473460334620) (lf 1812127763) (lf 1812127763)) (node (lf 12550824083) (lf 109957605818432) (lf 12550824083) (lf 12550824083)) (node (lf 195719848296484) (lf 118756651892748) (lf 195719848296484) (lf 195719848296484)) (lf 102266661404683)) (node (node (lf 120407060603027) (lf 1053952275510788140) (lf 120407060603027) (lf 120407060603027)) (node (lf 1613893) (lf 1026930674257133640) (lf 1613893) (lf 1613893)) (node (lf 1859763) (lf 972891880533131312) (lf 1859763) (lf 1859763)) (lf 126452897726528)) (node (node (lf 11476967587) (lf 8486403092794760036404) (lf 11476967587) (lf 11476967587)) (node (lf 12175202411205714526218) (lf 126458467844198) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 3457325) (lf 7822122132363240767512)))) (node (node (node (node (lf 1335429) (lf 7822230218754297856024) (lf 1335429) (lf 1335429)) (node (lf 15369281699) (lf 1026919677798563892) (lf 15369281699) (lf 15369281699)) (node (lf 1495239061920104516) (lf 128658296406118) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 3473729)) (node (node (lf 112710479093893) (lf 7822194192156302082076) (lf 112710479093893) (lf 112710479093893)) (node (lf 96768634470564) (lf 109963645812808) (lf 96768634470564) (lf 96768634470564)) (node (lf 52232641372183) (lf 7305586267904576503816) (lf 52232641372183) (lf 52232641372183)) (lf 702645113813434392)) (node (node (lf 12147957893) (lf 85769960816668) (lf 12147957893) (lf 12147957893)) (node (lf 9076626847213796245654) (lf 125351037157440) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1071983720075411622) (lf 7453367393773962166294) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 98965375549492)) (node (node (lf 2214846487) (lf 128654403960876) (lf 2214846487) (lf 2214846487)) (node (lf 117111747289221) (lf 1026932873280389196) (lf 117111747289221) (lf 117111747289221)) (node (lf 135255903944894) (lf 936856481612562500) (lf 135255903944894) (lf 135255903944894)) (lf 116557293027412))) (node (node (node (lf 4630585349) (lf 102264782716952) (lf 4630585349) (lf 4630585349)) (node (lf 11745419427) (lf 1053967669210677300) (lf 11745419427) (lf 11745419427)) (node (lf 7449731147) (lf 122055186694156) (lf 7449731147) (lf 7449731147)) (lf 3539277)) (node (node (lf 1695883) (lf 810733702350274588) (lf 1695883) (lf 1695883)) (node (lf 16040468655) (lf 1026937275756085332) (lf 16040468655) (lf 16040468655)) (node (lf 122060489179290) (lf 882780300735184904) (lf 122060489179290) (lf 122060489179290)) (lf 810733698323546123)) (node (node (lf 84022336846697872777953286) (lf 810742497369554988) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1432179870104141854) (lf 128658296324160) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 130857656139978) (lf 999900283084193824) (lf 130857656139978) (lf 130857656139978)) (lf 100063611633675)) (node (node (lf 14966579351) (lf 819754095744565300) (lf 14966579351) (lf 14966579351)) (node (lf 1035937878814244998) (lf 128657088315476) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 3211535) (lf 125353386082400))) (node (node (node (lf 581639) (lf 1053952274168610840) (lf 581639) (lf 581639)) (node (lf 96768164659336) (lf 119858981765174) (lf 96768164659336) (lf 96768164659336)) (node (lf 53331750395977) (lf 114359947362336) (lf 53331750395977) (lf 53331750395977)) (lf 3514795)) (node (node (lf 5436088337) (lf 954848888547180572) (lf 5436088337) (lf 5436088337)) (node (lf 11216124826914795126800) (lf 128658162794596) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 15369789635) (lf 720652913172807692) (lf 15369789635) (lf 15369789635)) (lf 94567060209708)) (node (node (lf 14563877015) (lf 102266125090860) (lf 14563877015) (lf 14563877015)) (node (lf 4765294659) (lf 109959216545864) (lf 4765294659) (lf 4765294659)) (node (lf 62129856913489) (lf 118759605190694) (lf 62129856913489) (lf 62129856913489)) (lf 12483231755)) (node (node (lf 88521223381137) (lf 98962489475124) (lf 88521223381137) (lf 88521223381137)) (node (lf 119310502125765) (lf 125352379449430) (lf 119310502125765) (lf 119310502125765)) (lf 3178785) (lf 15704391691))) (node (node (node (lf 221195) (lf 1026904284635856920) (lf 221195) (lf 221195)) (node (lf 6862972516324592599178) (lf 1053968768856539190) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14698586323) (lf 14899675230) (lf 14698586323) (lf 14698586323)) (lf 3252619)) (node (node (lf 1466515) (lf 8412670146501176623132) (lf 1466515) (lf 1466515)) (node (lf 2523189) (lf 109959216431168) (lf 2523189) (lf 2523189)) (node (lf 15369781412) (lf 720658410730946582) (lf 15369781412) (lf 15369781412)) (lf 900818890580885556)) (node (node (lf 120409073868947) (lf 918828888426643500) (lf 120409073868947) (lf 120409073868947)) (node (lf 55531042054213) (lf 128656283140168) (lf 55531042054213) (lf 55531042054213)) (node (lf 2023607) (lf 891820490707484740) (lf 2023607) (lf 2023607)) (lf 9060679744)) (node (node (lf 12013854883) (lf 7822338320538517733428) (lf 12013854883) (lf 12013854883)) (node (lf 129206375243971) (lf 14630715504) (lf 129206375243971) (lf 129206375243971)) (lf 3244337) (lf 8486204919017992585240)))) (node (node (node (node (lf 1335431) (lf 8486313005409049673752) (lf 1335431) (lf 1335431)) (node (lf 11611185285) (lf 119858847809588) (lf 11611185285) (lf 11611185285)) (node (lf 114912724082885) (lf 76974940848136) (lf 114912724082885) (lf 114912724082885)) (lf 3342661)) (node (node (lf 7526974222789667537028) (lf 1053936881274028060) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 96768634421388) (lf 109963646009416) (lf 96768634421388) (lf 96768634421388)) (node (lf 119311307448473) (lf 828753600028393480) (lf 119311307448473) (lf 119311307448473)) (lf 83571943931928)) (node (node (lf 14295474309) (lf 1026906485001322524) (lf 14295474309) (lf 14295474309)) (node (lf 12416639129) (lf 125358956118080) (lf 12416639129) (lf 12416639129)) (node (lf 66527500755045) (lf 972891878788300822) (lf 66527500755045) (lf 66527500755045)) (lf 102266796302390)) (node (node (lf 4228112411) (lf 1053967668673806380) (lf 4228112411) (lf 4228112411)) (node (lf 7822338331541218279556) (lf 128656551575628) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 3318163) (lf 8781587036667273412678) (lf 3318163) (lf 3318163)) (lf 116557293224020))) (node (node (node (lf 9463472261) (lf 102264782848024) (lf 9463472261) (lf 9463472261)) (node (lf 15503581351) (lf 1035926877858742324) (lf 15503581351) (lf 15503581351)) (node (lf 14027448523) (lf 104463671476246) (lf 14027448523) (lf 14027448523)) (lf 3424597)) (node (node (lf 1433759) (lf 819740900531290140) (lf 1433759) (lf 1433759)) (node (lf 12819226791) (lf 125356808634454) (lf 12819226791) (lf 12819226791)) (node (lf 53332690001999) (lf 972891877848776712) (lf 53332690001999) (lf 53332690001999)) (lf 900805696441352220)) (node (node (lf 711652314142883974) (lf 810742498443296812) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12819325111) (lf 15704457280) (lf 12819325111) (lf 12819325111)) (node (lf 1071985919098699946) (lf 882793494874718240) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 116560715931732)) (node (node (lf 35736342749209) (lf 918836590645182516) (lf 35736342749209) (lf 35736342749209)) (node (lf 44535120453701) (lf 1053967671358160980) (lf 44535120453701) (lf 44535120453701)) (lf 3326223) (lf 9060614240))) (node (node (node (lf 1630343) (lf 918817894384107544) (lf 1630343) (lf 1630343)) (node (lf 1400875) (lf 100063611715638) (lf 1400875) (lf 1400875)) (node (lf 62127843418129) (lf 107763145932836) (lf 62127843418129) (lf 62127843418129)) (lf 3457381)) (node (node (lf 11879456909) (lf 1026906483658850332) (lf 11879456909) (lf 11879456909)) (node (lf 12282405043) (lf 126456320426086) (lf 12282405043) (lf 12282405043)) (node (lf 15504007331) (lf 972868788372684812) (lf 15504007331) (lf 15504007331)) (lf 1026915282100977708)) (node (node (lf 14563877001) (lf 119858310676524) (lf 14563877001) (lf 14563877001)) (node (lf 14161584323) (lf 128657491820616) (lf 14161584323) (lf 14161584323)) (node (lf 1657386792662138960) (lf 936839988938145830) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 116557292929088)) (node (node (lf 88521290514576) (lf 98963563216948) (lf 88521290514576) (lf 88521290514576)) (node (lf 119311039013001) (lf 125358956118112) (lf 119311039013001) (lf 119311039013001)) (lf 3162407) (lf 9060679792))) (node (node (node (lf 1269899) (lf 83570937561112) (lf 1269899) (lf 1269899)) (node (lf 8633913991695749628042) (lf 112162668904512) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14698569875) (lf 14497120324) (lf 14698569875) (lf 14698569875)) (lf 3449251)) (node (node (lf 14161207443) (lf 85768350122012) (lf 14161207443) (lf 14161207443)) (node (lf 12148170917) (lf 1026932871938015296) (lf 12148170917) (lf 12148170917)) (node (lf 1892455) (lf 747680008495218710) (lf 1892455) (lf 1892455)) (lf 119858847449095)) (node (node (lf 8043618171440365453450) (lf 918828890037256236) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 112713432342723) (lf 954875278705459276) (lf 112713432342723) (lf 112713432342723)) (node (lf 3080313) (lf 118760544862278) (lf 3080313) (lf 3080313)) (lf 109960223178824)) (node (node (lf 8338730055520019054755) (lf 1053954475070947380) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 129207314800843) (lf 125352379449440) (lf 129207314800843) (lf 129207314800843)) (lf 3473717) (lf 6641602569237720039448))))))
set_option maxRecDepth 524288 in
private def p24253 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15fc726ce17069d0a36167828c9c970cc41a74e4984da14e2723c4d509ed391613683289c8701ec03a8e3e9c83189c2e84e3f88b6106a71ec5930655380e03b80750313071c0c446278cfa15fa003c0550c4e38347018e0f000e08d271dc35b07ae0eca71cc047013d18861d6862100cd110e0d680eb088538de26d85369c6b00dc1e183ad0c420192256c03f013d05f62568db6820705e40be8103096519360da813e8a1f138c326450b805603dc07c83bb0a16143c2b94e33856a0b721b3c1ab03b10d961b383650ae538c616f83029c5f016c0da80c482ab05540924e2d89aa13d2715c0c90066018a714c2e7065d167615a81b90b39389e093812f01ee0c0a712c4db0a79388e0798144858706d402d82c2889b11341dd4e21889a0ee270dc4d50a79382e17a85fb0c260d32702c02d0741074e2f181d288d3178c2344e01821608540174de386b60eea345cdcf045916b62d680668d13113c1ad83b48d0f0d5c1d6467f88820eea33bc1b5028519ce2d680688ce30d6c1d1466b86c20d7c2b9431981e604fa188c3110ad60c62332ce0b0759171e02a85c68b33015c2cc4197832e19c232ec0751c35033e0cb80ce8c1b01d4306406780a2019a031c05100c50196028806484670154119408b80ea022a1d6c0570759022603a808887df01ec1f7465788b6105a325c67f0c95181e33f86068c5f19fc32e461d8d1618ba2f5c68b0bd5173e34585ce8bbb19dc2ee45e38d0e178a078c61d01e1186e30e861a8c07187430145f38c3a17ca2e6c61d0b99195632b86548c87195c32146358cae18d22eac6570ba9197e33986648c6719cc319462b8ce618aa327c6730cbd1846308866a8c771844327461f8c2218ea2edc6110c3d170634485da81e317040784ddf8102378a6e6c0811bbd0b4e04082d2973701245cd44038106100a052c07d0149028603e80a0880b020c202440981061022121c05d048509fe040827e84ef020413b4279810209e213dc08104f536fe0408dbe84fb020413e43b580be0ed209ec05b0279051602d814480e30164038409f80fa027a04ec07d0139028e03e80a2827f016c09f4db780fe36da0bdc07f02f505e603f817882ff01fc0bf43b780be0eda1dcc05f077136c61b18dcc8cd301746d842c3858638420d4c1550c5905460d4805b02a23812326c4e1005d18b6079814180b60502312c5ff0bdf19cc2f7414380b6050a307c5bb0671170e2e183388777017c1dd45bb8c9a183a11ac0550469029e2dd80a68b3b03b4221c4430189003e007859d0b65188631085a88c4719d42e2c61d0c360d4a2dcc31f062516d631186890c59101e04082b101890eae04184068273029c2e28138800b029c2da85b90d0e19dc2d48625000a0eaa205c083081518e602e82b301890016002806680170c1c005460d8066022a234c63908d116fe2df80a68b3b19dc2ce45f7814e16d434385a900cd178e2da80a68b8f380411a45c38c1a029a09bc051026d16be2d685f680d301440344137806a018a067c149019e0a84005c051026e19342f182330016000c2e1413780a216bc2e381368c1b16ec2dbc6690c19166e00780a70b6e166a70fc0f300b606dc09f4e1d9c2e0d4a70dc051019202240328e198b5a16ca130c07904c1385e33e86148b4b16943214e1588ea133233ec67f0cf916f62de80a68c7b1a2c31e4e138a3e36f2708c44501891826162825a8b3f036c2cf45e7815a02cc304426384c6029c2db85e68bcb1a1c2f245e18cee17822d6c6770b59382607581e09bf30bd42facdf90af9177e2fa82d68b3f01f401f809c8b33177c2f185990b3e16a43138e089c1f16e40534e099c12019a706c6770c49382e2f1864d0c4d04de0318001026d17162e286770b71382600283ac8ce3014c01a80cf0292018c05386710b51188634386208b6f1a242db41d38bae074a703c0d503a2029c33885d682fb01fc0be4e0581e604f22e1c13700c6170c34385a89c07167c2f14e018bc6029c2cf85bc85ab0b542fac0a70bea19c634385b48c13010c04e45a38b4619c20c0c07f0301169e1c5849483f3169c30441f783ee07e42b94dff845e0c222d2c5a50d0537f60e284cc9bf702442164df98cf617ee34585fa8b4319f42d08615069937de162834c9beb0ea424c4df39b9e00ba6f8c6550b4a18641a7468d839a0d3a302c68d0c0917f62fe834f0b4218526f7c133061537b62e8863f8cfe18fa2e5c5a50b95191e34686469bd70cac19682ed04f137a62e88de78cfe17f26f2c029005613926f1c1fd057a09e26f0c13309350b4e15d827683930b4c0e483529bbf0ae413c4ddd872a109a6edc3f9084d376626584758cfa19fc329446f88de02c423a41f183e207bc1974dc386560cbc04081ef057609e25cdc2ff01ee04925cac3631b852e4e5c98b950a3a14a45ce4b959746147c5cd4b93972e2e542918b929baf2ac42948aae9bab32fc1e28cba8767017c1d94dd385c20c0a6e8c0b7017a00ba6e7c1f103e615ca6e6c05f088e0eca6e5c0f90901078e05580b903bd07760f180ad03b9372622184729b8f02fc0ef4dc581d20b726e1c083088e100a6e0c22509f936fe0fa82769b7b15f46ddc4ed1b7319ec32dc68b0cb536de081817a9b6b11e423d802e9b670b3c2b24db183ea0ae41214daf859e0a2a6d6c45908c22e426d5c3a907a5) (q (ReplayFast.packedGroup 6 0x2d027aac2db053d3d4e28e8ef69c03088c700450b889e142a7a4c4511ea5022e01c808a8c430f24310420b9eaa3d2201ac03504152dce28f8b728cbb00cc32e4f838a3a13b2306c0c90c19377e170832882fb06cc0be45318a62377a6dfc2b91b7d02867bd8f8301413e16022822c87570eac202802d06d2399c13e4f83802e006413c80c308093e060b884b69eff05c47bec4b50ae20cba7bdc0af016209e401684049ef337a417b4f7788b6132a7bac6310c7e12127b9c1711eb53dc603c8075040a0a3c7b7c5ed1edb379c17a4f6b85ce0c4a751c5651d461602118c0d104613da62b883169ecf0b841954f6581c2028a11ac44b057a14cc2aa4231846208d27b1c04902593d8616c822c95ab14a42918ad490bf220c42f837910c93d7e29585250a5e303a7a9c3c703453756269851296eb2dd46ea4f4799862dd67a98f4696db2f141bc8b9c96d31474295852916e912b65b78b6d16d1036e06d84ac9ebb01040798153024d3d6e23b84b49eb306cc0974f578ae619ac7a8c4df005d37360fa8dcc9e9b13841fb853683db07b41214f4b84da0a5a0cec07701de06742cd4f318a3e3cda156c5070559083e2d985dd041d38d631e8d938ca21342348c6910d05363e2d085809aef02ec05582dc996712042b946918caa134228dc35309a210e632a861887df10d41f742a7859e0d4a0d1c1a3079a0f3c6ce41a1849e13da005c1a1001507ae15381ea8273146c09c843900be01646598691196132ce3108cb7077e3302348ccb9079632f2310c3c5196510e61de81391ea2017c71a8d76819f0c1c067408b8512022a0d1cd931b1d04e609c8f51077a3cc209cc3bd017a02ac23980590272068c7a68ca8834704e41e386208273016402f8ca71e9635f2031c1c709a1000621c804f0346125c34880d10542178c09c85a90002018a7a8c51b1ea13d561e183c91b313d467aa8f531ea13d5602f80591baa330a7a9c3c9078e368a7a8c05f1e8d3d0e02e8f429e9f0a242ef43c1997632d41e08cc28beb17d417b4f1382e23c4a78ec5771e393d361e48d869e970f446c04d9387a2364a7a4cd91079e36827a3cd9b07a2368228dc3bd0a3516962d2857a99670f046594f4589a613da7a1c05904ad3d0636881c70eed002e155800a8a3702f405584728a2f146c2b385169e5b02e40558f2c9e7f34240a48d2e9aef35dc1e783c31b0135de6bb83c91af53cf624184a09e7716042d284849e73129c6d04f379dfa160279ac3f90a6d3cce04d842c9e630584797c49309513cb60b181e09e5738542c04e3582c2129a1f7c35907dd33e610284f08c43017c02c8ca7078a32ba118c00d0006188209bc1370b5208c42f145af86ae38d216bc5af05ad327667c8c9d0292349a69bc1491a6d3ca62fd82f69e4f0804792c2c504ad3c8e3c386a1039a1d6a790c2f71e3f379c3294cf7826633c467b850519e93c7602e805b067e0b9c18d4f1b80be016c02c8d0b194e05246984f1980ba016c16f83169e2f017c02e859989a6146211ac59904693c562b6857103fd3c4e173832a855b0ab411a403f807e036c03843b5889e0ed2788c4db0a7d3c3e2a584db0a253c362118f0b86ba100a784c0e903bd3c1e1b585729e0b03fc0a24f0387363c0602484fa9dff0734726ce4d0b01185631f86148303065407a81809dfb39ec33d467f87ce19fc1f54e7f9cfe191277dc5291def3bdc77cc64f09d93bde2ff82f8835706ac1304ef58a563bce1bb8e7a9de30fe42154eef89a613d2776c4170c6a1982740c4f709ea01347404eeb89aa099c29c4ee981360a6a773c383072600ba772c04701493b8e04180811c493b86317866e9dbf39fc3314edd8bf60be2114c07d010208a414e4d1987220f9a665c06f04b9331e22c855e8827020c03f84b688231044665840f198d104620884131a313b6e1bc84ea9db30de42424ed785ee3b563018ed38d0a15fa768c5291b793b3e76587429d9b08146de4ecb810601fc7624ec985ee180c3224ec780fa01fc0ca4ec588ee12e2761c64f09d53b0610e829c9d7f0c2c75ec57f03f21a1275dc4730851019601980651c32183275cc5a5090d07ee0fd81fd0ae53ade1768eb58ae607f41974eb381da11c2105c1e704153ac602180df05260282757c44f07713ab60f7827696e714b42948b7296db148c293851f16d936a66d48d630a0e36826dcc52909e236e42be4eab843a095a754c66904ad3a9e13080c500fe0cba752c5611d47168c3404ea1809204aa130c0810576031209cc053027107ae0f582609d3f01340174e9d89ba15e42b94e9b835e03ec0a243a7888e0e9a74cc1b1064a0aec1a44e97864a0b4a72dce5b09953a566f386149d27196c2764e91843a0c0a097c0f502f104a6097801502513a3e1c684f49d1b173c3284e8b86de1212744c56d09e93a1e23b85a69d0b11dc24a43a786c60ed21cec39d00320e9a741c04708463a061ae839e9cff180c17a4e7d85c20cba73dc65b09d539e631e84849cef089412e4e758ada13dc27a804d06be0e7a739c39509f539c6136832e9cdf12f425a4e6d9cbe121a735c4d50a6d39a61fc84b29ccf05c425a4e6589a211d42bf4e6389b200ba730c06f07d5397e32186830afd397633d857e9cb7194431e84869cb307342684e5786de13aa72ac4d909ae00ba729c45109a1394623b84b29c9f) (ReplayFast.packedGroup 6 0x116c23089e28b3b40cc0fe832e83db04847f784771d963dcc0b884c5098e125425c86cb021a045408f84a71d6e10147fa802d0042135c819856b064637ac1a08595018a13e428981ed00da096c2ce83e4a07b40f424a4fef9fde2892829c47107c9414629789eea09f290c29789f0a09727ac2978a309adb11dc7b98171098a35b425c502f86560cb40409018a04701fc040832c9d8f02a405981e11d8d408680c802f02da40ca80cc2ed05de00ba7f7cfef08ee3b2c7b98171098e12e40868115023e3adc2c68deb9bd60cb405780a1201b07840ca500788c236ca7f4cc1d059e26a27eecfe908553ece167834c9f470ac413c4eb782e20fd42c2858d1d6e3e8c6f54f8b86da00ba6b6c39506ba101267cc2ed09b215ca615c45b08ae2d825bec5790482134c28a4b4b8af2403247cc4f5203213f2227c5190a2a113c1d946cb85ce0cfc19545c585ce0cfc19444098d960fb45a5836f08122df447c8ff70b8923e61b7838d1fee2f1c4c288f916a22c3c1678bc90a5e3ec25bec36f1fee2eda204cb4b06ba1b2c5be8c2b081210147bf80c303fa09e2615c38d1fa22fcc5fa898f16422d7c5c7c2cf08c214bc7514b7d8d962e3a5a5c6cb169630ac5c74637810e071c7d945c5978e26145be88f9161e106c0e382cf0b8a18da615cc2b19f224a44d48b3f038e34ae1678e9499f315fc33d85fb200e0bd2615ced718392e3e5db8e6d18112e0e29185f48837116c043841a96971b2c5a58171096a15b42b88dc309f52d2e5fa8e6d175923be26984f88d973fbc23b8f73096a2e3c36588ee924333e47708db29203021c61548ef82ce23bc76b8c1313522cfc1028f8a91df227c493891b040a3bec49446cb9fde2e3c23b84b502ea059c7fe8f7307da1b2c1b7839506ba0e441cd8ff5080a11bc6e880c301620bb426c82dd03be15cc2ba88ef120230744d48b3f16f22f6c60c82cf038e0ea469549018afe19ec34086830c3a18ac810865716962e0c5cc84610a5e36aa477c89f11de249c47188eb1202248422d82cf075235b2365cf7308ee12d40b386cb1fba3b5c60e8b3f1742116c7464fdd9dae24a2365c4771ee612d40b38ffd01060fd43658ed7183a2cfc746845108c210b45bc80431fb91b2e365889f1252249c77788e312420b3c27a852309b23a8c017845120452e3e6038997171e30245fd8fd7840a3bea5c7cf731226265c6038fd7072a0e445c78ee508de2d94043845918653f5e6038b29059e3dcc4898477096a059c7eb8b8f010e40ba7ebcc070f763ff404183f51812412c27a802f09a6010c600842d0a463f5a810c5d5173e269c8108926a09b021c619504b872a40d25b5d04b0a5214bc5b5504b982214b45bb504980860272823c5eb0cf541160e384cca08707140c35041872a13d281fc133198940f608a84a6a07715e426f8572a073010c06f809ca06f3734194503589b213d2819c32f06560aec13c4fb1838e3ec2818c56f0651385670a857ea05f3de40c5502d88ee12541ae902b80960e820c4c087031140a626c821709ed409e26c821b09ed40962bc82410635408e021842ca043021c0c54fa784f213647d34e7b86f239ea80fc56b0ade144a80ec3a90a4e15fc340865f0a11398e27e84f70732398a6fbc3311bed406e0e383529fa33ff41f881711efe12d42b685711b860cac27d82bb08460e6413c81951fa2007c0d550198ade370a80bc579062d405610084f6896312c42b95013840a0be27e8c0911fa20652808c1330c8a17340a5500f838e070c40d500d848216e2805c0450149402610282f49e0f0da47834f47840a0de47a382faa00f080427e500586d61392801c3310699400610082f49fff097406d829e9ffb11fc0bb84b49ff70de47fb4ff98a3e15f27fbc2f71e8f3d1c3004ff586c6111c2024f9386ba3e4a7f9c329036205ea6f6cded090d10fe20f843f092a11e423b840a9fe310fc2394877838e070c43b4fef9dae2fd27f6c0831b6a12541ae8feb821a00ba76ac20105f33b5417c4fe9881610fc2164f8d9f1a237a3fcc1c70ff124260e389089fcf14a42958b789fcb11846454fe381ea04927f0c1c708c213427efc1390f251d6e09c875a9fbb169c24f8124887310e41a94fdb9d7215f27ecc46d01893f5e2288ea29c3b38742bf4fd58a5215f20eac1d501893f4e12085169fa3075c0954fcf86d6102a7dec33f1f793f36228855e9f7b15dc2cb44898912190e32186609f430dac7de41fd83fa3e827e3c67b0c7a3f1a7e5c52f0af53f261c68eee9f8f12147e2c36f09e93f0e18a81af01f605ea7e0c20106de13ea7dfc0eb08e517f62fe82f69f7b0d7427a4fbb8a5215827dcc38d1f213ede0e3818c9e8f190c2444e7f9cfe121a5bacb751e8d3ed60e38e9585ee3a541a94fb39ef206327d8c3531f5f385c2be4e5f9cbe122a7d6ce2302c93eae00f80bb04fd3ea6268847588ea16027d3c1ef09f53e961bb84849c6b071c71a84869f4702ec0174fa183de13da7cfc46d1f3b0e3c2164ec99d92121a30ac615090d3e6e0e38e4e9f330e647cbc22b09f5069e0d380c49f2b0e642164f93844213ea37bc1390ded3e4611084fc9f1f088427b4f8d838a21327c5cf891bd337a417d46bf82721afa3c6c1390f191df609c877c9f13071c0c347e7839a1f9a746c1c709a23a340c342b983ea0ae413f4f87838e))) (q (ReplayFast.packedGroup 6 0xc8412c8201044a36f43db47878f82149c3c3851f0f6e15fc33d863d0f2e13543dd47459e3a1d12363c6c721c21ee2363c7c10afe19e43238c430d8e141424e50e381a6035c0a650e18aea017402f851909b61eea621c05b1885437e05c80ab03c11b1e02e805b19f61b1c3e0831f0e563af418646c780b6017467e84a300ba016c35380b90156437c38381210ed2078436381c319e1437e76b87c0a1bb123c2b9479789ea0dbc1c884850f2d436e02f805d00b615e485a856f0635436602f805d0a2d435e724826d206143561b7845107c9434e1c88eeea1a3026c215408b8196022a09bc055026d199628386650559433e1108f44a19b010403850cb8b7e18442a350c989ea40a4773439f80960e7a863c0eb1c214316132832ca1870fc425950c180fa020c21543c180fe020c25c420b84160f0285fc315048e0c6a09dc13b062d113e2bc8241089d42f626b838909e942ee27e84f709ae0e7a85cc23903fd42de0b0815f04b542d62bc8518a16704547634ea1832a03d475050b1809604aa857c02f02da40ba6b2c19502163592856c2df1d39428e1ca842c9acb01fc0174d4b80fe02041974d478106428a670c1b90655336666c8d6519ca0a1c6a54cd999b20a0c1448ce099b333641428d46a15705bc7c950a985620adc29c50a79d0239aa0d7c1af027d429602684f4827b06bc07d813ca1470d7401750a186d2100a326c3170c9a0c4a84fc3f5084d374623f816f1ba2417c25c4dd1896612d4202816f1ba142760b584b4a13715e48488572a13303fc2b94ca7878a0f44653509789ee135c26c9095821600ba849c2e305ca00ba848c2e905d600ba847c45709a1423604d8428a11715c41894dab88b236aa844c0f701f215ca843c0b1018207820ebc2eb062507560eb81d48cbb330c32e8ceea10713547c7508188ae420a7c9c47f09693df626a826d0a723e4c0b88f7d0b2a0cb27c9d0811f254216500845713e52d162308c2b1689420e1b98d94a10309b404d8221053941fe2c885729f2709b426a853d0a72112c7c98402a0fb05a41964aeb840a3bda145cf6d0bda0a2a421caeb14a604cc421500d823e05c4806507b864631d283cc51f0a5228fa36dc1390db541de0b884b8a0eb26941028a40a01b15c4765900d097141ce100825286b70d6c1db50718a42306a837c1331a1d41b681b83029fd30cc47274c5d86de3cc20f6c37903d928662958564936b26ac1028a468be717cc1484261868605a419541ed86ee2d3200fc01f03da098460981211fd109864da8ed7136a26a4102801f04c20b9c17082ed03da045408f8323045a31724dac26105c20b9c00f82ef0ae228944da8e67098e28640a2811510420c8c833c13318793d4626e8f509d6b40ec017498f82e20caa130c01f20da419c75a8261131d41b600f8eb517e941ae19f85771ed541a60e6813319e53ad60b8832b08ee3dcc2c98eb4a0cf048400f5037842a088c0174ec58af2090426e83af0a31007e76281ed003e2efe7368bbe9fd33b5c51b4ec5803e07b46094e178a524082130d0131449038e25e85410b2d007e1308e6d17ea385c00f8171148a26a47f482051c16038c17a4e17967e007c4c24dcd86f2397a4c2c9dd12c608147688b3c84c3007c5e48a0d05f208144c240e3866217fc19685ef04be0a2a00fc0e3003e39b45fa40e3803e2eb2050ce170afd007e170817102260cbc7b3801f0b1a028200fc17105c2370c819801f065e37347b383431d8a0984048819501c603a412b4b4786f20ddc5a34f6b85ce40dc7b55065840a3d4a82dc2cf20b5418e30982a6a0c30b3c7055055807e095a75aceb5206517ce2f98662a01b0fd480c4fd99d2619b27bdc1bd0bf9188e31185648b9317ec2e44ec5898a0fc425b4627889213222cec46b1fb10eae0b88ec483fb0654021812a83db07f40f640a1896e0eac0508f7b018240320fec1fd02e20b842ce440988b639620fec1fd0812189c51248719d6603b406182dc8c4f2f845fa8bf3170e2c8422d86270ca608942688dd3039a0c84438501581fe0502204c2f308113e9e22d845715e9396e167856099f300b467c48f985620ca2137d0151b5d07b62048a4503da4154137840920c223e425e89ff1cb6290a47cc171096a3df420984b70ae20eac7d380bd11f141862048a2e9cb7116c6ec440984de41540b881ed1dae41845e48c1d1742116c20484bd1cb5102620484b6a0c33b5c604505f889210127d3c32f06560aec7d35055a0aa289282ec451097a132a47cc59d11f20bb41778ee6a0ab2fd482a8ed30afe180c33d82f50c7a0804242836f09f9416e0e683529bb337642bf4fa79f4e09e482cc017005a0e7a82bc22709f941560f68baca0430b3c6c74f95870e13ea780c0971f293ade00c809707323f72137c1ed03fa05c4137858d06560cb42b8856f05de020425c8eb707323c027e8c3f1084d09be7e88f8083fb07b41378387071a0e640fe8ebb80fa020c05480b71d7507f63c6902103fa406481083290b0e33e2350c1390d4133e6014848119f13fbe80c83289adb03ac6fd426f83da35b4137801f1ada41547ee426f9fba3fbc03e80970ad6161c1378328a0ab064427a856f20653fbe7ee8fef00fa025c67c902084df3e9c05d826f20413fbe2b68571090213ec0b68dc29adb135c27a41ed824207b46b68fee9bd7) (q (ReplayFast.packedGroup 6 0xefc65b420f8482096a013c7111cfa1c5c10780b50152009c11482dd0ea614bc872878f00de0c8473b4e0b88b639923a1c45b09a11c5e3888e7d01661d0a388c71721ca382c38847178e2e009e73e80268e2f382c10787170a521c3a760c07d01023b02705ced7041d35961ca90c0804f083c3a585290ea5006e765801b00fa009c0118013004a3592059cecb0166006c054807d004e008c009802503c235960938d6502551f8e03e80810539083e1078e7d0eb11dee04180811e21083e3ac877b0fc61c6c03e808121ee382c10782cf05361ba2705c01b004e004c03f8331205d083e38d807d0102382c100829921e6083a87bc77b016a02a403e8081058a0b7481183311c16080414e441d810e10720d1c3c9034543d675d838d218109361268518a1e743943ee4e29810201fc71450f18106020429e4fab89260e8a73ec08100fe39f26aec57509b63572203c29d053e3eac20350ef805611f40dbc4b9036e12ca876d0eb04d23fba875c02f02ee40ba874c38507ea10aa873c4d5005609b41778e491c360cbc22581770805439604080831c353e5e1cd8f96a1c309b47a590d9853a037c04f508b89b2086c7395073843a0a5a37ec52b0df941a643f845b10c1386670c860ca0bf0fcc29b4f938a3e222276fd079146a148c51c44f19dbe13c271cc009084d10962128e389f03209410288849eeb14744424f598af20c6a796c4db0a713b8626d85490a713afe19f8e3d85ce1b2c0d7831a9c6342240174e058482365e2a484db0aea14526c6c4b91eb212ca6b9c269065d35762a485129aab005c7024d418086029269bc2011b79342e1ca84949a130fe47c04d0784aa095c037832299c306cc6704cad80961252258c4b1065d32ae07a8f9299430c747184c978ad2422a033c0c900cd16fe0cc80d70b7d0ee622083b88f9f0dd4275420f8f9e1ba4102871a811700e4144820f0115325665581491a1d310e65181491a0925ee014812492f3422409248e183f609da3fbc1b1064a040a0aac0f302a90d661ac843507591f06043880c8f7f00543df41b7836605e20a1c1b7028513ce27987b68f7f00ac1d045c7805a00ac178866a877724443fb81cd11c106be07d81ae8013111c1b183ba800f001c1d68009001a171a3ddc36b097212d427c835d20bd1ee621e843309951e9e1fc84b88f4725fc4be852912f2148c4bd87a709a613e410087a305f224c23d3c97f12fa14a44bc852f0f4e25a216bced51e89034606882d700cd1ede026822c8f4725fc3d1897b0a3e149c4bc89691b821e9e1b783911cbe25ca3d1c76912f214a44be47a18c360d423c3c36f1cbd1da61128f448e8308948148dc109ee0d84025872b820e00ba1b5c56d096a12e41b5905e8dfb11641ba855f0de33b8427546ed848215e426d85148dd736d424a46c7880212ca352c04d1a8d1a767ba86568cb3016c81780fb005d0a8628385031b0108c615082308c5309cc132801e8bef01442fb460b8a9243622d6c4d50a7107061629072825b18f43144037806e1ea435286fd025a065c05c80ab00ba01640e0876303c2073478d8d391a5214143d28f1704b21e9c3d182011df5070601b83231e3a1d0201bc0370cb204cc3578ed70b5900de32c830500b600dc0e045ad806e1964182805b0d3a04cc0e0c3231a1d00de32c8305006e1a74357857f0cf617ec19182f50402017402c8258806f19642518133060a04e40cb80b90156017402d805903c20c8c6798c9519f6124c0e681c1039634243bb80371d7e0aac19b85ad0c15196632c87350d6b3c743aa46599dae196234acf290cf519663758f1d0dd9073e26d8e48826f15c4195412d817202ac35a812d026e073c32c81de839f065c3bb85770e6a01740e786591e8119262b585690c9119662b585690f5e1d54324c1711c7a399a0e7c4cd0ca61964325861b09360d3c1838c4c826f1ad43d4412d8d6a1ea435a8777032e02e4055805b0aee1cd409686af03c20c8c834412d8d6a065c2bb85750fa61ebc25f84c1097a15a4363812d092e0584395412d828e1ad439a87190eee1a540cb805f00b60164378812d1a36127464b8f2d0c9233d42fd81cf026e0bd2378c05f00ba05846ae412d8d6a3f7c3788735060e04b2378c19700be127c08a8f4103c63502096c569017602e402f801d002205846c683491cce04b2363c735032e1ebc25e80bb0172017c02e805b0d8e342c6aa83070ed20d247338f4103c634c2363c05b092e30f235ac6f11dae1b1c25e81970ad215fc33d85cf0e021bb473386b50f0e1e5e0b38f888f0f15a425a476980be016c68384971ae51b1e363871f9dae1bda363c1970afe1a0c32a86f1208a19ec31e871f1dae1ad436381150df51bc676b86f08d8f017c02c86c709091d16792834c8e67344469b8cac8e3f1c7c76b86fc8e3f15dc399871f1dae1a7238fc57f0cf2191c191856b003a00440928c770b2637844c7871e8ccb10ec0f386648e6702e405e84c90aee0c8c63b47258e66116c392472b8fa6017402d8cfd0e0f141469046c7a1aa132a353c3c31b2d1a4e23883e8832f1e8402e81970f72017c28b85490f75065e3e087870e8a1cac35387070afa1a1430d86810b461b1c349805d00b237e41008257058a1da41a987bf1b1e0ccc18385611942150c0cb46a78f0e1b1c3a2872b02661a9c3e0805d00b2) (ReplayFast.packedGroup 6 0x195433d863d097a15540a3876309821d94027809f9e6a15b4734404f8afa1a0c32a867b0c3a1a3c05c80ab009e00443ae874308b63a8c06a82c50bc6175c0e88183013e040c39c8da507da106c36b4555897a1a7c01b87650aaa11dc734875d0e86071432fc1210d751556243875e8a1313fc28485230afa1a042d1867b0c7a065c05d80bd0aaa12f4864875d0eca39a423b875f090a0dbc7e68dda8a13148c2be86810cbe016c3b18d23092e1422660c51d09d532f62b88cc9155f09d419746a784da39c4196856f0b16392212dc25b19821a9c6ce48e18a6e14f415e88e084b73d2412d8cbc95232abc548845b15392abe22b8461155d35c66d88e6a8abb00ac00e8e011941155e2ab855d1ae1407e572852b153d3f9e5b58c131fce30720d3c07f034d333e03a807b199d12ae2558449214134761d7901e86d3020c1b491129a2f15cc664c47f08fa00ba1b4c369215910462088d171992105468e444b9a92112c7244e3189c609ac29c4da584da0a6a67fc4e109c628da02acddb20ba39a2029c05300aa33fa6b7c059008238c22acc47708fe049a0bccda50ab235ba080c179020202e45179092a13f0dfc84f4de99bd20632244c26d0b590f4e1bc84891db504b6242812d07a51f3e2258f0a8a4314843e7504f84d6138c85c503b84d607fa7d4cd0b0ada39ca7cfc4e303fd098e24f8e8683d307a41314f8788b615927b4c38d1c593d3e1f6910a8b4b14b42d28fa49cdf14bc7d44df3871a3c426e8c44b080536462a68e369977017c1f4875a968b084c10f802e83ef07dc286824105e12ca651588b1038e2762466c1cd03862332489c1c71c9921ee3fc8b291226070c43d48e990fa21440e387fa91ab302c7c3892a8fd71fac46a81cd11d10b063348243058216b2522ca391dae3052521c1671cdd28f65a28c72820304040bf4a378212046401743c58a5e2faa12dc3c504b528be1fa90ee89e706b40f044ad805228ba0f9c0ed2229064e07684ac80cf07cc27940338066019a06ec19301b917ce1ef85f2884b0384212419d80a60672517c0151ba12896174903a941b02347cf4627895e189a4ffc0491be527c6092812900963a12211c04706ba108c1d040cb81963d3a427c5691ed11e3e3c78cbb1b211fe63fc81c5039a238a3fcc7f9109d27761bc8f36927b11d46fe48b59486208645a8a4510423f6c50642cb859615142b048b5948a28bc4ee911b223a24f44ff82cf08b6272c00f88b50a37071c28d4821948a208451e904f0a52434c51b4821948a15ec33d86830b9e195451288b5104227fc89489ca904329142bd867b0b9e1a0c32a8a25116a29142bd86830caa28bc4ee89f109a2073408a882093e328bc228846113e20e2c8924a25945e277482284bd144a1e5c7ad512b858a11442b25129948a28bc2bd86830caa116c2658a25097a3dca893ced90a3a190c76d5125a24a272a707c1331c1d447688e8a3ca24b3ccc00f4de387d6378c1f4511d948614a488e904ea247445c7d25121870212527e1c5770d960b9c19f8fc2a23f0d041964ea59d4a15f288dca43147a14a488d511d9f9228da88dd0cf146d44661628e1ca22f190c2754cbb9976366a15fc2bf0cd20ca288ac44508e5444e08b872aa2230fe4887c53d0a7615b42c484b2a21b131c25b84b3036215a42cb4103896e12cc08185690ada3ef42cb8e990a7d442e2a48e36a21315dc326510787f2363423f81270096010c778426380f2098a7d5c04b1f5503a607481e08b9304cc2e44cfb84ea07fa64fcd2919f6052464f42bf857e090a028c05300a20532143c2870a293e2e08f84931f1544160a48c909bcb336c2728de5002e0492881c47722030fe46c6468789aa2da47888ef103de011414a8686a1ff0e3427e4d178822345a87ec365076527b600b8029024d2796014802d20b2398c1d149e393da278c1bc89e4a0e304740858f509ebf2a5c0e68a7c9e1b010c0ca4eb585be42b475a417b81ea05ea06ec0dd1857010c04f45c98296172417b4b45968a30ac5c44c0d8a7a0a742258f0c885f10bc7af90710a5a149c60650719ebe30542738f5f20e143ee016827704fa0af47a650f989c62da22f9c15f0e2113b62f984ec9a7b349c2748d3ca1ef09b414e50c988b6157a82bd0c9205239547739056a1e7070c726509985b6095a707c5810296172c3414ce7843a3282671cd3704ad336e015801902490a161428ce719b60a0c67146278366189a65dc78f079a32ea706c1c718b128f651e8523148537260768dc8992b325469a4d678a8216b23ddce470f75353613a8ee71c593526136853c96e700bc271827516d30fe429e4687813a02bc0708ddb04f11786213842b0b53038404e42878ade159c1894285850a359c1438d4c850b0a241428d48895b0adc16e442f895a2dcc5b48b7a846701f404b90ae80d30fcc71b400580a2178c70785f7000a16a42f0800300d204cc11943bf9c1a10bc1df86869e23135427d4e1181da384274fc4b5081539de195827e8a1b143428885729ccb10cc1578e0e9c230adc7084cb783f609fa1d6c4db0a661452069c0d30bed03f607e9098855b19ac74f400d8a0e10ec70685e1075a0034156478f8f1e32d41e38d948f1f0efc1e18cbe81933cfc6524065819201923a9c1751ecd1c5e19781b1065105e608081788e23039c866425b878e)))) (q (q (ReplayFast.packedGroup 6 0xc8c027805d00b2094a127c05d00be15d478b85170a820004027857f0d02168c008805921b60c8c12782538d5a1aa47dd82cf058a3aac34c424f80220004191804f00ba01640cb81cd0602446412b40d58022128a064c1cd099d007602f8059003a182c06483e90f190326064805f00ba00742ba860b1e2e145c2a087d508a215fc34085a30abe14a43e340c98042007205ec2251c8d007600e805900be04e43c583e907ce1f4400886ab009e02f405c80ab032e078423881cd071a35142aa87c4803b00740648011009e1abc3e6824f01aa07340cb424f80b2017c00081390f260fa422883e706de13fc008805d049e095c10e86b50645093e16287df0aaa1bc42b240d580b202ec055805d01aa0b7412b40d58f9a1b9402c805f02721e4c1f3836f009e080427786630c360a9c3ef401d8192017c02c80d507ce0e443d480110d5e000400e824f02661cd418e90b0849f017c02e805b19fa1c1c68d40d59fbe032600880010272035428485230afa1a1430d80c90d421e24129824f04421b6c027805b00b20b3c62182a68193035428485230afa1a042d1805f00b20fa422880c90abd142609c805f00b21e443e583e706de0e4472f879c81ab04e402f805901aa31741f38790860f070c70740d59ff219ec32d805d00b23e0c1008f251ff21a042d1851f1f7603262a080d48023000418f8139002203243c942539c8e1e320e0c5411cb50326008800101920c8437b40c9827200443c880c90f1204ae29485f48193004400081390f22017c02e83210dee03241008df90a4604ac3c540c98002004419086f70bea04e43c8805d00b2148c12b83070f15004600882010192000419081c104a61e643cf86fb1df61e72129c05f00b2127c1f3838b015602f434941c180020c8410081c100be016412941c180be01743ce879f0df637e4291879b025715d42cc40118192017402c80110256095c1628d771f220e4436081c10f3d094e24f8d18825700440648001009e0c84284879d0d821e643cf85290256094a284c0010642127c28485d70e321f3417b85ff0c9e13ac3d7836f1d09175e2be867b0cb617ec17b870d09d60dbc74287008a13017c02e805904ae0fa416284510a121f2c3ef851f0fa2182c3ea450980be017428482f70bfe168c2b185410a2e15543e685230f891556294851d0fa5142638c85290e190c1e8678d7684a71e7c027805d0afa1a1430d8353058a341a008c011019204543cf40118192094c00881150df61e7434a857d0a52148c3cc90cf0f35094e6bb8f4283c7026c14f41d18c82147476141c1809e3874095c1c7032d0326736800106423b2438c40218c161f62008c3210003004401080c90d4600dc090802100221abc0cb857f0d06195402780010d2d0046064804f0256065c008857f0d0619540e086c10003071c0009044838315fc33d85fb02260bdc37d4011802202e4055805b00b2127c0b2811503bd04ae064801100b601643cf849f02ca046c0de87190d6a1cd409583310aa904ae2fe804e819339b4764871900421abc0898197009e39b4764871900421abc0648f410c2a0d3a064c3310eaa3d9c08981670da2065c6f68f8880030084027805f00ba016c02c81e319e634c46948c9900023872010c021028e00da010c0210192051c02d805909463252064c0b90156051c0f04021828e02e405581e1009e017402d80591e3604840cb81cd19e600843d48133092e1cd439983110b263c62010c05b032e073467980591e36017464f81d1004215fc34186550e4e1ae424b8dfc8023013c02e805b00b204e47ef8011038204ac090811b0d7e1a840e18c9f19e6032439181d1860e393a0e0cfdf0bc6013c37b80111fbe04e40cb81d11e4607020e8c13900be016c08a86bf0efe071c70a8cf3092e34c2008c01102571df47368fde802300441b78139025611dc3c1412b817202ac0e840c980b60174010cfe9062100460278011004206f402d805d06220cc47278fde80433f7c02d805900420594736877d092604540cb8d2f038e1afa010c05b00b21a8464a8f2f00b6016406440118272016c02c80210f1214240088165192a1a82008cfdf02721c8c02780b9015606f42eb81d90022048438f401180b6017400e80110256094c2bf8d0f1aae1a1418387a08baf06f47ef85d70bc739b43be425380ba0164162822504a5175e027805d00b2046c37b86091d291426284815b21be14267ef857f0cf617ec02d805905ee1bdc284877d0926046c6528f3f0d41142672f8fde804300842738c6f1f5614220e0c57f0cf617ec02e805905ea070470e45098272139c284877d0efe1c8c027805b00b2175c19885e302661a8408d81651ef61bda2f1c05b1a1d175e02d8555987a35d402e83071aad1426010801109060e8c79e8d7883a340f40ef40d580be01746d4404f8eea15543bb80d50afa1a0c32a804f0eca07440cb85090d3e00dc6fe865e8aab1ddc06a857d0d02168c02f805d00b215543b78cbb1ac6368422885070abd155630587708a8b0e4471640d58a461dbc2ba80d48a131d6c24f876503a3065c3bb857d0d0619547bb875d0cf618f43af84851bb20dbc2288ddb0ee1013e3bb804f0ede15d406a805f00ba016428b85990a821dac6de8f271d49035602f805d0a5216643b5404f832e14243b88545087a1504291857d0d06) (q (ReplayFast.packedGroup 6 0x40f680d500b202841df858d18f638846418057098e131487284d51cd616b46478f35095e09d413982af087611bc62580c5191201dc0cf80c71cca029c00685b718c60ce41828242877f028426a8059077e3cd427743bf8002016405080d51ffa0efc87284d50b0613bc7348b69073215c413a8d1689df016405080d51ffa0efc87284d5028a4164207804d09ed0efe87284d509f6085c113840e83db051425040a1828a016425084ef09fe136c2a48f35073a31fc0f6814500b23cd41ce8c7f191e11bc6448433014231ec15783bf0a6d02860a280a11dae278a0f6cb5503da2dba277c145094213ba1dfc5471b62199c1df8c8289df10bc646449789423232207c00119921b1c017437d80020e843d3817716e50d5e2328572828b000424b814500b23b2c23b80d5094e1254025835d20320df40b88f7306ae3fb21bec00100b23b2c23b8145094e125402580d5092e0d7480c81dd18b21fac1be83f9205a13542b985770c5a31042078842892f051402c8ecb08ee03547289077097207740bb84a718b227c4170812306fa11942c2857288cb0004287437d8ff22d920a2c11b00b211dc1be81450972000402c8ecb02360df467f80d508ee05142328573064e443a232c059028a16147284145800201647658cff023211dc06a83f9080228dc80c82750ae60ca42c881450b5a0584816437d916a3b5c5bc4357800240bc197859303f505160508c7506ae3b4c301858d094203541a1833f00b23ff40a28c3d06fa0bdc4f3437d98ee394424b8db118e10d5e63a805901aa16341ab8f7309410d5e63b8b5716f203541a1833f00b2388c61e849718e236c408185491d5d02861ab8af706ae2bd406a833f14a6028473e82e106860cc402c846515e2148c2be86790c0a0c2c1be86490b22164c421810306421004267c10705210df619880d5067e0d5c5298af508ca2bc4291857d0cf2181418580a106fa374c190884288cb0d5c05080d505c20d0c19f80590aea152426d837d1e6a15cc6e98aef08de2b9c23b8f0506423e9c25088431a3d0d5e2c38357014203541be8dd306420354170835701420cc402c84650ae611dc769857f0c3619ec1a6863d058a121c7a58b53059e25aa232c0d51cfa138426a84e309b6017c21781dd18b61fac207c1c7038621521bec00101aa39f417080590402089410a8223049e345c664802b02ee136c3d3832f085e0e8429a846f191636f46408c87081e2d221abc0a101aa2dec1ab82c5059e25c4136907286af03540508b7b06ae0b84198834d0c26185c32d85a306fa15042a48561017a10ba1becb7b00b22d9c1be84d509b62dbc21784eb0aca0dbc228845b1bb62d321becb6716f63cd42b98b4d08de11dc22d84a119110d5e06a8343066201642b485670c9216442c98e6911da39240818b4d12e20fb4167834d0c26187420d8b6683b315240e740a196ee2de41988af300b22d941ab88570142073425e81d886af2d940898f9b11d5028606a8e7d01420d341a782cf038625bc4758349823a02e2148c00120d9093e0008215206e138468b419783be3eb202ccb6116c60d2463c835716ba093c0cb8b5915da2d7c3c2878101aa0a444b6826d1c9238c4244853b0b8a15bc5ad83a7057e3cc402c8dbc852331e42be86850c361a042d182cf1b660a9c1488c6d08ca06640e682511cca19cc61343578692065c5768b5f01aa365c0e7896d059e092c6364349832e2d7c5b185230a522d745ad8d711ab90b1e1028fd8832f2d7c5b085490a82065c1278b6280b3321402c8c648523148c81042538a9235746d88e36849f15f434085a315da2d7c06a8ea51cb60b144b6826d1e9641cc1008df913d108c612f8d6683b338545b2419796c62d742918b60827304cc62040d581aa29f207ec1331875035606a80fd152d035609c80d5137a3d7c089882e82732a5c46381c701fb000454e8a9f01aa26f454d8a950e7a15fc70e8683058a0b3c32a8949099a134410e9073097a1144548829f04d639a46ed80471991035676b8a9e817737c426840b980023dfc7338269199102ae1c2849480bf000408e909480bb03f409f405b86ae0df202cc3570cc9013e1008edc806f0ddc891401d810e0a42008c2011c8d00060088001003a128c0908036804316842bf4005858e17da000c00101aa0072000c0b9015600440ec8021000204e4027805f00ba016c02c8037032e0c74002872f0d561e943e98133039a33c46498cf51c3a385425f8230800b065c0088037017202ac0ec800100be017402d831d000a1cd435787a91e8233da002c001009e065c2bf86830b96004401b831d017202ac0ec80bb000a1b0c34b8133039a052a002c04f032e15fc34186550cf6173c09c8e03038e41147278e1d09a20cd419980d90862017c02e805b00b2313462a8c3b000a308205dc04f0afe1a0c32a86b9038e411425e84d10e5211dc3928e690e610086010813900be017402c857f0d02168c28b8541017615d43c88f170f123eec29482c519c502ee02e805f0a2e15042bf86810b4619ec32d860b0aea3c5c12780bb1e3a1d243a8805f00b214a427590d50abd02ee198804f0afe1a1430d86810b4602ec05c805d00b20d24129874500220004191804f043a133c3e58fb30dbd133e000801106460874100804f1b7a007c29486cf0386393a129c0110002) (ReplayFast.packedGroup 6 0x423a3b7c3951d12342a3b5c38709e9185627e83870c29077e05880c103bd1d7e77784d3070e113a35fc7f510ba021c40346658a4e00322efc1dd09463162143c49f050e3a12234c57f0d0a186c34186550cf6173c0e68dfd09a238741a7843101b2069415185df08d2021c0c645b98f2e3d9a2cac4a318e911261c0869287631bac25d437b9eb6112419d433d9bca25e219dc4771b190c5e2eb8572862311dc2b941b983720b361a280c4856f0cec19e80c4841f048c15b4209841212541c286d6841311e436b41d789be137436b417f85ce165419541659c5e0592030c47700c104fe22090fc826303d40bf40d18afe19ec31e831080430084294851f01a2300c0988889027e060c0e28ed720f20c743be413f8042147c29480d10262222460189231672008428f85290afe2fbc342861b0d1a0cc47898adc8263008428f852901a2009c76b9079022e0b7c18f8bef15ba305c6e981070aee093a002c1c71c2a397c70e8c23098212fc1bd82cd00090346010852d001a00840eb8131041e14a443e852d165615fc0e186830d0a38742e5861b069e0cc4151813f063a28c417c814f04120814068420f8042075c098820f0a5221a40e2818303ba3b5c50d831d18a1083e098820f0482008429481d70af214b476b83171d8a1c4c38a882313be07142bf8e151c3a1a0c34284bd098212fc51386550c363944268834f0762381420280d905461034234420f83ae09040108529026215e41078509062f0b7c18e831701e64422284ce6d141d083e0c182f30251075e0988579004e0904762831f00de04ec107825903ae199436d82dd01da142424f8e6109221b7a284c1830af20c7c120813b1ec60962188c48509d20be2098c311004204c429485088abb0a8c2ef4131826209042bc8e051d7e14c676b89ca8623008429483110a1338144934311804215e4120831f1d8a01bc10782c51c0a14a459e857f004e1a1430d8311022219ca188d0030b710ade087802e856b15e4120831f0276045c35f428787021b5a0ebc579056a0adc143413b85d604ea010c0210ebe2fea0a6c33f1e2504c62bc811305be009c2ae831d04821932010c0210a622b64365817117d5008629880210a4614bc0138ca10bc604840988e6d177904c618e876f1d8a1422030c0490d1500863b58ad50ed6075c544852f001a0ec470282410ed6009c0308331068e0d1406289cb00da0be41008257058a0082030c76b00c238144e540618a5e003476a88390afe1a0c2e58ec50482009c0e68e1d058a095c030806b029a19cc0988f5883af0c7c120852f001a01bc12c82011c0a0be44e5413f84820c442bc831303ae009c7628673027e01ac05f80ad041e096436d82dc8ed714c4291876b0a620b9c29780270482003470283b10b8a1b2c1308ec5003e18a40b686db018a1dd603690988ed70cfc7898be68ec7073472745318ed614c45fe852317f21ddc76b8a2a8a631dd43b580270ec60c746738dd30446085448e8b33038e14c23bec1dd18a114c61738e15097a3ef42bb85c51f8614c437847638eea1d8a3bbc31d0edd1ca62bb833f0e523f0a3bac7750a462464702891a8eeb1dac2918775063a339c3b7899d165e071c1678c5118d21c7c6e247758a461d7470287719dae22d23b7cdd304460b9c013857904820c5c07982910d860d9485a476b8ed62b5a1d8c3b10aa63f4a3b5cad91c0a2b523b2c6730ae51d8e76b8a388ebf2ff42918e0517f11d7676b8a348eb703d409347558bae02aa3a8c3f70bc11d260e287428e8b0bdc45a4741880214da39ec09b03291ce60dd80c48a9b152c2a680c48e6b152c78784471c6d1cce0e38731810e30a22e4c1c50b911cbe0998d128e5732ac4f84729849e3daa393c1c3054d1c962ba86c30ae51c8e16c82db01891c7e0578dc68e3315d42a4859687570fe41d5470da2563cca383cc431a591c061fc910a8df7096412a80e500e11bde06f80a28003000465e41a78002069a378c0011a2d1bae0008cc886d300041b446e5800233fa36fc00113fd1b6e0008b448daf000451b46d180023e2a367c0011a991b1e00089e48d8700047a846c1800241c235fc0011d6908ce0008232855b000415646a580021a9235dc0011c211ae600090ec8d6b000484d46af800243aa356c0011ca91aae00086ea8d5300047f746a380021d02350c0010e551a7e00090568d33000485741d58002075234bc001212d1a560008d468d2700047f5468f8002424a339c0012121199e000900c8b3b00042ce4665800240da32fc0012031185e000902e8c2b0004731460b80023d5a304c0011dcd06ae00081aa8bfb000475344438002110a2f1c0011c01031600080c4805f000401745d7800236d22d0c20101a916660e382a68b2b06bc18a455585c20c84748453588ca392228bc26d2221143e2288db28a132a642948a9c89df026c14e44af9aba2e54885408d811a10a221dc26d206235221dfc00102e20eac200902e83db30cc0cfc0a51dca011478841458002431c0c98c4e81ab0c846e940a7814e0c943d340a787f2165429d40579cd234242b680568143021c61c40599fb2396a02bc3f916d21fdc25b400d801a05145a8805700b2134c5bc8fc70afd01660068b79028a2ddc5b88523092d015e5bc8fe71fb5003600680a109aa01642a48f35028a429a006c3bf0b12))) (q (q (ReplayFast.packedGroup 6 0xf2c1e68cc2879f32fc1e78da292df11e4107496d9d5a14f24b5cdb11d5e39aa4a4c08307ee12fa05bc473016e11147a684be924f0ff4062491b9b5a2e8c5e590811815246615e8276921f14e429d808308c924166a28cc3029234821e8cd991b2a0f4465a48ed80960e8a25dc3fb09750db6757836c91d73664661820b079a0ee46d148cf8056006409343c985c240cc025875a83b702bc05f81da876739f417086f084b70ecc3c741a38346096a1e3c3c9195e361c1e38d8090b304cc53a479d96ae23b45aa8b6710b229840e29011090d1d3e4358bd3038a24123a2c0eb08e11c7e6c18d590a0a362a2adc1331a2a34342ad8d02825b0dcc09646c39aca1e7235ac2e7145e19ca351ce9d0d861ad2158c1e309de0ac465b45b995fa0de458445a1840237e2155c36f1df90a0e6b28e7302120464356427b8ee209ec15582830e9e1a8a141c77104f60354155427b8ee2243c002857d0d0a186c33d85cf11d60aac3a2827b12362fec0e3834f066216e456b427b8b4200142be86850c3619ec7498955119e2b440e3835306420a0c6288c670e3e09ea2d0c0050afa19ec00285a11d25243e00289191662243c08d82aa921f2614475c771055623ac08d890e91d723ac3b849238752320a48ccfdb161d243e4878ab8922b00142fa4745855600142be867b0bf61d12487c0051fb51d1608987448f73116c86487431eee15943dc82a50336381a386c36f0e1923be8678b0c81ab089406a440989a61022475c5550555231e2c984ba911b02bc73b4889a08a290c7c448878d5a13da09ac1151a96221c36b40b5866a04d418540a9815202d416e488785da09a4440c32f0e2e05ea386c2010e191f7e0e2896086a3070c3ef41bf866a06fc1a84879810e211243bc11f0f3921a6799869521191c3638681e290bb27745c3485788c225da42ac46117190f0e1e18cae86930b841a4858d131d1a5e00f8ad6845308a434b4843844a43fa417c2b304851a5e08e86968ff318b483747f7864631e23c4d00f0f111fd627d903509ae1fae08f86928fcf0e5427e47839ce635943c147df91ca073448a47d9845242f4813820e8f371e6c43b8f8d164d133e17084ce82e7008c0b94799a0461e6205cc41301710d2620983488d8f009436342879d960a1a279c0eb09e512b601584ac8ed7135c3b546d180ee333a247c48f0da11f5e60685388d9f020436746c7802e1b1a357d0230d5d196681186588d73408c35c46a9a0461aa23cdc8df0fea073448747898fce22ba234ca01054e24c2155c2ab064611a23b4c0931ea9146600c809900963f72202c36d0ad214621bdc21d1d220b8c1bd8e27013209fe14f827f05390dee27781e304ff0b6413f412f86761014060812f06f508fe11f82d904a90e9602583a4862f15d418b47398b12162c39c46a18ae619ac248839e819701d406543178d860c5a24dc2e3041d0aae24d82ab000a17f62518c8c8aaf0d0c1a085fc897f0c8434786a089370c8423442ab82420aaa234c00518f10aae08d800503ba21ec62d41798aae05e20ffcadd0a3e2b620fcc23b03fd03fe3a189fc81a3121c4324007890e2c2a002c7710042001c002852314ee1da400380050a521e22003c469000e046c3b84007800a14a40688bfb0a4603fc1de88810afe2f5476986790266186c0fc864709361274185830d098212fc155800703922cc2234c0d1000a14a45df42d7854e2272068c0d108d20b5c45a44698ed20342204c5750de103463b880ff000a148c013879b044a43fc2bf86831802221c5cc8b370caa1022002c7d7000a11a43ec88b5182204540688bc68fb311a4089800588d21dc43eb811b00091a86350802905211f5e01380ff08d21dc43cdc2250f360c8418144698ee211a40908e6d178d11a623489268fab1b0c18847d39666147c59c4469911a301c2bf86830b9619ec2e780ff077a07140288b3d1c0611a23e8cf931105133e19084ce800b249c5e3877101fe01bc19083bd15c230443eb8c07167a2f642aa8005134d07fe13481fe8f9b08047a240db81b63aa23e5c3dd18691f1e24388f68f8b071426847af87223e423d4c38b08591e962eb81250f43127c89086d684cb05d413284b70ae23382132c175097105ce01580150d52185c132817301891e7e2638e508f3b0434356479b8ade0b8c172860909e906c60d8812e8bc7178c3cb47998cbe263a3cbc303023a1a3a293c49f1d0903fe00685270a5e03fc60b46df872a1b7a3c5c095217518865a7852316a503fe0068621219e14bc603862101fe134c820852f0f16007c2bf8927167a2e7c34181c70caa423a3c5c52f15c11886296852f1821068e0d1862119620f2c65c43c9994e32a41e48d7c8f13008453840ff81fe2d4407f852f178d03fe3b88b6b044a2dac3c388ee804315dc01080270f2e13547028e471c5a3e3c8148201044a089c3c4802b05d615cc37880ff217e0cfc16985ad1c36153c201838d0f151e2626a87888f2f00843bf8770835f06bc85f479381620b723c5c2f90f151e462d68e1b0a9e100a3c6c2f911690c3e12e830f04ad1e2e3c5852320a11e2e4f98527147d1b7e27e810d0dbd1e263c286a5055a0d7c17388e08f0b40a4113802e8f07135c26c820e8f0302bc06184708dbf42f401384f50ada159c36f477f844a32821ddc3bb0386071c43c4777838e) (ReplayFast.packedGroup 6 0xcac197833104ea017c106819d0a523f6c70b8980833b21bc3b18bde829704840a5817115dd052e09082e11cfa0cbc13a805f041a2bba003c2e11cfa052c0ce8331065603d41488dd304460b846e9820106620ca412f832b02ce080c08d8249000e15fc33d863d18ea121c0ad8bb911f6071c628424984923b4472e85cf0bd618f46d787c71f122652124ced1100d080e170833106560ca413a81dd0eb6061c1018c5111d20d4421b420385c20cc4195832904ea1d6c0c38dd304023b443cd82d705a1061e73e81230ea2083a0a5c2e1033a0cc41958321065209d4124820305c20cc4195816706120d447698e410b9a061c0a588c30266240a184c7fb10fa39047c4420385c20674198832b065209d41248321061214a4170833106560ca413a81671cfa03d42f98123041e25bc18b846506aa15f46de867b0d021a0c3428efd0b9e168c32a861b06de00f43e981c903860f34078c89b117e1b1436488ff1222080c72d8333066a04cc2a180f10b350f362be86850c36072434186550b9619ec2e78f89039a3cac70e82a7029e13440d2843105461acc1e685f68fa71f4c40287f310da396c0c58541010e3cd442d47d39f121f943f88db300aa116c3f645f38be614a47208ed31fb6186c3e988f50387070c0c347d39f12073415388968be714a47698fdb0c36200c3f7859910c50c2612483210f360b5e0b38e411da6061c30d82d684930c8409e81dd0492297442888e51656071461d813316310926190816704920c242948e7d041e25bc2be867b0cf21a0c77e85cf0c8e19541b785f312c2237458e818b08020214043842b15f917ce2f9904311b623642008e51097a378445d45f390021fa4424818b00aa21e2184c5291c82160433d863d090e211c584904311ad09263cd88df1c82061a0cec19d049217cc18446bf8b063d322f9c11b1ba608042f98ed10afe19ec33c86850c7a181430d834d058a31d424390b71bfe29922f9c5f317fa3e6c48e45f39c9e3b4c30d834d059e26540e3889c86131afc184877d0be620a41a846bf8f361df2124c19d1ba6080473e8249099e046c4038ed11b7a14b435f87d2900f2ccc5858fdb0a4614bc59786bf801a0ebc6ae40078afe19ec31e8487000e3b4458842499ba60b8433b82010d7e077461e8c5102921e6c6de8ed118461f4c1248d968d7f21444268af10a5236ea0cec321033a0c2442285f38d7e17cc4748e4e8d7f0774441879b100e1afc1678c290dee313a184c309108b211441483511c9d21163cd8e4e905314a477f8e4d1c2e16e60e1889a861307742dc85f311d20c2443945f38a52385c40289130fc916e60ee879b10de0c265768c52833b0c840ee85f3033a081c16884370a5215f434186550b720c2463e45b9917629643a48a54886f23944b28b2b160207140438e4103190c26294857d1b7a3bf433c86830402181432a8309045e20a42dc8fdb086d20a61708e7d0246043c232831119f6164c207443795f21d2446b42d196661e6c5938e0b15fd0b2622d8690840f2c8c58e88db163e14a40e28c5a833b214442588010fd22134414884515e214a422d80871b7a19ec34086791dfa3a8c10382030b9e18742d1860506e20b44164841b21920c2c21b819d03152bc64288fd5109917ce19081dd05c22bc4195813d15e6314c61f8149184a31ec2cf85f300821d6c249842c95e72144426852918f92bc61908aed10922bb45918b1d14ae236c58f81c50a52383c58a4aef963e2c1c2948fda848f091c6cb4aed8b1a015a573c1cd0386245a529ca53153e073448b417ba0662a740bd4ad188ca0c4254fc85314a6239a54ec0bf04f21c5a05dc80d1336073405d470790a61c1c4b348d1907e070c46849a7934e2fbc28f8bea89bf0b3c62741f989be07e254dc4db148714e46df85148d1339f4344805e87030e04107468989b6290a1d3c3a70d1214da54cc4db047640ea47cc0ed1c6623e416e4a43847633ea51bc2e11cfa136c10e8f4b1c9209b416d87170a9925c651b88908e0f25c464e82890e0d246e52187fc90cb246c4328d94952f233c4764a1ba1520b724b6c4db1b2225b2388cff108551bee2cf87110859084641786fb14364332106c17108fa100425c4003841a000c1084a9182263b1a1b1c08306c6178a1b0c03f09522dd20f9c02d00560d841bf8919043a21a40f981e294fb13844ced0fb13c50fa61f4899d04b9101626e840494ef09cc4f14a61a1b20a5a432c86514c22f02159c06f19960acc12c4a7183be03ac6f1482f84ba20bc12c49198a7a246429b4a6186e60ddc5cb486586ea0ddc5c0485f9d9606dc107448b90be122c4324a53838a070c5964a4390fe071c42942b385660b7251bca7b02662f7251acc951081286e05782428f27030c3c940e581ca0a7a12dc25b00191d461c28750836f00ac0db49ff817e02b416e4677827a19dc19544bb898a12ea4f3c867110a222c430912711210cee200833a93cb15bc4f1868e836f10040db49e387ee14f24dec9bd181511c62388ba0937b2eec5c88bff224e30124d3c5290a462f9a238cbc91832449c60943e180120d741fe847107c126762228eb284331e5c10c805e801735ac6828d530e0e002a4c2c4a907950f3e237839d079d0ed61d383b51cd525e601583a292e333348828cd487a3007c13a8dde879f00341e5c3d1079e)) (q (ReplayFast.packedGroup 6 0x14c4b340ef92fe26944c491271341036e5c58bed07a62ec2066cb2517ca24344c98b8b059e032e22d851a816f09dc16980bf01861544058c4c90b2d019659a8b3b1606449c589405391ce2c0c54f8730801f14e429d84e10805001e003828119ce087413d8ec1001e07647a285490aea136c8858e3100a60c0c058840d0ed23d341f9849b04321a3c6b780990096045c0ee80b7077a128c3168c9500ca20e429488e91a7902de0068473130902c6003821d00a60c0c2b88ce704f6003c885857503b23b046cb8d5d0e6a12bc1b18fff05b618e42638719036212d2029c00719ce09ec00785491c62136c2ba8ec1043a014c7a68d9704960a7c04c8089a11200ba029c00719ce09ec0078ec1043a365c2578035806a00e6125829e806b152471884db0aea0bf402186f0801f001c673827b1d82087414080b1006a1da40658dd306060b8c0a48113022e12fc4a489e502020d5433480db05261b44417806f02b2054c0af842f016e014c6a88d451ac634946778d211b46079c01c80cd030a0224077800e8293001c10e80cb06060b8c2b7856b006a339c13d8ec10292036c41780411ade279471383f7070a0a4c21540db81b6032e01a80cb0293001c673827b043a3b0404d84ef21ee017e135811d00be3d341fb81f321a101966a28cc31a4233bc0a480648197001c673827b006a0c840588ec1029627b425180cb04a2063c467867f071e00bc3ad80f90f4e269c646418f801a10bc54b88ea8197001c673827b006a0c840a5821d01623d2c065414b8642001c673827b006a3b0410e810f05fa048c232818f049640ec0a584a70a25063e003803519ce09ec76081230642087414f907304d619a40a59054819709ec88380ca8297043c17e838b0bae1254232802f0d7e437206dc00719ce087412a866920e500d60038ce704f6036c10e8035060615bc760879704920474090811305c615c405884a3105e084403683e10a6e154406283a5134e362206dc00719ce09ec10e8035060615c46e980b11d82036c08b811b097e06dc0e140db800e339c13d821d006a0c0c17282e30ade15ac6e980b11d8220bc0208d6f024e0cec0c781dd029634e201ac00719ce09ec10e80db006a0b8406ece71032243da01ac00719ce036c19081210162087414082f309460bf40d480dd04a2092c1e783bd031e330c6b18d51006a17642e085e50b5607ac0198d691d6233ba06ec00719ce09ec760811d0216119410e829f20e60374047819104d6099c02f81bb1e0e092439c8536874b131c84e424987fa153c29b40db800e339c13d821d01b604c6870804321ed040e886810281b702c40988321119e0e9425180db04a219fc1e74131800e339c13d832103ba3b0410e812314c209ac107833b0262043c23282fd0bae15cc13381a901b60b6c0ddc5830b0a161c29b81bb124d052e124814a81b7001c673821d053e036c83940b1800e339c13d821d1c8d001e003877f0b9902767ee80430b52027421380b11f9d173600382250b73391c13d40cf99aa33946488cdf199a033c675459b8cd632ca289c1230eaa083a245c465133a00ba21bc90f010211943a0802e87a30cec10743cd8aee0d1411e831286e339f410685e286a307342dc430988ee0c448028d8c85af048488142d19d962b420d7c5770d960cfc0d742079ba639f416f8728833b0dbc078c4511bb5001e003802101e231e2003c19d0aea09ec2a484db000e290a0cec27b000e03c40ce41ff94e6148c53741c99596253c54288cb0b322b120e1cac71566063c4ee8aa4833b31e40c7cad503fd04e623b857509b60c44171885e81e304e4090831d04f6001c16b81390642081c078857509b60bf418840f184f615fc342861b029603c40ce414b8afe1a0c32a8a87118a29fc4168749151903c62bf867b1d960b4477e8e93021e048c23280f111a220fc5278e0f158103c61b7803d0afe1a1430d86830caa11dc0c7837101e2059c7ad84bd1eee20dc0a5895081e315fc342861b0d06195434085a30cf6173c3e988cd1052070c0e4874301e10b4629481fe840f0774168820710910b5e18e82d7000e09ea16bc139024204e418e827b0642440c2bf86850c362a145658835129e416c56242d18afe1a1430d8acb119620d4393894e8493233441a4139863a09ec19080070272080e769861b033904e618e832104f6001c101883f149e18b425181391581080e769861b063a0c8413d80070a523f6c419894d156a416c540419d90722a2456c8acf20b6254a0c7c94b154e416c418414b919a0a9a065cab315962b547ed40518aea152454d4007800e044c02880ca81a313842ba854906ca144a065c1210b2900063248171000215ca028ce7d000e0474085846502420c04089814b033a080c0b8818f03220924251857f0cf61a0c342863d17c6172c32a861b05a203440e68d3b1c3a13342688cd51a4e014415181a50862032a168c3311d320d3c4f181cd0915092600382e10226052c090819d040606440b88e7d023a042c2328301005e1a2467d827507a2092c1988249134e0a1477f89988493202c3e88284840704841708e7d06560cbc198827500be08342bf867b0d0a18f430d834f17c60734068419d9cda2c420a5c0070242044c0a585290bf9052e0ce818f02e2052c09084a310de2f7c0e68c58833b052c09082e11cfa) (ReplayFast.packedGroup 6 0x79c05e80b3044a374c06a82e100a619dc08388430952139c00382f313da1e7446783b70176000c050829f01321d6c35785590b1a12d2001cb2505020774254840d1792121c322861b10f6349c00180dd0bba026402085b319aa183464d40dd8eb6392c19540bb81aa0774083800713da08946e9884309520b8481980dd07921d6c05086fb0f1e010c228842b0e0e0fc423980af04f20ca466c8331017502ce0038ae30166014c0a4805f9522087402f84ee8293014c0598a910292001c05e811d0216122c232802d159a0fe48888f3504e2153c2c484b702d606440628ef1085211b44764149824202ca083c2250f0503be783842a8167054c05980531d82001c083811701de12fa083ce9105c6014c003810706f6441c5664107800e014c760820f01df28bc56640b38166041c08b805302360294077800715c61d645478adf15b6255c572814907f2119428e86410a6e168c0e04149890e2af2077c007044a0522059c0ef0aee0b7c0298007029608541128223031e2b348838a2f09ca02cc378418f8296089410a80ef0aee0b7c02980a505ae0c220adc38b06b610bc097414b994203be003815b15ca063c07785fc825f077400684a7025e052c6d0415b80a608943c1884302a6001c0528a2f076e056a0c2c39909f5056e0ee84a50f3a34d40a58d7e82a7014c190800701de2b348838ae281df001c0778052825f129c6a240ef959a440c57140a1908609440d08dc116ea15b420f8dc90965014e05080ef05c23a44029801f00a603bc0508dd3000e08940908371036103be0038ae3017a0844090805280cb116442a405380a602840a98dd3042a0b847488065153a41ac1118dc30eb6001c112900b036e01bc077815b08e20612032c053045202846e98223042a39f40a986eb044a0b847488007036e0b44267810709c21004103824f025e097c0328e97118d019600380a100a60b847488dd30402089480582d100ca01bc114875301df3eb4538819680cb01940ad8185038603ba097c32f025e0ca20e1cdaf0bda18bc31f81c31f0607ca0c2c92b174606144d542d1800e02840298dd3044a01941708e912016128c0ee81590199054e16880a100a6046c1708e911ba6088c0878207042a39f4107822902a6161c2c68f071ca1054e6e982e11d22001c8058677019a032c0ee82151bbe3e8c0a942d18142014c1708dd30446043c10a8e7d041e08a4168840f08ca1004149c58f0a6d08a611480a100a6001c6e98225036108a600380a100a60b847488dd30236402c06681dd1f8618b40658ae718a108667ae825881472e945e283a916a9014e0518053017a046c108c00715be2ac456d8ae5224e2af20f9cbc51db22e720e1c487178106de1ce800d094211bc43241278a7a14dc2a88eac819b0774066405380a6028e0038ae280a7014c16f80a105fe0b8c1728127014506a63c8835d1c35049e02982e30ae2217c05240a3824e0104417405381423a440038d4103ba014c4ab81c311a6028c558414b8e9e2a7c1d483ba81bb27b40bd40db93122e0404388fc8143001c050830105fa048408e814b1cfa079c06d80dd036e19240b8832f06d609a437840db829639f4050801f063a047417e810b08ca0004003830103ce048419084a30352036c4b88c4083cf391c114801e836f11c45fb41b197ee036e06d8bf10a3a2fb20a5c0a102420c0419080070296128c572818f1919052e00381499c8e2b8a097c3250b2214fa050c31d0642001c05081a9029207740a581b1036e04bc0f384a313ce056403241e782460c840ee801b043a0c74530866904d21dd4107838118560a7c12881e71fea0fec82941e79ca21e7c0ddc4c50e4506de10e83211f1e1f646e0856d00961d6c3dd41b1800e2b8c0a5c1490642077400d80a1043a001c72381310296128c03289bd1c1a234a0a5c13102460f441358a60825f10bc253812f12e234820a4c1b1014208740038131159904be006846f094e36b46d140cb83ba259c4738a5f01962c0a066c1c310a5032e58d8a9f010e40fa051cae70e61028618e80a3000e0c84065812f01420334032c065168104be0658321063a0c0400380a31c8e223c0038321094607740ac8052814322444068861111622143fe851d0141033657385de81970c74051800706420bf40d480cd03ba014c0dd81c315ce06dc5c9814b085e06a40ee81490196094447c84930f26378a066c123021e0c040668e7d110d033600380cd1b820e240978bf4819b0c740d483010146001c1908e4703ba033476580530376070c57381b71726079c0a5c971029626aa0f3c3011c8e10bc087812308ca001c18e83210352077417e81490196092c67d83808387203443087fd0e6621fa0ddc1dd15ca063c0db884080a7077402941b795ce316a066c32103ba001c1808e47063a06a417e80a3019a2b340138b93085e220413a8381019626ac495818591aa1cc2065c1dd030a10bc0a482c504a223e41f28009082206dc28e8b3b180a032c49241b790b22f5a0d8c00717e9063e56d851d15bd06167ba888a8293061428e8b3b029226920c2cb3502922682066c1dd019a2e8c4d5892b11aa021c66b40a5800e2b32051d00b0dee167c05180a504ae02bc00b824282b32b9c62c415395ce26a40a48ba312e2052e49580871989052657384de8203159c2c1853680a7))))) (q (q (q (ReplayFast.packedGroup 6 0x11a20c6c0391dae26fa091ce451bee3d2a01cc001025e00842fa88b5025e008479b8375001a36f40fb81230262083c01c89d5143e289c49a82cf03f100e6107836f0906149c01c87890b02390470e818d0d060a2420a865509a224da107c8a7115e224c45b82cf040f116c75141f783ee048c09780211e6e0de44e988b511560084507820703f2281a103c2c5059e3d2c4994123824607de0f9812e824704bc0fb802102460084452857d138619ec34184770b9e195444489c48247048c79b41ff916628fc49d8599145907e60e3845b0c4507de09789bb03e700842fa412f800204bc0f985291dae28020f9c12f000217d413d89d113f6280445481c70afa26fc342861b06a60a9c1628f4b126104be000812f1dae079e294827b20f228c445b89df0393071c0a4ce151c9e04e625e83310e3104be0008f3706de0de41ba800d0bea15f4342861b04f600e40e4814903ce07cc0e38353058a3d2c0978527144e0a9c49a412f825e0a9c09c41f3915a149c45541e7940e149c50f41c983ba0c8c3c48c508073277c4ea89d713a6229c29380391021070e3918f4a8383168c7c341b58a3e14a476f90131345040e26283ff020505260a48527138506c601081fe835f081448041a386ea3cda0cbc4750e8505260a489c0831f1384124418788fa12ea0bdc4e114ed056e27089e2815711e4055401b803607da0acc10d091d054e0008d068297000434540378a5600da053c413081d015e0538056829327744df412f825e280209cc93113ba24ca097c9dd141d048e1bc89c0823b0dd400640b786e63cea01ac1231f2204e401a812f072616e42bb81231c8e13dc2b68383023a19cc81380b6827300d409785b91c521b2c0b6869e816f2b2425683c1016d04be2dc8035025e42cc3fa839b21660e2433985770d261364350412f89fa00d409185b91c8e04bc82c878b04fd04be2bb82e70cd60e7a091ce47006a000400f8530823b009403e827e806b00d4087c0010ee100d62dc8577021e439478884d507360e2433985730622175c0d4827504d600d208dce850dae129a08bc4bd1ff9044e11c8cfa821f043c0008128821f16e4066810682170c7c6c44107863e31e2080c5370956165a07ec2750d2503ee00088b481a31a042d1867b0c3a034201cc0390b01037613687d681ab38647154047a1c2011c87b40d18cae43241f685411cd503367238004819716b4735827701863c2a05ec1a307ca003205dc59d085902de35686f0816702dc13e40a58a9216b2050d0e500a5017e1a382cc80bb0fcc062405984e60312029c5510a9e031201cc1c5059100d6769861b0391001e1fc87a7096e15b42c48f34800738b400240018006006c73e82e100020c742bc8241202e32840798215055a1934148836906ca1012000c001000615d400d82e11cfa15542678113022e00b426e80d1076605ea000c0030aea006c1708e7d006a1b0408e800700021bc410a81f9003d001e00d80030aea0b8473e80350d8215cc0858121000e166c24083651e0e00e474890cf21a2128c0db824d07cd00e601c801f003500e600d82e101a2000a01ac003006a001c00d8a370c5a016201ac0070c5a016400380030aea00d401c84a303ba27b4316801b09b615241d98f35008603340ac80ca8073006c1708e7d0006048c08787d4806b000c2ba801b05c2001c01a88cf1b9615cc26d8bf4806b001c001801b1cfa0b84091810f062e220413a8bf4803700e416f80350226001c05280530036000c67383cd00ba085475683691c4a2b8a02ec2df0006090410c901680a7000c23b8ecb056900d600d803905be000c12090170aea0c4c0da8007006900e60018575014a006c003805300ba2a442f1802d0056006426e847d0de20e9401c821d219e044c02f82b1094606dc68e83af047e154c1f4806d018901760298003014a006c0038039043a3a4417182e500ba045c571805f8a9210da02ec4a303ba389c31680411469014e090800715c6029409c8002806b017426d8ae28037001c00d80350072017c5714035800e00e410e803480370bf400d403595c6000c2ba85491dc63cb42578e37006a0eb201cc00700a6000a00dc003000e0284052800706420774001805300362b8c001857509b6152454c8f2d1c6e15cc37583ad008600e2050c24715c5014e0288ae2800702cc0018ca105c2014c08981ae80a702cc0018ca104460c7467382e10aee0cfc365820701f60c52001c0b3000e014c00180a106922fd2050c0b30006014c00f400380a6000c05982e1000e02ec0508321060608046098bc9183230747c18643090d02860038053014202ca05dc00700a602cc08d80a185c219dc02cc1dd111e2f6c53c887b01f9014e0598053022618b417081130242128c73e8007023a042c23280010179014e00180b305c2014c0508059043a155487b8e7101321d6a02cc05301660b8473e80bb0642133c08b8949060600ac02c8101049d016602980b31cfa02ec2678f4d0a820b8419083030402001c0018bf117ee2c944c98bed0a3a016205dc0070006014c05980a105c239f42518677119e27b405d80bd07f24444576826504e61abc2ce804b1bb502f66208a6b179e04cc43a40bb885e0edc09740a180a602cc17080070236056c050826d0a2e2202050c2e10246061c2f0827507f22202001c0b3044a) (q (ReplayFast.packedGroup 6 0xf2456f83db003e2fc410683cd134a0f446078c1b040a0f3c19882150f322db4024804b18bd0f3656f83db079a007a1edcadf18322fc41e9c1710d4d0f4660c8c1b180a2b7c59d8f7d09aa269416783d11c3616b41f6854107a62e7422d85630cda19d42fd861d0c36195c1a6836f066213ec6ef820105ea29021e9c3cd15bd0f4612f80011482306c56f8f7d134a2cec137c4d504de17fc17b426f8bde09ba1e7c2f31676269483a906082a716740a988688023004417a43cd800e2fc21e4c00114810f061538938877f275c51882cf126d0b5e16b8a3a877712341d143b98002271a1dbc01712f50ece35684f4875f047c2eb43ad9cd62e546ea40dd867e1b2c2e2814d02da0e6406e827504d2007a1ccc3991e223ada06ec6ad1f2a1a62023c4d51efa09b478880dd16d2011a1d5cf6f1b5d0e7e5a58e3c873b08041c0439b80fa020c2144381804236f21bdc04903de00041164309800e0fe4868830886ef39c42b78d4886e70e4478843718a2e1354244826d1f32056c354865f1ce21c5c6db907e86db081400089b8827f0f2c09f820a86d700544bc4369a10e3efa1b2ccdb076d0d8e1b1845708b226621b1c85712f90d6687f803486ab1f9c01a43499f022032190d06911210c76813802f0456185218bc56d1f2e175a18ac00907720d6c213431386de0804788430989aa3c441fc8126860711bc6cd430189aa4102080c54102020bfe26a8f3485fb1354188833b1e0619ca13ec57904f90b96388846e85c713840b684650db6025487b42b585d20ad2170c3f3084d07ee17482391b9e07ec7cf42d186ee0b4216fc0ab0fd50b5e523851d14810b4e1738e44808b01142d442d1801a3e942959116859b11e410842c985ce0cfc7224173856e05ca15ac213209d0ace26280c485630fe46ed8ef11232005c2d44291809208b213ed01701e61932089c2e70225096613580a684230e147a683f706d907d622486aa836b175c3d04153812e3e7201ec09f02a6026c13d8001007a14b4006851f081a06d419181f507f23bc484683dd07aa35fc6c283ef0b6a0d620fac153013e09ec000803d0a5a0034013821103ea0e2c13e82591e6507d6000803d0a520a4410080010afe19ec76e81f48523027c13d8001007a14a40a9809b21ee2b2a0dac09f04f6000401e852d001a04540a98529004e15fc33d85fb03ea40040da41f59d72283a0dac4ef04d607d4868837f071e06d20fac3f7022206d6082802e82a709ec273809f000200f40da84db03ea0c8c296800d0a52009c148838b04f215fc50d867b0bf6054c10082b100ba05a41a1910b00920fdc30b42b180020bd44e641538716136c0a9825d047601ac35583db021a0564155c3f7005d0a4600081f5064616520fac09f04f6000401e84e7036a07d413d8001007a139c02881b484fb02ac2d38249023e13bc13585d684b30f646ae4249821a1b6a01ec7f7013e045401e41f788ee0eac1fc811f0f4e39a40b784651e6a163c47040b58b1614e201ec497028e027c0c183bd00de00f405a82810136058432e40b584f6027c05a83f92216001c2c086810b4609ec2fa824906de376c228892f137636cc4e641f59dc6136c2a480d38222041412640b58bea3f6c502403d80de051c206809f007a0a0404d8067995e0354674403d84f6027c03380071a6e00f2003c171000d00f62c0867b1d2601bc1de827b013e00f42ba8d5d0e6a0acc6c483d91c7637ea01ec0b5007a250c80989b0816b289c7668990807b160433c86050d02168c2fa8f37184600f451189351426275438180b51cb636cc165843301a5019e13d84e703ee0fe488881f5024e07bc0338f851de107de2c081f70cf507d60378051105e09640fa90f8814f42ac053427988da37ea13bc477098a430a132c3f3088a109a128c5d706ad093e062859d1fa109367a6853904ea00ba02ec54d0a7214dc314805c82d70fe40b584b684933cc44e4423f80a6435a111c6830caa1a042d1867b0c3a390c3dc421984321a6210ac11f077d07fe766894c831b014c82f409f80023b5c0c6827b013e07fc10a8529144d085628b821483ff027c294818d04f607fc88583f9159507fe28f852915b9027e2fa82230afa063413d823f03fe027c513857d0d0a186c33c86470d02168c2068dbd040208944ea87030dfe24d470b8e5b1b660a9c19983350866035c0e385bf0c3e18ec30884670986151c6fa8a12848f0bbc36d409f8d06195434085a307f2442c12382ab00b30fe46ed8ef121821144070855f0a82027c886853b098a0162123c9df146228fc0e38f31033a13420ffc23f0afa1a1430d86810b46063413d88a7115a22dc1fc85172216224c0ff8db3033a3cc211fc27b031a22944e1857d0d06195479b836f138a26ec114cddb038e394a112c26d21ee0264049815b00fa197c35487170aae014c1f9853a844717d413d818d135e26dc4d68223125a145c4d84223859e228c7d889b2843b0b142d08f4a843309d43544215800a139c1fc910b0369084628f852917dd083e1028e7e83f3376c778846d209107de74989c303cf08144a7418d8002063476a8038831b079c69b8039800200d40c680391dae27f20c6c0011dae00d401c8a2b165215fc34186550e8628e2097ced713b100e6000812f004217d40c68039025e00844e888a913f6071c7d788b50262) (ReplayFast.packedGroup 6 0x13fc382870914620efc2948e171d463a94199833508aa117c86544479c0a22d2122c085085905e651884d30aea22d488585491baa111c22480cd0006412c28a83d51c7609140bc4449916a3b8412f89370892080401a8701143d112651889d71b5e411c2be44458a922df221cc5491e99064623b8ef1220606443d3421b9bb6038477840478436011a0f0c00103c110d65698021000217d44e244118002271476b8ad2879f0dd41c8c52d1e6d0dce5618841026629421b6c00507910d265f28117069207345924349800228a45fb8be50692264c1b68b8b0e8619445fa85fb05ea0804102837317d90db61a4899317ee0db42fd8613054e2c921b6c0011452264c17a8201040a43fc5f64349822e127c5e7800117ea2b341648a6b06460c86316906683f3014c29a419d86da251a08bc0010926127c0ce832110c221fc4488063022e07e41e78f770ca221042fd839106920bea1e7c841111e0f4c43a4391893e067408b84111efa223a190c49f071600040ce887507fa223a0fcc19d093e045c25e88751ee6210208bc19d093e21fc3fe839108ee045c25e8f5b02ce223c73483211d1a214a08bc391033a127c4488117110a1ff443f886b0d620f3c406888f03f2218419080bf1a823ddc61b8c330ca2194c26384c50f020f7c1ee861d0c9612640628c39183e30c420d8435018e14742d741f9871607e21e7c49f033a223c1c8819d093e045c4208891110a21fc28b813110c208047bb86510ca6196c7c181d9079d0e460ce849f10e9045e0ce849f10ea0e440ce849f088a19442fd811705f6080421c44458722067424f887f112211140008469097a3ddc4308687111d11161c8819d093e10e6788888e838339cc01a419d893e3b5c08bc00100c7018c411840d102220940ce881d088a204c7e584490d0a186c08b878906a5045e031882310222094206819d103a111408b8821102e204c7e5867b0c7a119c7458f10822f018c412819d103a0e5421c406380c6088c40e40639046209408b8817102a206c22d857f0cf61a0c31e8655090a0dbc00181c100c62042234c477096a01247f14223904a067645a88191046204423487ff0a52088c16788151e6e06747514469904611a4164880e88d300f4111881487fb3bc423b83f10f4d088e412852910221034234881f0446384c79888b510361a04100837908b6168c01c88171b6643243ff85411c62376408f83fd103111a641285291022206c22d8821101e3a8c0ec82cf0ffd088e7fc8824822f045c0c1847110260e4400181c1902a00d434d881b0af6088c34084670381045e40a803508d20e44001881b08b615ec40c868300921954092880f022e132a234c815006a204c29784590af61a042d1846888e33f2c34085a3102a1164297803508d315944088467859e08843ff444990263f2c34085a30892150445a82ff1031112607587ff0a5e396c4084445902a0e3421cce2d1169105613d8bf4835b429427b400b8016328a0d3c4d709f502fe43087c10ff902b606080ad017e06b40d38e9e86db0db453a4413853e0a5c04c8269005d1046716801e881f41046b28876881703ac1ed44058442011a1fdcdf3006908ae45a83fb07ee283c3c38e2c843713546a4821b0456439c200802e87fb12f4053430986121a1a1e8c0eb07a10fee1fd8a2714720fdc507857f0cf618f476c8a0107fa22d21fdca2713be28e41fb8a0f0afe19ec31e8ed914021a0c32a88b7090a0dbc518822911690fde1fb83fb00720804202840b1b7a28e2205c3f707f600e411083fb116e0fdc500893f010e00e48058c39080b0fdc1fd8039116e28c45008021013e28e4001839113e611bc22b8221127e3b94826440388ee399c2c6821487f7277c518857f0d06195408a8823039a133451384bd08ee399c4e643f78e261c5451889df0a120fec18280210b021a0c34286550c360fdc45b81c7208a39342688353034a0a8c21880d90b850fde1fb850887fb001c4e643fb84f600f41808a3887ef0fdc13d803d14720e541848a2687ef289c0a689cc87e3010c07a819102490fbe21c904485af3b7c16b429b812a0a6a0a1c2011ea504060008a07177604044c18bb7156a07645da81431766011c1008bb90517148c6fc4101961204045dd827b0002281c5dc82cf07de0a2c7eb8bb287df15042a48ea50a462ed2145c101177609ec2d6825f174e0bfc01a8201051504065dd8021156a0b9c5db8577067e00045038bb91d9a0b3c5d984d50ae62e9c0808ea482872ee45db8ab5174e41944c182c917760f4c04f413d827a050c80a84b485430a8463043e99abe369c2838d9c87cf35842828d9e85430a8438f40cb8f9e032a07cc129024a03e424a40338bb616c401943e18f9a37e21edc221006905be0b7847f0f4d0f46003801e84b30a7c14b809504b10f3610080cc863b3f243af41e19682291c4958fb5181503ae075873d00fe03d4110861481d7420c075876b04421f8c082831c81d743d484380eb0ed6102c1e68f01204e0c74375816f21560e942c680e903c203dc4468ee8879b421c075841f1f2103ae84680eb211a43441c6847287932cec56f83c9124a0f3460280011482306417b8fb50c020b142ea8da5010a3eda1e7c20100023db452043cd800229044d28b3b0792249417b85fb0c260f340e38c04879b2cec1538c1a8793))) (q (ReplayFast.packedGroup 6 0x7d453f83d315f507d613d809f1b9a2a041e98b0683d700044e941c3824215fc33c8605038609ec04f81eb14b20454425813306160cc42088215163907ae04f812104f6060c14b840312be027c13d84030cf2048408a8a571092027c859827b022a0c8c316826d0c0a070c090818303ea04cc680830b061a0cc415481eb087617a431385b71a22130419b4297813e070c09083211491070e090827b013e060c4ae8b1507a62a0a090c121013e09ec14b82b3080642cc0e18a67007a298c04f827b007a00b4136829b14d1070e0c189428243027c13d82970566100c0c182b1131a114c159809f05620a5c0908089013e05a4859827b05c60be422582010385114e158809f04f60a5c1598403216611742298bcc88bb060c4c6445384da3af40fa42b18566027c158827b052e100c01e857f0cf617ec09082f713f10ac604f827b052e0acc20190b3007a15fc342861b08a600b4136829b03b22fbc28f82b088a715fc33d85fb013e09ec14b82b30306100c09082f7126907d608f832d065e0cc41768def03e90a6e294845b0afa3a8c34182c50caa0a6c72c81f485670a5c04f82b308a6104408a835f0afe073434186550e862b02229c2b3052e027c0c184110afe1a0c34286550c361204390871d022a209c0e68e590e863854229845d0d1a0d4c260855c8903027c14b8321822a0c8c190835e856700f4551809f007a0a5c2408115064618b4525872f10610a5e14b82b3013e00f40c187a30a5209ec24083d316fe00042bf867b0c7a121427482f913f1120601e8dd6856714a428f82b31b9a2aea159cdcd04f6027c0c1898707a607645d5429784f6027c0c1800109023cdc1bc8101052e17d449983d314090a5e6de82011e6e0de413d809f129a2acc39f849704b30a5c14f825904ce023c26382b2892f0b141038aba8903000401e8481091b17d44df4481807a1604342861b03060ac47368972856309ec04f8d3704da3d2c87b81230fc60b1406f809505de363c0fc833120f9091612c8049014d03f608f820d02e203f432f832e83230dbc0c84183a02600040c185290665038e2af80e30995088e213842d012e0aaa0c1c2b10b0219ec0c186810b4617ac0008f3706de12044e189d5044627e401e85c50666097c6d9828d08a20912111c5810d0a186c00089dd140a0454111905b0665120600088b51e6e0dbc2c081830d02168c240848d0dea26ec4e8820d0c9227744e98477023e0434247c65f06ad123615885810d02168c0c18f3706de000445a84810d0a186c1158e171b660a9c198845b039a26fc37c8063041a12260888218890300040038ddb1376143c4e641838562160434186550d02168c00081830502027c4568f3707020dbc10088b500aa00e2158c001202602220c1c183013e00847668481040200e479b836f000202240108faf03060a042be88b50d021a0c2d1865500aa0ccc2cc89d480ab0154199856d00b20ac2240c1830702027a23fce030d6d11d6025902b06fa4402238c8f11606071c5c842e581360b94799426b8646077469c83e3013e1e6a016c02d09c609aa072c08101c909ae13580e488cf00bc32f8d728557020c15540e58a72374429e403f807e039403843e394a6246a1e5cb4118163edc49543af892a3c541d7425b87c6096a0bec17d195a3f8a1adcb7506b60f2a15cc5410a710a6614c82b904ad117e000833288ab336c04e4449864630f2223c52907910d461a887e51002071c402435186a21f7c44a44198a8a09ea05ac16d02b6119405a86a883eb045c0fa432380020c8a1e6c0210af90eee6f3867d05ea0f342be435f90820eec41c857f0cf618f41af8833094612141b7800319190f6e76a803486bf0eec41c800100c60efc4208ed506bd0eee420800107760efc83d857f0cf6196c1dd88351d0a0dbc41e8e051076330441f43bf822e129a1ddc8330afe19ec31e8ed9106200f41b0c0211fb50d7e7d48034808f4394023433586be0eea089c4e302250cce1158a4680d3152c03440fd810203f2165c3bd06c1006e288801a8177430405d41e98a4a36aa0dfc25f1b5d05e626a90e51a923df4352837121cd022645a841102f228b40ec808882f303c41998a3281e328c420880f113d602240bc8a2b037e27ec45a80890a2e287a0dfc45906ea148437e86610cb6150431a866d116a159413682c50a7636941f68085083105e60449083116903c60448a3301e228ac0bc8fb913f505e6044840d07b503c604484111466275c14087051ff2384c33d86810d061a14100865b0b46172c30d82cb01e227ec01c8edb0202045450a88b500c60b241368f4b13660c8c31682c502663eec75181bf1a02150c87181e881e3089445a4089946622d40448335145605e4516851f14623cc470983bf06de08047518a1f01e200e219ac8b502f228b419a8a31077e148c2be86810b4615842a082ff143d0cd604488af126e27ec01a900b010e30e40bc8a2d0667148c51842318a4607f62be867b0d0217ac2d181d39b5e08c472d40899462060c0bc8a2d126e1c1438485230afa1a0434285a30c3620840448a2b13ae10441658e5b1c2e36cc1538543066206f40cc80d7143e074c0b8898f042a03dc0a381fc8113208426a8a1f0822001c01a870b143e104410681710c9207c4024808882f305e4515844713ae00f44fd89b3126e) (q (ReplayFast.packedGroup 6 0x3cdc1b78b0700b22c3a0f5c28d16162c444ad8b131fae07aa146c289161a068c14d8b1285132c4c159800113a615041448b0b161e068c146803505fe2c1a039c0d9086201ca159cb1305122c2c159820106b22ba480e8b048567068c01080011bf2274a144c00113a62c440d18b131fae256c58782c91501068e589818b83160a24585418b83162ba40d18b1085130a2413d840515010a260f5827b057600f4585818b15d22c441598b0d0a4a13541448ea50a823cd4583428984f60aec01e8b0b03162ba458882b3161a14946fc82011e22256c2be86810b460a2416a846102010b5626a83a70abe150473585ad1d06107c3348cdd0a0e33b215dc18b15d22c441598b0d0a4a15f433d865b15f214845858001006a16844e942b396220acc585818b15d22c4c0d1c52f007a068c57c42b383d62c4c588818b15d214bc1f0418b96260acc588876104f60fec100800103161a7c113821713a637e42918b07161a0ae602882ef08110ace58981211615069e1c481a685633b2c08d4185830a00d2154c579067e09041cf429b863a0a6c01085a100690a6e0008445104208aa06bc1990866035c19c828f8b7601ca0ffcab703fe2702146c201051700846fc407380e616f2137c07305a909966bd83c31b0108761f1820786a2060c3cd412b9bd64212016c02d02562fda0f9cfdb1751076e4c08183175104c622e8bde82572b2c098812b03b63ee400641db825600045138beb03e600f2098c12b000204c407bcbeb01ee06fa098c12b001a3da45f9412b826204ac4c8818317d506fe51389911d9a2faa098c12b02620b245f9413182422faa095c03504020004065c2f9144d00b6065802d000a062c0064005819600b4002812b17be2b1c0988b8517d207645f38523043a081a098cac717d208940ec820105162f9a095c12b0009048e1648be0805b2d8c065800517ea2c940df8201159a420c5f6826d03b23d2c2e2822507920b1416c802d0a3a090c09886630cb6186c33681230ac215bc15c413183b20f2428e8225171609b43d98cc11db60dbc5d88349075e04c20dfc2f521062fb42ff864f1f060f240ec8acc83570d241c580ab1fb9032e00281ab16c62c9406581db17ea264c0df85ac83b72c940ed8bf509aa386c7168e8f0f9d076e4c981bf84be09bc5fa40cb93262c94065800517da081480490650bfe17ec1e485ef0c2636bc153825f17ca3b840e3801f121906ae76b800481972b340028a950196253c7eb8ac682fb391c5fa40cb959a0d64564821709aa38b4093838d019500160008a2913d200144ea817d059e24d40c58a21024200040df88b4831708841ac4005800200142948523031628845118fc90aea0eb20bec001116a0004514857d0cf617ac4f48ea31d4a15044ea81ab1442060c49a817d13f200f40dfc2c9138505f622d817c83570d6484185ad040206fc49a418b800200142918549144505f6000808882cb00d41cc86c3038104a60e684611e52364a07bc021007902fe15d80810356059204ec2f90665011e429804710e901ee1898ff6808f00041af8047013a01ec447409d808e02744428477077e342a023c88f008e0004251812906be05341918c74808f0d7c04e8885008e203426a80010d623c0c44882cf01ee197c05f831081ef083466d40bf86be0004031864907c63a5204ec00100c6027443080bf1ff6219a05fc88f017e100c1af40bf877e1ff404e887f0002018c447872b02fa27c47bc8fb701ee02fc738835e813b02741af83bf08ee139c3588e871d0a02ac656837d111d0276000888f06be01ee003812880f3280c45c8087128101de0ed844280eb0e5427e84f51c5a103c3b58469013901ce039867b0afe01ea039c00100ee09942f5807300ea01e436a828d0e2901de0c582650b9e01dc0398001011211fc1e987028317062c132ced700f5070e1f982650a6d062e00086ee80ef01ec039827b000a1ef42c0867b0b9e380c3d686cd029a1d32039c1c300e61cec15486d900f6008403b807500f23b343b6829b0cf6173c2f5818b051d0aa63b9873b059201ca14dc07b079a01ce0e1807b00ee01d403c80730db23dc43b683bb0ba217b4147873b0317080401a818b0d7a0f443b3407380f609ec039829b0eda0aa439d8371008e1d9a154cf7d0e750a6e03d827b013e1cec1e9876680f71de43f0829b0da601d403c807b0dce0a342f885d5055101ee3ed87b10fc201ec03a82b10ba618cc3ab85170f2a38fc3e142b18ef20a6c36982a99c061f0a14dc7b10eae0a6c0a6873685370a6c37387db0eae0f4c3d8429b8eae1ec4140801f060a01cc03b807b00f205c46248c45188e0ffc299862904ea0c8c0ea81051e1a10da14bce7104da0bbc196834303f1070e00086f28243070c0c1809f03ea00f414b894b024212f47b989748243060c01e8297024225a44bb83631bb10a5e04f81f5024200f413d84e72166085481e87bf1aaa0a6c14b800c85370a6c21186a521ed0a6e136843b0b1614ea14bc09f03ea047c04f812103ea00f4273827b2166085481e8d550f7e1a5423285370a822a8c80e8aab221609ea10ac47b08ee11e4016811f005d07d601e81f5020204845a38391001907d6090800d0b4a070c090803d168614b45bf846f1fc9070e1e7800d024304840e1803d030607d44ac8dcd12b507d601e827b013e) (ReplayFast.packedGroup 6 0x369416d821f00160ddc0418296801709b4007829d043e369416d807f0015003e03e808f012a0a5c005c16d02d207e2001c06503ea000c2bf867b0bf6000417b89c68007000c03281f504f61354872840b001e10341fc870102de3cd41848b691232049c334869f0a9e0dbc0f280cd094215ec33d86830c7a195424281010316013425b816b1d363a6405080c7012210a47df84510d76039c268800b019e0d2c0458d4e809b135479a83f9097a131c26580a108a20244214400f80ca000c205827b21ca135401a812708021e1485584bd006a080400082f901120ccc6ec845b137d000e001840b0099000e03281f5158e019413d84d50002003c05180af019a000c02882011d5a171c3c88e8f0cca030e17c81a2815f10442c086810b460194057818b175e00b48038980815f019413d84d5001e02bc27d80b386de3cea057c00104f608047568df9014a07ac199400f80ca09ec05180010aa202bc007804d0b5a09c4059404d80ca07d4563400f818638c41338eeb001e3ba479984ef009a3d82057c0c3015e0b54239406582a6060419f82c9029a037403283cd0d06195434085a30042028c000813101ee0b8c0164065879a1a0c32a86810b4619ec01080a3000204c40ed81bf005a3bcc03280e281bb054c2e282750c521b2c0b68e2905ce028c06e8035055a38b206ec4d50b8a09d4365816d05ce0984714833f0146000406e82ad038603140488d6d01de1224750418182a60f3433d818103fe03ac26a8245051a13ec1b78e78851b06040a981ff01d6000426a80210402049c1fc81ec848b2aec02c8101079a1a042d18021129a401c7b48a9283ff06041e686810b460084000836103fe2aec1468ab683ff00840ff418180020bfc100818105f226fa0c0c2c100020bfc100841102a6008405189dd061608041e686830caa1a042d180210002027422d8f770e8643247c380e3097a06f42a082c5068a0d1c2d68ead03de0a541228180861700846fc89c685ff0b040a980350002104417f87e3063a0964162830a863b008455289dd158d0c2e010848d079a1a042d180211f0e277456c42ff88220f3434085a300420bfc16ccaa915b20b647c342ff879a19ec32d802103063b6c4a542d992a62b641678a888583054c1e686810b4619ec2fd802100020404559873f1576270455082f51f0e0804162803504b207fa0a9c15308160b020a9c2c105b205340a98be9175a008442e415385820b642e282690c520534365816d05ce0984714833f079a1a0c32a86810b4619ec0108153001a0bfc5f9830381463bcc171810085ff0b0416c814d17d10b8e23080e285b32b5c16c83cd0d02168c010828d15c10b660108ad71e6e2ae41bc8aac8583007c160895503062b5a160c3cd003e0b0434085a300422b8454589551bf210d4803820106b20032160c0011395079e01081ed03ce270a012c52f0059004e012801321ca08b2118c48500b107b66fc89c283d7275451182311269079e0f38ac683a73a3c31086650a5e2f0a068c57d0cf61a042f585a31bf224cc0e98332814715dc051827b03ea07ac0f680d105c62ea2068c0a303d615fc33d85fb0aee03440fa81ed05ea080401c8ab70c922ea20f6c0a301a20f6c2bb80a304f607ac0c581010aea159c1718baf03da148c2978e8f169d07b62bf86830caa1a042d181ed09a236cc0e3898101d623ca0f6c4610059034605181eb0afe15dc08081f504f615d42b380011412282c199852301a227dc1718a0481a33f1406841eb9cda028a096c5fb0c7a12147e082f48147028c76481ea814704b405182e31791028e2ba83c9014604045c88c0b03da449c5ff41ed81460404604856709ea0dbc18e40a383d6028c76481eb0aea0f245e08bcb03da41944c441ed97922af406dc5670ad60b62051c2ff179238b42ba857705fe2e045e5845b0146391c10b82c10ace3e3c09683c907260c0c1eb83dd0382163c05380db03d90c0e723821705820c0c1ea8c63191a1414641430388b63222051c4a1014625ac18142ff85fe0c2c18ec4850c8a180c00881ea86170bfc24286410c6604b42b38f8f15c619245d08c1d135224a422d841c85ff0dbc0f5856709f2080473f412d979e2ec45f282ff0aea0f240168b8b08ae0ea4096852517ed0bfe5fa8bf717622f3c17f8bed0aea0f242b38e8f094225ac1854313805a264c592890d08c20b3c28d430b924600b217fc037005907ae2ba83c90002284419981eb1476449c50188b514520b8e2b385691e6a163c73441d183a212120f5c001066615d42b388b514221c6c04489cf05c6391c716869f1d1e085c113836f14061a7473c845b07da194451484cb097a07aa171ca1d079212844b5892313e90b6672285911c910a265ee898b20ca2f5a141c3490945070614483e8831b0704141839508a90306060818c85ab0ef401640ef8cd603ba15dc3cd0cf618f40108efd090a2ada159c52319190a261f385030a02356a0f5c1770761073e2508283094d068e044893b147e068c2bf867b0d0218f42d181cf141612141b78f11000608040fe89da839f28fc49d854513de14bc80389da8347208451f40599622016457c81a316260f3434085a3004207ac1448b0d020243242a08a81039e2c3a02cc1eb00b22c2c14488ee851b36f43868f3680b32c4c58881a3079a2a0434085a30042)))) (q (q (ReplayFast.packedGroup 6 0x14bc2fa40a597ca071c20282a7132502860268001115a236c45e89071216243413d8005077619bc2028899005a14bc803404d809a2fdc0268be5009a0cfc5fa82d3062502762a08562809b01341648bf30142027459040a18246013204ec02d079a1a0c32a846112121342026c02d067e001c1e686830caa0084000809d16462f8c48581bf038e1ddc26684d117e62e2425e8451009a3ef46ee82350b89027601683cd0d06195404e895f131a3f8444c409d805a15dc1e686830caa1a042d18021013a0b8c58e409d805a0f34342861b0d02168c01083051b66396c1538fb3200e10cc23182af03320ce43d5828e80bb24d40c18a20800b0004182809f000a04ba014c4e3005209d4176808b16d23fca002c305013e027402e80a1000202944588a17015e00141838062800b001c1de800107ee098c00240af813e285c27f800d062a0ea46c08da10646058c5948d42814b02742fa80a1800213fc76b82d680bb001c01c8201060a000404e809f014237e44fe83f700ba03c2050c20109fe0be416b409d860a09ec04e910b060a3574000809f1b620ef405088b105f2080401c83f90059028600081c91dae022204ec305013e00043ae409781b2072c26840958a4a14bc1e440918a0a0db202ac51d088d006604d83f506fe10aa00bc12b0111001e0878003000e000400c809100420f34164867b0d021a0c2d18655002e060c76b8089066624ec4998e7b1dea3cc4498802d06de015200bc091079a1a1430d80190592000c00b80011dae025c19940918006005c00380010122000c04f80950002005c00380190afe19ec2fd809d044a087c136820102b61aa419882f505ae2ca472689d8813b005c001809f000215fc342861b148a3b5c04f809796520f044ec40958002005c0018007013e3b5c16b833313fa017659481968033000c00b800100320172048c09f01122ff45c18bf880bb3b5c04f89c68033000c00b800100ba00e4100801880cb000401081ec80bb0f3434186550006005c1b0810100b22aec02e82bb06de08a4464405d802e2b1c02e802c802f000400b80651dae2702032c00109aa001c03280cd1f1e08040618523013901960598e2c802f005c13a80030146135467c8b69042e00e200bc00109aa028c8728007002e386c72381ad09ea3e84100836f02f2197c37887910afe19ec31e8231090a074c06840179c8e0804000800704da005c25082f9013a0acc0d14017a1ca135405183bd035a1b3c17786f10059001e0518007002e152473580651b623752034c2270309019605285490ef63d147e48eef03de0eb41c9860904420ae2026ce4d02723caa00bc007053609ea003c10f000e003400b8021079a19ec0268ef3030601744c382c91575017602c8101079a1a0c32a86810b4619ec010800308c20c0c268833f038e2322026c017079a1a0c32a8007001a39b400180010202016447b81c709a211845224017809a0004001809f000e005c006404d8002000c04f8089165205244ec4017948a14bc2c0867b0bf60bd410080390e0207ca003c003000e005c01ac57f0d061954000809f0072080404e82f901122ca407f40179c0a005a00cc3810615005e001800700720804000878c80270a2c45a40078002001c13d83cd0cf617ec00982e70551004e17b89ca800f0ef4380802c8007019413d80030026001c016806504f60ef400c8e47077a004c00b800300ca09ec01a843911da10e403484db1d76022c048805d08e60d0c119842c806b0ef400c806504f6000c00b808b0026003c01a804d002a04447868369044501360488ebb0116013401582ef04320afc1a082dd04ae09540ae8070812302446b68194809b3aec232824d0aa20132045c2ed155d013675d8465038602542398222806b0ef400c806504f6000c0098e47001e012c1d186710d8e0d741b5818f02f63d3404a824308e60b7421482cb04ae057412a40198026019413d80170006003c051800103e201241168019006a00ac0c783871f7e088a01ac0130006005c0f88065001e0004024822d04f6135475d80a321121e1200cc4d51d7606540489089018211cc01783870445004e00b80650006003c13d80a300020064100801303e200d426a8227009a022c01580970d2a06a4735825f005a150404e852f0b0219ec34085eb0b46331c57d8df91b5e24c204bc06504f638b401a408b8146019413d80030002003c00c8013002e07c401a84d5044e013432f857305aa39d2026c20d0cbe1bc201ac017000600640f88065001e0004148401980ca07d400080350afe19ec31e8ed7090e282200bc04d002e006411380348033005c00181710141005e0268019000605c4032800f014601241cc8017071e23b203fc32304b9005e13d8049012e005c08880410646022c03f8549105d022e74b8ee1105d01fe13d842b07e605a40b880b0809b000c0b4816d00fe019413d80a308ca022c026806504f601fc001816d02e2028c05087851c5a19ac19381a881430194057404d800605c4032827b009a0284057c0af005a07d41e240af80ca07d40168ba9016e2e12050c065000609ec03f816d08ca05a4051808b849a014c048808a812b024415582430852064c0738256811705b403f80b504ea0c9c077802e809b01fc0b68465006a13ec05a838704ea0c9434c400f84f6002e136800f053a) (q (ReplayFast.packedGroup 6 0x5413d8e8708ee098c1c58025005a10ac87487a9064600cc01d83e30e7a05c400c4033815a3822016c031002a09ec1e48e87022e00040168043026600cc16b82f70bf21814323830d01221272021c19d14f629d47a989b880670054018826304f62b8c00f826a805b0a2450e402588ee098c018800107160fc425c800907ea3d6c26380250086005413d83c91d9602f4036824f006604340178323046e00b2019c27b08ee00041f884b907ea3d6c021833d2092164c35c8ae28063098c1c5800107f9009623b8263084212e400083f0802f0e2c02184771d0e3b2c1d9805b01ea0f9421084b8802b00940108015093e042a00ac003009a005c00a805700b9005e00a8001009a336c1c590c100ae1ea47ee846d08d600c436d857700be005c209817f04963afa018c7a900ae0e2c215843f022e11ac23684510002013466d8fdd002a009486083cd0d0619540b98cab082212f43e280c911c5005600a8001009a336c1c590c10062013c021859f0bce16a407c83e50632409402d403187164304012802100ae01340ee83cd0d06172c0008483081a0ef43d4842b087e045c1ec806f0d3e049410e8031029e34fc66b80331a8501be1c58001009a336c02b8fdd002a0bac0798cab0aee131c18d823d01750056000804d19b6015c1c590c100de00543d48fdd08da11ac0dc8caa802b0004026838b00de005407c83b7004a167c81c85a907ca0c3c02d829b052101be0268001076e0e2c860869f024a0a440358a0d1c660c3a031c24104ad0136026800280af018c08a805680c700041c58062809f010c3394025800200941c5806f022a0ff4860804f04f20254566406f804a00041c5805700c70ff4001405b87160f6471c403b871634bc241840d077a1ea466883df07b200ec64c8d31006700cc02d405787164304037831f093e1b9408c8209092a015c11c82b5192e213c82485e10f520fcc16180bf0a71005e00083b700ba005c234827e802f01743d4846d0716005c13b85772182131c70f824f0e4608f41a2829917360c6a02ec38b1f2215dc860800107e2010c0498f5b0d6a0cf42638e1f04823d641a2824e804b0094571404d8aee0e2c13c90c11d0e11dc08f83a50632093c11e8345063615bc1748673213e0fd41ec815880330e2c13c90c101363ccc0d5846b08ee00641d28249080d00961c582e700ba01340128f3321a210fc0a68282804b00041c582e700ba3e4402680630aee0cfc18880251bc9018e66d838b1fba026414180f8809b0e2c24f8527009901761c5801f00ba127c29380ab00ae41247ee405d8002007c1f188b5183a26a46958b3e80af0e2c036846d07d5005e3d4842b07be10fa007c00f08de015c1008001001a0be419980170a5e322a007c00f060209ea02bc27b1c8e003e090800f162e003c52d8005000e015c08a884c80af051c19184a70ff1003e02b800d14da003c4a28b8f14e5003e02e800f1499017653688c1038e02c45394057800a0004003857f0cf617ec086811505ee050419184a7142e41bc03140498092052a01bcf770e86025c0cd826e805b162415040118006004486784d5006e00b485e81ad1c8e40a402b896d1b62357202bd0e50cbe102201bc4d5035a391c872876b07f225b481486af0dd6015a016c4d51d02442a008c00309aa06b471690e5070640a47c7869f1aba142c3758f2d1b2e143432f8dbe8007004401b800312290096120857905ce0e7a008c0fb000700dc00080a100062fac00881bf0a5a00b2008c00300220b245654011800602845f58121006d000e01b80a10002000c02e80010022002c4e14003806e02bc0128ecd005a0ef40088003014a02cc36e894f02420b9c08985770d9605b408f82508167000c3f1811f02420f3415a867b0bae196c72b903c815f00940508001144217d401b4025804a00da052c037004a08040578201006e028400080b5014a0f340598680816b00040508a21006e27e401683751b7102ce77c8a20814b00dc01e8df9144102860008037014a2c8c05089d4815f37e401b40a5806e00442058001005a000c0b28201014a14bc0fe8df912690296008803702ca080406540a1815e00b201bc03700222fd40058acc806f000451480a117da264c102803717162fdc01683750a5613c2050c0a1044205f2050cbf513262fdc59282cf006e2e2c0168459077a13545f2846f147a0684635409585ce0adc194832b04e605a4062404f88d60b8201bc011159a00dc4c9800b17e900de016801117ee2f942308b25000200dc51487b3059e02545f686df072a21dc80384fb009e19b204ac52b058e286201bc001006e011c0168a2917ee2c940948be4806f2ec401683bd00222fdc01b80eb05a22fb201bcbf7005a2ec404a803717d902565668011003e1ecc050858b0b120252050c4d501a502565668011003e1354016800117ca2fdc5928993059e11845d88a290e3202542b2812d0cd901360558134802300445658011150a013400888cb038e00b40588acc809b1044008c011009a1052008c001014201340088bf71dae08aa008c0010022275476b8b24802300b40088a67014a29aa058c4611cdd004601680b1002200145f68be50a56071c2308623058a0b3c4c981d91e96050c1e440b1800228a404480a58a5e15f40e384610d21004601680af014a184c2fd8010815f) (ReplayFast.packedGroup 6 0x646b28395206a000c517811a8033006401e8013002e001c02e8ad68033005c0524013804600e41008017000e000420880b500ca3b3c009857705f9005e011803d0502008401c8221002e00940158019107100ae00b8023004200e41108005007a2932012c023004200e4110803d002e00941098007050e2b1a00bc03d0046008401c8221000a005c714872c802f00c41368025000e008401180390442001410f8213000200f40da87a5005617140ec86a9009a005c46081b1005900c613d8023004200e41008001002500960038021004600e41008001001e00940498012804b001c01080230072088410f82130062009401e8021004600e41108ac68063008c010803904420252012c33b07420ac2010c007002a025c0108025044200c401e8023094e1e6c0ee8d448063009410f8213000e025c0108023002a0004018803f0bae013c173849302be01d436b404f800e025c012822104020f3433d85fb05ea00f41dc403f800e025c012822104020f3433d85fb000200f417d870e8063001c04b80250442084c01e82091c521d2a012c031000e025c00a87e3007e0e5c1c2867300ae15e41208025066a182c027831f0275013e0038015094e0096003809700ae09043f1803f072e0e143398023009e00c4010800100ce009413e81551eb20cc41b38063007a0b146c7890510990096003809700ae1f8c01f83850062005410480251449019e003809700ae1f8c01f8397070a008c027801500e2075c2274057800e00fc1cb8023009e025c010801500ae019c085807080cf001c00a83150502019c0038015012e0e5c010840d05020034011800106b63624661842503ba33bc06a81551209015e02b803e80cf001c04b8021002a00342068023028e0c7c1e3842500cd015e2498006807f1f8c011804f000e025c01f82b500d2026c00a831500ad026e0038015001a125410485690ae2433409f4069800e025c702803f8046013c0038015007e36c4213844108e500fe0038097002a008400680571d0a082c0858519007d015e00380970042005400684a7063e057c132403186aa001a011c069007a008c02b8007015e0e141cb80a70f92026c4cf8ad70d26084c018409b80d200f401182810d2d01b685580028047001c053800f0aee001c0488057000e1034053800f004207ec0118281013642cc16f84a7028e0c7c0af80668047001c053800f03f6015c057839700d200043db802300da02da011c05700d2001c053800f004200f4040802300fa1b841cd890f03260a1205bc1fb06ae0b9c24540af800e029c048903c80d3001c2078057800e029c00780af0aee015c205835521ca135403482170bae02b42b981270ce602ce200800280af000c0538007015e02cc02b903d0f7e42cc00782b5074a02dc72884c50b121c8c21b821f04b102de21183ff0d4a1c8c14f40b3800e029c00780af0166381401e83cd0d0218ac00680a508ee40f41b780b5171a2ff45fc81e917a102d61e686810b46008401e82d88167001c0538077001d02be0578003000e029c007803d029a2b5a057c00706aa000410080a70026003a056c2e70ae5029e01e8007015a1ebc0578ad7000e02b43d780af022a02d40598007015a047c15a80a70b12043421b40b5800e02b401e87af158e02be00180ad07a6053413d40ad815e02b40038115007a080a059c323007a04f461e835f157e04cc52640af815e001c058d0b301fa000a057c01f012a02b600080070a8a09ec1aa82010025029600081e680330f3434186550d02168c010803d086a2aa43a3801915b102861828021079a1a0434285a30c36396c6d982a71f660abc06b409f82ea0cb204ccd4904da12c204bc015001d025601e8ad68127001c164800e8033116c72c8018807b001c01e809188ee000a02bc47708f215b40728214807b048401e80910072015c0038095056a024c08f8003014e0e940dd8258812b00f404880390002000c0a685308127001c765800281230e740904077829a000a018c03103c501d60068cdb1d3a058418a8264806313bc13480311e6603b41724031870a00c201eced7007901ce01784650bae1a8c108406f87f2000a01ec001116a00f403783cd0cf6196c010800709d60644001406f80ae145c001406d82de000a02fc4b30005015e0c1800100ae04841e6867b0bf60bdc497405d9d9607dc881405780ae04841e680211dfa36f41b782010006053400180391de2086c824405782420f34342861b0d061954010830509ce060c02b801f040e227c40489630dc6265c1a78353127a396415181a50c1e01ca02dccdb002a11dc23a83fc80af015c08a800680af027c0108106809f1da401c404d813e001452d403380062ffc01980011476247c59a8ec91ef22f0423b82f700873c7c444403b88de00de22d8c5718e6058c644403395b6304c0008a3b0016268459a8003041a30540198f290c2500ce1678171054e0d340de83311e1a1e62018c3970d2500b619890f2804b124447640199eee43247c3843d054a00da00ac0150005005e002882a802b00541318031002e09ec00c802506460f8c3be402588ee3b2c08f810d0cce1c9200cc031002a09ec5714017871600647c8840f004a167c00b402587160064018840f1f223b2c000826300ea005413d90a300ee3a1c131801506460f8c01d40198062))) (q (q (ReplayFast.packedGroup 6 0x4404d84110002018c01e801b007e010c22d8d2b039a011c1678007001e007400284d5003e31ac0d08c72803f11bc082869e803b026c01e841108b600fc00080630072248402880548023000c00d8001003a008c199806500f2022400882cf013d00760348003001e006c017801d012e01c402d82cf003e023c17a401d803600bc0348003001e116c00e8067005a00c4002820520ca0eac05d825f1dc100c6167800f00a6080417a83ab0bfe097c2d1809d0b59007e1008009840a002200ec069003600bc22d8003001e00740278057019638d40308091006202ec02e800509aa151485e8f0308de007c01b804080630244012804f001e15d426d80ad0ae600c417685c9008e1e8401d401d803600bc0348003010e01ac0028205003a01340e28de8803b021c00782cf003a13b42f880550c6a3d3c20d404d800a08140438095009a116c0488f6d1a8218c40d78c33083a0124237836f022e028a035c069010e000c00d800f033e01ac04a845b186611bc3e58e2c80d7003c26a80030036067c0348087038e00bc6178c2908b60b3c0d081df0e8a31aa034c0030036000403a80928073026c1bc8035012200e200dc00f21060014067804301360004208803d003601a470280ba80d3018c02e91270069017622d809100723304034866107da195402f84bd1eed00e622d836f023a125408b8f211cb1006e00280cf0086006c0008411007a018c01c805d0a824324794866c80bb006c05d805d006a0244000806308223bdc100803d08b6001c718806b0a6e14ec02f80dd09c2099c33481b3019211340628723053e03840e0406b800e02cc36b862d01821122034ceed19810176893803c807300140678043082200f42a4857509b6442c71883ed007200d41bc869c80730004048857321120bc200dc411007a02d402a85490aea136c88586ed1aba365c11d83ed045e00e41bc80350122422400d40398072116c00384170d3a18c401a860701220c343d080c0809b015c7a38058809701bc21340418646077405f8d32805f010401780688083025402680730c6e0172017c0030079007e2bb87648023022406183328017000403240099c8e0012001c00b003e02bc00880d5011601ac001806f01b600240368083005e012c78680410e8a0754251825a80db18a488f400381aa000c06e858d026d01ae06980b301b90046005801f00223b8413a862922163b8c057807701aa01bc05980db06f602e4017806b1e1a37140ea807e805f0864017858d00d900460058011003d02be00580b1003d002e005800e80070354001408f8c4a0072046c00d1905014e723800e8043037c0108089038e018c073808f004602bc45a80e500de0ccc06b80d900be0b3c2b680d30a7a14dc15e827500a60514046802e811f008404481c701be008c04781890baa186407140e78112037c0118167116a0ccc16780e5011e01e422d809f813e31ac7b28c2c81cb01bc00140e3854e0cca06fc0cf00c500361d4800c800712dc00140dd8972000a06dc3ff000503660ba800281af05dc00140d582e2000a069c47d0005034627082cc819f003c04cc0990005030e22d808e813f27fc000802100f201940e386f71e1221c4669409984da02647a590f70fc6037c1e9809f047e014c1a081030189027e1a1809e8133036c06190f11a9202642008246818709b42b784e11a960cbc0bb86da80eb023c03a80c305ee17ec8318072819b000401040cb80ce071c02b40c9898a000a051c569092a028a019cda5001d0016002803280f3001403c4047800a011a063c0050795030e0028470818300141b940bf800a0f8a05ec00503c102ee00283c8817300140db40b7800a26d205ac005203d02be002871a814f00145ee40a5800a2b0a050c0051439026e0028a8e812f00145964095800a2d02049c00512fd023e0028a0280eb00145814073800a2e8a038c005122d01a6002892a80cf00144504065800a2782031c005139d0186002898880bb00144d5405b800a266a02bc00512cd013e00286e8809b00146054043800a2ac201fc00512ad00f60028ae4807300145284035800a2af2018c005128d00b600288e6805700144694025800a262a011c0051281008600288b88033001447e4017800a2f2a007c005167e001400088b5001e3b245e4400f800a30240028001116a003c4948bf508ee0bdc7bc804280270014571400f800a2b8c00180050fba05c400f800f0e7a3c340ca84ad08ce02e40478187098e163486280c4801f00140a68c1d17b605c40028001116a29e40a88ec917923d6c08a84c70b12011c279832301d2156a003c759000b004c00c8007072a40d46b28015002e008c0008005034e3c4408d818c800b004c0078577000a0cfc00c80070ede0b9c0118001044e42fc0798157024900660028013001e0b9c01180070072085c1138e29067e15dc2eb90bf0ae6135c32c400f800e106400740138032004c002803d000600940158b31000a004c00c8025007a0084608402b800a004c00c803d0006009400b899e804b001c765809705ce0054011800100b6044c084811900e500860038013012e0054006803d171e1ed40504019800e004c00c80968027008c01c80130033005c0038001000615dc0304013804600d2002c023000e00f4009800f04f615140028a4c8027008c0038013002a) (ReplayFast.packedGroup 4 0x24003801504a6004a000c009000e00540078253001e002c00080070006002400a8005017610bc1b280170142029c7a98aeb0402089401240178012001c00a800d1e71002e00780070016002400a8ebb0006076406880290dad002e0038009002e003c2b3806f0526002a00bc0090122001c0048017015632b4084800f0092123c040807d004e02a4142804e802f001c0018009002a003c75d8493021204641ab85e105da0aaa005c06f0122017a004c00908be002c00d80091ef200f405e80c7058a0214019400b8012117c007800b000a0bcc00480b71cfe005a005c009002e39fc004807b002d0026004801900160164007800700ae3fdc1b78011041e001200cc009001e026404d400980163b24005800f006a00641008007044a00240304019803a002c00d801905ea17ec309901b0201007601a800b001e0b1416780611e960764202820101763d4c002400b8036033400580010036037c0108023097a0b3c00e83ef0111007600081c70111006e001801b007a00740078051000e29f401f80bb20ca00147b483b5014a1284046401d800e00d40758005002601bc88590d101760dbc0e8401b80060004031401180de39ac26a853d057a13ec025842b1d5a000c022400780360004008803d00c600fc208809b1a56001c0e3802a800f)) (q (ReplayFast.packedGroup 1 0x600080030012001c6b2908b062e342c11081ce8007001c0008009072a004400740018012001c00a8003085e0c5405d8001014a003464240038002) (ReplayFast.packedGroup 0 0x240008015000d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24253 : (runProg 6 (evenMask 217) (s24253,get4 s24253 0) p24253).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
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
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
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
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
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
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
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
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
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
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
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
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [60] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 30] [60] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 46] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6199 := (m.poolC false [10, 30] [60] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6227 := (m.poolC false [10, 51] [60] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6279 := (m.poolC false [12, 43] [60] 0 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6315 := (m.poolC false [15, 30] [60] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 33] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6595 := (m.poolC false [30, 51] [60] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6667 := (m.poolC false [36, 51] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h46 h54 h61 h64 h74 h84 h107 h116 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u20 := (R u84 Z970 84)
  have u57 := Z2931
  have u121 := Z2932
  have u58 := (R u61 (R u57 Z2934 57) 61)
  have u59 := (R u61 (R u57 Z2938 57) 61)
  have u49 := (R u61 (R u57 Z2942 57) 61)
  have u41 := (R u61 (R u57 Z2943 57) 61)
  have u25 := (R u61 (R u57 Z2944 57) 61)
  have u125 := (R u61 Z3124 61)
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u94 := (R u128 (R u126 Z3203 126) 128)
  have u63 := (R u127 Z3211 127)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u120 := (R u128 (R u127 (R u126 Z3292 126) 127) 128)
  have u112 := (R u128 (R u127 (R u126 Z3293 126) 127) 128)
  have u96 := (R u128 (R u127 (R u126 Z3294 126) 127) 128)
  have u53 := (R u62 (R u61 (R u57 Z3129 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3130 57) 61) 62)
  have u29 := (R u62 (R u61 (R u57 Z3131 57) 61) 62)
  have good : Claims4 f s24253 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4771 u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z864,(R Z5370 u120 120),Z864,Z864⟩,⟨Z1914,(R (R Z5843 u53 53) u112 112),Z1914,Z1914⟩,Z3569⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4890 u53 53),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1076,(R (R Z5511 u29 29) u96 96),Z1076,Z1076⟩,⟨(R Z2131 u107 107),(R (R u61 Z6623 61) u116 116),(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3862⟩,⟨⟨(R u65 Z430 65),(R (R Z5025 u53 53) u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u74 Z1328 74),(R (R Z5605 u96 96) u120 120),(R u74 Z1328 74),(R u74 Z1328 74)⟩,⟨Z2619,(R Z7228 u28 28),Z2619,Z2619⟩,(R Z4282 u45 45)⟩,⟨⟨Z651,(R Z5269 u45 45),Z651,Z651⟩,⟨Z1740,(R Z5715 u124 124),Z1740,Z1740⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R Z7752 u28 28) u116 116),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩,(R Z4481 u45 45)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4795 u53 53),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z903 84),(R Z5391 u45 45),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1954,(R u61 Z5971 61),Z1954,Z1954⟩,Z3642⟩,⟨⟨Z296,(R Z4935 u124 124),Z296,Z296⟩,⟨(R u7 Z1135 7),(R Z5532 u29 29),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R (R Z2289 u107 107) u112 112) u124 124),(R Z6816 u116 116),(R (R (R Z2289 u107 107) u112 112) u124 124),(R (R (R Z2289 u107 107) u112 112) u124 124)⟩,Z4002⟩,⟨⟨(R u74 Z485 74),(R Z5047 u53 53),(R u74 Z485 74),(R u74 Z485 74)⟩,⟨(R u84 Z1434 84),(R (R (R Z5628 u45 45) u53 53) u96 96),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2669,(R (R Z7288 u44 44) u116 116),Z2669,Z2669⟩,(R Z4315 u29 29)⟩,⟨⟨(R u7 Z722 7),(R Z5301 u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1761,(R (R Z5748 u53 53) u124 124),Z1761,Z1761⟩,⟨Z3333,(R (R Z7828 u44 44) u116 116),Z3333,Z3333⟩,(R (R Z4594 u107 107) u112 112)⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R (R Z4824 u29 29) u124 124),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u84 Z952 84),(R Z5410 u124 124),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u71 Z2010 71),(R u61 (R Z6219 u44 44) 61),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3712⟩,⟨⟨(R u71 Z331 71),Z4960,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1174 71),(R (R (R Z5556 u29 29) u107 107) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2408,(R Z6876 u116 116),Z2408,Z2408⟩,Z4082⟩,⟨⟨(R Z543 u107 107),(R Z5206 u124 124),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R u127 Z1594 127),(R (R (R Z5650 u96 96) u120 120) u124 124),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2825,(R Z7470 u44 44),Z2825,Z2825⟩,(R (R Z4386 u29 29) u107 107)⟩,⟨⟨Z765,(R Z5330 u29 29),Z765,Z765⟩,⟨Z1821,(R Z5777 u124 124),Z1821,Z1821⟩,Z3410,(R (R Z4666 u112 112) u124 124)⟩⟩,⟨⟨⟨Z141,(R Z4857 u124 124),Z141,Z141⟩,⟨(R Z1044 u29 29),(R Z5452 u124 124),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z2047,(R u61 (R Z6411 u28 28) 61),Z2047,Z2047⟩,Z3782⟩,⟨⟨(R u71 Z364 71),(R Z4986 u96 96),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1268 121),(R (R (R Z5581 u29 29) u53 53) u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2550 121),(R Z6978 u44 44),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z4232⟩,⟨⟨(R u74 Z588 74),(R (R Z5240 u96 96) u112 112),(R u74 Z588 74),(R u74 Z588 74)⟩,⟨(R u65 Z1695 65),(R (R Z5684 u45 45) u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2900 u54 54) u64 64),Z7626,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,(R Z4432 u96 96)⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R (R Z5350 u96 96) u124 124),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R Z1865 u116 116),(R (R (R Z5819 u45 45) u53 53) u112 112),(R Z1865 u116 116),(R Z1865 u116 116)⟩,Z3501,(R (R Z4723 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4780 u53 53),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z884,Z5376,Z884,Z884⟩,⟨Z1922,(R (R (R Z5848 u53 53) u112 112) u124 124),Z1922,Z1922⟩,Z3579⟩,⟨⟨Z268,(R Z4895 u120 120),Z268,Z268⟩,⟨Z1088,(R (R Z5515 u29 29) u96 96),Z1088,Z1088⟩,⟨(R (R (R (R Z2161 u10 10) u41 41) u46 46) u58 58),(R u61 (R Z6675 u44 44) 61),(R (R (R (R Z2161 u10 10) u41 41) u46 46) u58 58),(R (R (R (R Z2161 u10 10) u41 41) u46 46) u58 58)⟩,Z3868⟩,⟨⟨(R u74 Z470 74),(R (R Z5032 u45 45) u53 53),(R u74 Z470 74),(R u74 Z470 74)⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R Z5610 u96 96) u112 112),(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z1363 u25 25) u28 28) u59 59)⟩,⟨(R (R Z2634 u49 49) u59 59),(R Z7249 u28 28),(R (R Z2634 u49 49) u59 59),(R (R Z2634 u49 49) u59 59)⟩,(R Z4287 u112 112)⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5275 u124 124),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1746,(R (R Z5729 u45 45) u120 120),Z1746,Z1746⟩,⟨(R u128 (R u127 Z3245 127) 128),(R (R (R Z7764 u28 28) u44 44) u116 116),(R u128 (R u127 Z3245 127) 128),(R u128 (R u127 Z3245 127) 128)⟩,Z4490⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4800 u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z908,(R (R Z5395 u45 45) u124 124),Z908,Z908⟩,⟨(R (R Z1974 u110 110) u118 118),(R u61 Z6043 61),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,Z3653⟩,⟨⟨(R u71 Z318 71),Z4941,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1143 7),(R Z5536 u29 29),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2294 u112 112) u124 124),(R Z6843 u28 28),(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,Z4026⟩,⟨⟨(R u74 Z489 74),(R (R Z5052 u53 53) u124 124),(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R (R Z5634 u53 53) u96 96) u112 112),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2677,(R Z7413 u28 28),Z2677,Z2677⟩,(R Z4338 u45 45)⟩,⟨⟨(R u71 Z736 71),(R (R Z5308 u53 53) u124 124),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1773,(R Z5762 u45 45),Z1773,Z1773⟩,⟨Z3351,(R (R Z7851 u44 44) u116 116),Z3351,Z3351⟩,(R (R Z4614 u107 107) u124 124)⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R (R Z4830 u45 45) u96 96),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u84 Z999 84),(R (R Z5418 u29 29) u96 96),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u71 Z2018 71),(R u61 Z6271 61),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3718⟩,⟨⟨(R u7 Z335 7),(R Z4969 u29 29),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1186,(R (R (R Z5562 u29 29) u45 45) u53 53),Z1186,Z1186⟩,⟨(R (R Z2449 u107 107) u112 112),Z6911,(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,(R Z4095 u112 112)⟩,⟨⟨Z551,(R Z5223 u29 29),Z551,Z551⟩,⟨(R Z1600 u96 96),Z5657,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u127 Z2862 127),(R Z7510 u116 116),(R u127 Z2862 127),(R u127 Z2862 127)⟩,(R Z4398 u29 29)⟩,⟨⟨Z775,(R Z5335 u29 29),Z775,Z775⟩,⟨Z1828,(R (R Z5784 u53 53) u124 124),Z1828,Z1828⟩,Z3433,(R Z4680 u53 53)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4873 u107 107) u120 120),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1054,(R (R Z5485 u45 45) u120 120),Z1054,Z1054⟩,⟨Z2053,(R u61 (R Z6495 u28 28) 61),Z2053,Z2053⟩,Z3823⟩,⟨⟨(R u71 Z368 71),(R Z4995 u112 112),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1276 121),(R Z5588 u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2576,(R (R Z6999 u28 28) u116 116),Z2576,Z2576⟩,(R Z4248 u124 124)⟩,⟨⟨Z628,Z5247,Z628,Z628⟩,⟨(R u65 Z1703 65),Z5693,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2956 121),(R (R Z7683 u44 44) u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4442 u96 96) u112 112)⟩,⟨⟨(R u1 Z817 1),(R Z5355 u45 45),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1869 u116 116),(R (R Z5824 u45 45) u53 53),(R Z1869 u116 116),(R Z1869 u116 116)⟩,Z3522,(R Z4738 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4786 u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z890 u20 20),(R Z5380 u124 124),(R Z890 u20 20),(R Z890 u20 20)⟩,⟨Z1928,(R (R Z5857 u53 53) u120 120),Z1928,Z1928⟩,Z3613⟩,⟨⟨Z288,(R (R Z4901 u120 120) u124 124),Z288,Z288⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5521 u29 29),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u74 Z2171 74),(R Z6727 u44 44),(R u74 Z2171 74),(R u74 Z2171 74)⟩,(R Z3939 u107 107)⟩,⟨⟨(R u74 Z477 74),(R Z5037 u112 112),(R u74 Z477 74),(R u74 Z477 74)⟩,⟨Z1388,(R (R Z5614 u96 96) u120 120),Z1388,Z1388⟩,⟨Z2659,(R Z7254 u28 28),Z2659,Z2659⟩,(R Z4300 u53 53)⟩,⟨⟨(R u74 Z683 74),(R (R Z5289 u45 45) u120 120),(R u74 Z683 74),(R u74 Z683 74)⟩,⟨Z1752,(R (R Z5736 u112 112) u124 124),Z1752,Z1752⟩,⟨(R u127 Z3255 127),(R Z7799 u44 44),(R u127 Z3255 127),(R u127 Z3255 127)⟩,(R Z4502 u120 120)⟩⟩,⟨⟨⟨Z35,(R Z4815 u29 29),Z35,Z35⟩,⟨Z935,(R (R Z5400 u112 112) u120 120),Z935,Z935⟩,⟨(R u7 Z1986 7),(R u61 Z6071 61),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3674⟩,⟨⟨(R u71 Z322 71),Z4946,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1158 71),(R (R Z5540 u29 29) u124 124),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2339,Z6856,Z2339,Z2339⟩,(R Z4044 u124 124)⟩,⟨⟨Z493,Z5197,Z493,Z493⟩,⟨Z1553,(R (R Z5639 u53 53) u96 96),Z1553,Z1553⟩,⟨Z2758,(R Z7446 u28 28),Z2758,Z2758⟩,(R Z4354 u53 53)⟩,⟨⟨(R u71 Z745 71),(R Z5319 u45 45),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1797,(R (R Z5766 u45 45) u124 124),Z1797,Z1797⟩,Z3359,(R (R Z4643 u45 45) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4835 u96 96) u120 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1013 84),(R (R Z5429 u29 29) u124 124),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z2030,(R u61 (R Z6311 u28 28) 61),Z2030,Z2030⟩,Z3759⟩,⟨⟨(R u7 Z340 7),(R (R Z4976 u29 29) u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1198,(R (R (R Z5568 u29 29) u53 53) u112 112),Z1198,Z1198⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z6936 u28 28),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,(R Z4114 u124 124)⟩,⟨⟨(R u74 Z573 74),(R (R Z5228 u29 29) u112 112),(R u74 Z573 74),(R u74 Z573 74)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5668 u53 53),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u127 Z2866 127),(R (R Z7562 u44 44) u116 116),(R u127 Z2866 127),(R u127 Z2866 127)⟩,(R (R Z4410 u29 29) u120 120)⟩,⟨⟨Z779,(R Z5341 u96 96),Z779,Z779⟩,⟨Z1837,(R (R Z5796 u107 107) u112 112),Z1837,Z1837⟩,Z3454,(R Z4698 u120 120)⟩⟩,⟨⟨⟨Z189,(R (R Z4879 u45 45) u53 53),Z189,Z189⟩,⟨Z1062,(R Z5495 u53 53),Z1062,Z1062⟩,⟨(R (R Z2080 u112 112) u120 120),(R u61 (R Z6543 u28 28) 61),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,Z3829⟩,⟨⟨(R (R (R Z410 u10 10) u25 25) u41 41),(R Z5010 u124 124),(R (R (R Z410 u10 10) u25 25) u41 41),(R (R (R Z410 u10 10) u25 25) u41 41)⟩,⟨Z1282,(R Z5593 u96 96),Z1282,Z1282⟩,⟨(R (R Z2586 u54 54) u58 58),Z7189,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,(R Z4262 u96 96)⟩,⟨⟨Z635,(R Z5256 u124 124),Z635,Z635⟩,⟨Z1718,(R Z5698 u53 53),Z1718,Z1718⟩,⟨(R u121 Z2963 121),(R Z7729 u44 44),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4454 u53 53) u96 96)⟩,⟨⟨(R u65 Z845 65),(R Z5359 u53 53),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1899,(R (R Z5830 u45 45) u124 124),Z1899,Z1899⟩,Z3533,(R Z4743 u45 45)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4791 u45 45),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z895,(R (R Z5386 u53 53) u107 107),Z895,Z895⟩,⟨(R Z1947 u54 54),(R (R Z5864 u53 53) u124 124),(R Z1947 u54 54),(R Z1947 u54 54)⟩,Z3618⟩,⟨⟨Z292,(R Z4929 u45 45),Z292,Z292⟩,⟨(R Z1125 u118 118),(R Z5526 u29 29),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R (R (R Z2210 u41 41) u44 44) u59 59),(R Z6783 u28 28),(R (R (R Z2210 u41 41) u44 44) u59 59),(R (R (R Z2210 u41 41) u44 44) u59 59)⟩,Z3982⟩,⟨⟨(R u74 Z481 74),Z5042,(R u74 Z481 74),(R u74 Z481 74)⟩,⟨Z1392,(R (R (R Z5622 u96 96) u107 107) u120 120),Z1392,Z1392⟩,⟨(R Z2663 u116 116),Z7267,(R Z2663 u116 116),(R Z2663 u116 116)⟩,(R Z4306 u124 124)⟩,⟨⟨(R u7 Z713 7),(R (R Z5295 u112 112) u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1757,(R Z5743 u53 53),Z1757,Z1757⟩,⟨Z3318,(R (R Z7813 u44 44) u116 116),Z3318,Z3318⟩,Z4566⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4820 u29 29),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z945 84),(R Z5405 u120 120),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u7 Z1995 7),(R (R u61 Z6095 61) u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3689⟩,⟨⟨(R u71 Z327 71),(R Z4950 u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1167 71),(R (R Z5547 u29 29) u53 53),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6864,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z4062⟩,⟨⟨Z515,Z5202,Z515,Z515⟩,⟨(R (R Z1579 u29 29) u63 63),(R (R Z5644 u96 96) u120 120),(R (R Z1579 u29 29) u63 63),(R (R Z1579 u29 29) u63 63)⟩,⟨(R (R Z2767 u118 118) u125 125),(R (R Z7451 u28 28) u116 116),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,(R (R Z4370 u29 29) u96 96)⟩,⟨⟨(R u71 Z751 71),(R Z5325 u124 124),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1816 u107 107),(R (R Z5771 u112 112) u120 120),(R Z1816 u107 107),(R Z1816 u107 107)⟩,Z3385,(R Z4654 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4847 u124 124),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R Z5436 u96 96) u112 112),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z2042,(R u61 (R Z6335 u44 44) 61),Z2042,Z2042⟩,Z3764⟩,⟨⟨(R u7 Z344 7),(R (R Z4982 u96 96) u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u84 Z1209 84),(R (R Z5574 u29 29) u120 120),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u121 Z2542 121),(R Z6955 u44 44),(R u121 Z2542 121),(R u121 Z2542 121)⟩,(R Z4203 u96 96)⟩,⟨⟨(R u74 Z583 74),(R Z5236 u96 96),(R u74 Z583 74),(R u74 Z583 74)⟩,⟨(R u1 Z1672 1),(R (R Z5680 u45 45) u112 112),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2885,(R Z7596 u28 28),Z2885,Z2885⟩,(R (R Z4416 u29 29) u124 124)⟩,⟨⟨(R Z805 u96 96),(R Z5346 u96 96),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨Z1849,(R (R (R Z5811 u53 53) u107 107) u120 120),Z1849,Z1849⟩,Z3488,(R (R Z4714 u53 53) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4884 u112 112),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1072,(R (R Z5504 u53 53) u124 124),Z1072,Z1072⟩,⟨(R u121 Z2117 121),(R (R u61 (R Z6563 u28 28) 61) u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3858⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R Z5017 u53 53),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨(R (R (R (R Z1312 u10 10) u25 25) u28 28) u58 58),(R Z5598 u96 96),(R (R (R (R Z1312 u10 10) u25 25) u28 28) u58 58),(R (R (R (R Z1312 u10 10) u25 25) u28 28) u58 58)⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z7211 u44 44),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z4272⟩,⟨⟨Z646,Z5262,Z646,Z646⟩,⟨Z1729,(R (R Z5703 u53 53) u124 124),Z1729,Z1729⟩,⟨(R u121 Z3059 121),(R (R Z7744 u28 28) u44 44),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R (R Z4463 u96 96) u124 124)⟩,⟨⟨(R u65 Z853 65),(R Z5365 u45 45),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1905,(R Z5838 u112 112),Z1905,Z1905⟩,Z3563,(R Z4747 u53 53)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4774,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z871,(R Z5371 u124 124),Z871,Z871⟩,⟨Z1919,(R (R Z5844 u112 112) u120 120),Z1919,Z1919⟩,Z3570⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4891 u120 120),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1077,(R (R (R Z5512 u29 29) u96 96) u107 107),Z1077,Z1077⟩,⟨Z2136,(R u61 (R Z6639 u44 44) 61),Z2136,Z2136⟩,Z3863⟩,⟨⟨(R u65 Z431 65),(R (R Z5026 u107 107) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1336 u94 94) u122 122),(R (R Z5606 u96 96) u124 124),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨Z2620,(R Z7238 u28 28),Z2620,Z2620⟩,(R Z4283 u45 45)⟩,⟨⟨Z652,(R Z5270 u112 112),Z652,Z652⟩,⟨Z1741,(R (R Z5721 u53 53) u107 107),Z1741,Z1741⟩,⟨(R u128 (R u127 Z3242 127) 128),(R Z7753 u28 28),(R u128 (R u127 Z3242 127) 128),(R u128 (R u127 Z3242 127) 128)⟩,(R Z4482 u45 45)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4796 u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z904 84),(R Z5392 u45 45),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1957,(R u61 (R Z5991 u28 28) 61),Z1957,Z1957⟩,Z3644⟩,⟨⟨Z297,Z4937,Z297,Z297⟩,⟨(R u7 Z1137 7),(R (R Z5533 u29 29) u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R (R Z2291 u107 107) u112 112) u124 124),(R Z6835 u44 44),(R (R (R Z2291 u107 107) u112 112) u124 124),(R (R (R Z2291 u107 107) u112 112) u124 124)⟩,Z4010⟩,⟨⟨(R u74 Z486 74),(R Z5048 u120 120),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R (R Z1443 u96 96) u124 124),(R (R (R Z5629 u45 45) u96 96) u120 120),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨Z2671,(R Z7292 u116 116),Z2671,Z2671⟩,Z4322⟩,⟨⟨(R u7 Z723 7),(R Z5304 u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1762,(R (R Z5750 u120 120) u124 124),Z1762,Z1762⟩,⟨Z3335,(R (R Z7844 u44 44) u116 116),Z3335,Z3335⟩,(R Z4598 u107 107)⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R Z4826 u96 96),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z969,(R (R Z5412 u53 53) u120 120),Z969,Z969⟩,⟨(R u71 Z2012 71),(R (R u61 Z6227 61) u116 116),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3713⟩,⟨⟨(R u71 Z332 71),(R Z4963 u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1175 71),(R (R (R Z5557 u29 29) u107 107) u124 124),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2425 u45 45) u63 63),(R (R Z6879 u44 44) u116 116),(R (R Z2425 u45 45) u63 63),(R (R Z2425 u45 45) u63 63)⟩,(R Z4086 u107 107)⟩,⟨⟨(R Z544 u107 107),(R Z5214 u45 45),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R u127 Z1595 127),Z5653,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2831,(R Z7472 u116 116),Z2831,Z2831⟩,(R (R Z4392 u29 29) u45 45)⟩,⟨⟨Z770,(R (R Z5332 u29 29) u45 45),Z770,Z770⟩,⟨Z1822,(R Z5780 u120 120),Z1822,Z1822⟩,Z3422,(R (R Z4667 u112 112) u124 124)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4861 u112 112),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1046 u53 53),(R Z5456 u45 45),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z2049,(R u61 (R Z6435 u44 44) 61),Z2049,Z2049⟩,Z3783⟩,⟨⟨(R u71 Z365 71),(R (R Z4987 u53 53) u96 96),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1270 121),(R (R (R Z5582 u29 29) u53 53) u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2551 121),(R Z6980 u116 116),(R u121 Z2551 121),(R u121 Z2551 121)⟩,(R Z4237 u53 53)⟩,⟨⟨Z591,(R (R Z5243 u53 53) u96 96),Z591,Z591⟩,⟨(R u65 Z1698 65),(R (R Z5685 u45 45) u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2902 u54 54) u64 64),(R (R Z7628 u44 44) u116 116),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,(R (R Z4434 u96 96) u107 107)⟩,⟨⟨(R (R Z810 u96 96) u112 112),Z5352,(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,⟨Z1866,(R (R (R Z5820 u45 45) u112 112) u120 120),Z1866,Z1866⟩,Z3505,(R (R Z4724 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4781 u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z885 u20 20),Z5377,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1923,(R (R (R Z5850 u112 112) u120 120) u124 124),Z1923,Z1923⟩,Z3609⟩,⟨⟨Z270,(R Z4896 u124 124),Z270,Z270⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R (R Z5517 u29 29) u53 53) u96 96),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R (R (R Z2162 u10 10) u44 44) u46 46) u58 58),(R (R u61 Z6683 61) u116 116),(R (R (R (R Z2162 u10 10) u44 44) u46 46) u58 58),(R (R (R (R Z2162 u10 10) u44 44) u46 46) u58 58)⟩,Z3875⟩,⟨⟨(R u74 Z472 74),(R (R Z5033 u45 45) u120 120),(R u74 Z472 74),(R u74 Z472 74)⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),(R Z5611 u96 96),(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩,⟨Z2651,(R Z7250 u28 28),Z2651,Z2651⟩,(R Z4288 u112 112)⟩,⟨⟨(R (R (R Z677 u10 10) u30 30) u46 46),(R (R Z5283 u107 107) u124 124),(R (R (R Z677 u10 10) u30 30) u46 46),(R (R (R Z677 u10 10) u30 30) u46 46)⟩,⟨Z1749,(R (R Z5730 u45 45) u124 124),Z1749,Z1749⟩,⟨(R u128 (R u127 Z3246 127) 128),(R (R Z7768 u28 28) u116 116),(R u128 (R u127 Z3246 127) 128),(R u128 (R u127 Z3246 127) 128)⟩,Z4494⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4807,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z909,(R Z5397 u112 112),Z909,Z909⟩,⟨(R (R Z1975 u110 110) u118 118),(R u61 Z6047 61),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,Z3656⟩,⟨⟨(R u71 Z319 71),Z4942,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1146 7),(R Z5537 u29 29),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2332,(R (R Z6844 u28 28) u44 44),Z2332,Z2332⟩,Z4030⟩,⟨⟨(R u74 Z490 74),(R (R Z5054 u120 120) u124 124),(R u74 Z490 74),(R u74 Z490 74)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R (R Z5635 u96 96) u112 112) u120 120),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2678,Z7437,Z2678,Z2678⟩,(R Z4342 u112 112)⟩,⟨⟨(R u71 Z739 71),(R (R Z5310 u120 120) u124 124),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1787,(R Z5763 u45 45),Z1787,Z1787⟩,Z3352,(R (R Z4621 u45 45) u112 112)⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R (R Z4831 u96 96) u112 112),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u84 Z1001 84),(R Z5420 u29 29),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u71 Z2019 71),(R u61 (R Z6279 u44 44) 61),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3719⟩,⟨⟨(R u7 Z337 7),(R (R Z4971 u29 29) u45 45),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1191,(R (R (R Z5563 u29 29) u45 45) u120 120),Z1191,Z1191⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6912,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,(R Z4106 u53 53)⟩,⟨⟨(R (R (R Z569 u10 10) u28 28) u44 44),(R Z5224 u29 29),(R (R (R Z569 u10 10) u28 28) u44 44),(R (R (R Z569 u10 10) u28 28) u44 44)⟩,⟨Z1614,(R Z5659 u53 53),Z1614,Z1614⟩,⟨Z2863,(R Z7518 u44 44),Z2863,Z2863⟩,(R Z4400 u29 29)⟩,⟨⟨Z776,(R (R Z5336 u29 29) u53 53),Z776,Z776⟩,⟨Z1830,(R (R Z5786 u120 120) u124 124),Z1830,Z1830⟩,Z3437,(R Z4682 u120 120)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z4874 u107 107) u124 124),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1056,(R (R Z5486 u45 45) u124 124),Z1056,Z1056⟩,⟨Z2057,(R u61 Z6515 61),Z2057,Z2057⟩,Z3825⟩,⟨⟨(R u71 Z369 71),(R Z4998 u53 53),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 Z1277 121),(R (R Z5589 u96 96) u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R Z2581 u49 49) u54 54) u58 58),(R Z7005 u44 44),(R (R (R Z2581 u49 49) u54 54) u58 58),(R (R (R Z2581 u49 49) u54 54) u58 58)⟩,Z4254⟩,⟨⟨Z629,Z5248,Z629,Z629⟩,⟨(R u65 Z1704 65),(R Z5694 u53 53),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2957 121),(R Z7701 u44 44),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4446 u96 96)⟩,⟨⟨(R u1 Z823 1),(R Z5356 u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1870 u116 116),(R (R Z5825 u45 45) u120 120),(R Z1870 u116 116),(R Z1870 u116 116)⟩,Z3528,Z4739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4787,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z891 84),(R (R Z5382 u45 45) u107 107),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1931,(R (R Z5858 u53 53) u124 124),Z1931,Z1931⟩,Z3615⟩,⟨⟨Z289,Z4921,Z289,Z289⟩,⟨Z1105,(R Z5522 u29 29),Z1105,Z1105⟩,⟨(R u74 Z2177 74),Z6749,(R u74 Z2177 74),(R u74 Z2177 74)⟩,(R Z3947 u112 112)⟩,⟨⟨(R u74 Z478 74),(R (R Z5038 u53 53) u112 112),(R u74 Z478 74),(R u74 Z478 74)⟩,⟨Z1389,(R (R Z5615 u96 96) u124 124),Z1389,Z1389⟩,⟨(R Z2660 u116 116),(R (R Z7255 u28 28) u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,(R Z4301 u120 120)⟩,⟨⟨(R u74 Z689 74),(R (R Z5290 u45 45) u124 124),(R u74 Z689 74),(R u74 Z689 74)⟩,⟨Z1754,Z5738,Z1754,Z1754⟩,⟨(R u127 Z3256 127),(R Z7801 u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩,(R Z4506 u124 124)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4816 u29 29),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z938 u20 20),(R (R Z5401 u112 112) u124 124),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u7 Z1987 7),(R u61 Z6083 61),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3675⟩,⟨⟨(R u71 Z324 71),Z4947,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1161 71),(R (R Z5543 u29 29) u45 45),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6858,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z4055⟩,⟨⟨Z503,Z5198,Z503,Z503⟩,⟨Z1558,(R (R Z5640 u96 96) u120 120),Z1558,Z1558⟩,⟨Z2761,(R Z7448 u28 28),Z2761,Z2761⟩,(R Z4358 u120 120)⟩,⟨⟨(R u71 Z746 71),(R Z5320 u112 112),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1813 u107 107),(R Z5768 u112 112),(R Z1813 u107 107),(R Z1813 u107 107)⟩,Z3375,(R (R Z4644 u45 45) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4836 u96 96) u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1017 84),(R Z5431 u96 96),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z2032,(R u61 Z6315 61),Z2032,Z2032⟩,Z3760⟩,⟨⟨(R u7 Z341 7),(R (R Z4977 u29 29) u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1202,(R (R (R Z5570 u29 29) u112 112) u124 124),Z1202,Z1202⟩,⟨(R u121 Z2535 121),Z6941,(R u121 Z2535 121),(R u121 Z2535 121)⟩,(R Z4115 u124 124)⟩,⟨⟨(R u74 Z574 74),(R Z5229 u29 29),(R u74 Z574 74),(R u74 Z574 74)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5669 u120 120),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u127 Z2868 127),(R Z7584 u44 44),(R u127 Z2868 127),(R u127 Z2868 127)⟩,(R (R Z4412 u29 29) u120 120)⟩,⟨⟨Z780,(R Z5342 u96 96),Z780,Z780⟩,⟨(R Z1839 u44 44),(R (R (R Z5800 u107 107) u112 112) u124 124),(R Z1839 u44 44),(R Z1839 u44 44)⟩,Z3455,(R Z4702 u124 124)⟩⟩,⟨⟨⟨Z194,(R (R Z4880 u45 45) u120 120),Z194,Z194⟩,⟨Z1064,(R Z5496 u120 120),Z1064,Z1064⟩,⟨(R (R Z2081 u112 112) u120 120),(R u61 (R Z6551 u28 28) 61),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,Z3830⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R Z5013 u45 45),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨Z1288,(R (R Z5594 u53 53) u96 96),Z1288,Z1288⟩,⟨Z2596,(R Z7192 u28 28),Z2596,Z2596⟩,(R Z4263 u96 96)⟩,⟨⟨Z637,Z5258,Z637,Z637⟩,⟨Z1723,(R Z5699 u120 120),Z1723,Z1723⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7734 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,(R (R Z4455 u53 53) u96 96)⟩,⟨⟨(R u65 Z847 65),(R Z5360 u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1900,(R (R (R Z5832 u45 45) u53 53) u120 120),Z1900,Z1900⟩,Z3534,(R Z4744 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4792 u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z897,(R (R Z5387 u107 107) u120 120),Z897,Z897⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z5866 u120 120) u124 124),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,Z3619⟩,⟨⟨Z293,(R Z4930 u112 112),Z293,Z293⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R Z5528 u29 29) u53 53),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R (R (R Z2212 u41 41) u44 44) u59 59),(R Z6789 u44 44),(R (R (R Z2212 u41 41) u44 44) u59 59),(R (R (R Z2212 u41 41) u44 44) u59 59)⟩,Z3985⟩,⟨⟨(R u74 Z482 74),(R Z5043 u53 53),(R u74 Z482 74),(R u74 Z482 74)⟩,⟨Z1393,(R (R (R Z5623 u96 96) u107 107) u124 124),Z1393,Z1393⟩,⟨(R Z2664 u116 116),(R Z7274 u44 44),(R Z2664 u116 116),(R Z2664 u116 116)⟩,(R Z4308 u124 124)⟩,⟨⟨(R u7 Z714 7),(R (R Z5296 u112 112) u124 124),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1758,(R Z5744 u120 120),Z1758,Z1758⟩,⟨Z3319,(R Z7823 u44 44),Z3319,Z3319⟩,Z4570⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4821 u29 29),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z947 84),(R Z5406 u124 124),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u7 Z1996 7),(R u61 Z6175 61),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3696⟩,⟨⟨(R u71 Z328 71),(R Z4953 u96 96),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1169 71),(R (R Z5548 u29 29) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2347 u125 125),(R Z6865 u44 44),(R Z2347 u125 125),(R Z2347 u125 125)⟩,(R Z4070 u96 96)⟩,⟨⟨Z522,Z5203,Z522,Z522⟩,⟨Z1590,(R (R Z5645 u96 96) u124 124),Z1590,Z1590⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7457 u44 44),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,(R (R Z4371 u29 29) u96 96)⟩,⟨⟨Z754,(R (R Z5327 u29 29) u96 96),Z754,Z754⟩,⟨(R Z1817 u107 107),(R (R Z5772 u112 112) u124 124),(R Z1817 u107 107),(R Z1817 u107 107)⟩,Z3386,(R (R Z4658 u53 53) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4852 u112 112),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5437 u96 96),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z2044,(R (R u61 Z6343 61) u116 116),Z2044,Z2044⟩,Z3776⟩,⟨⟨(R u71 Z361 71),(R (R Z4983 u45 45) u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1220 84),(R (R Z5575 u29 29) u124 124),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u121 Z2544 121),(R Z6957 u116 116),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z4206⟩,⟨⟨(R u74 Z585 74),(R Z5237 u96 96),(R u74 Z585 74),(R u74 Z585 74)⟩,⟨(R u65 Z1689 65),(R Z5681 u45 45),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2888,Z7613,Z2888,Z2888⟩,(R Z4422 u96 96)⟩,⟨⟨(R Z806 u112 112),(R Z5347 u96 96),(R Z806 u112 112),(R Z806 u112 112)⟩,⟨Z1853,(R (R (R Z5812 u53 53) u107 107) u124 124),Z1853,Z1853⟩,Z3489,(R (R Z4715 u53 53) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4885 u53 53) u112 112),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1073,(R (R Z5506 u120 120) u124 124),Z1073,Z1073⟩,⟨(R u121 Z2119 121),(R u61 (R Z6587 u44 44) 61),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3859⟩,⟨⟨(R u65 Z424 65),(R Z5018 u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58),(R (R Z5600 u45 45) u96 96),(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58),(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58)⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z7217 u28 28),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z4274⟩,⟨⟨Z647,Z5263,Z647,Z647⟩,⟨Z1732,(R (R Z5705 u120 120) u124 124),Z1732,Z1732⟩,⟨(R (R (R (R Z3092 u44 44) u58 58) u59 59) u64 64),(R (R Z7746 u28 28) u116 116),(R (R (R (R Z3092 u44 44) u58 58) u59 59) u64 64),(R (R (R (R Z3092 u44 44) u58 58) u59 59) u64 64)⟩,(R (R Z4464 u96 96) u124 124)⟩,⟨⟨(R u65 Z854 65),(R Z5366 u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1908,(R (R Z5839 u53 53) u112 112),Z1908,Z1908⟩,Z3564,(R Z4748 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4777 u112 112),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z882,(R Z5374 u45 45),Z882,Z882⟩,⟨Z1920,(R (R Z5845 u112 112) u124 124),Z1920,Z1920⟩,Z3572⟩,⟨⟨Z247,(R Z4892 u124 124),Z247,Z247⟩,⟨Z1079,(R (R (R Z5513 u29 29) u45 45) u96 96),Z1079,Z1079⟩,⟨(R (R (R (R Z2157 u41 41) u44 44) u46 46) u58 58),(R (R u61 Z6647 61) u116 116),(R (R (R (R Z2157 u41 41) u44 44) u46 46) u58 58),(R (R (R (R Z2157 u41 41) u44 44) u46 46) u58 58)⟩,Z3864⟩,⟨⟨(R u74 Z467 74),(R (R Z5027 u107 107) u124 124),(R u74 Z467 74),(R u74 Z467 74)⟩,⟨Z1341,(R (R Z5608 u96 96) u107 107),Z1341,Z1341⟩,⟨Z2623,(R Z7244 u44 44),Z2623,Z2623⟩,(R Z4285 u112 112)⟩,⟨⟨Z654,(R Z5273 u53 53),Z654,Z654⟩,⟨Z1743,(R Z5726 u45 45),Z1743,Z1743⟩,⟨(R u128 (R u127 Z3243 127) 128),(R (R Z7755 u28 28) u44 44),(R u128 (R u127 Z3243 127) 128),(R u128 (R u127 Z3243 127) 128)⟩,(R Z4483 u45 45)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4797 u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z905 84),(R (R Z5393 u45 45) u53 53),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1963,(R u61 Z5995 61),Z1963,Z1963⟩,Z3645⟩,⟨⟨Z298,(R Z4938 u29 29),Z298,Z298⟩,⟨(R u7 Z1139 7),(R (R Z5534 u29 29) u45 45),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2292 u107 107) u124 124),(R Z6840 u28 28),(R (R Z2292 u107 107) u124 124),(R (R Z2292 u107 107) u124 124)⟩,(R Z4014 u107 107)⟩,⟨⟨(R u74 Z487 74),(R Z5049 u124 124),(R u74 Z487 74),(R u74 Z487 74)⟩,⟨Z1487,(R (R (R Z5630 u45 45) u96 96) u124 124),Z1487,Z1487⟩,⟨Z2672,(R (R Z7393 u44 44) u116 116),Z2672,Z2672⟩,Z4326⟩,⟨⟨(R u7 Z725 7),(R Z5305 u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1763,(R (R Z5759 u107 107) u124 124),Z1763,Z1763⟩,⟨Z3337,(R Z7845 u44 44),Z3337,Z3337⟩,(R Z4602 u107 107)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4827 u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z997 84),(R (R Z5413 u53 53) u124 124),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u71 Z2013 71),(R u61 Z6247 61),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3715⟩,⟨⟨(R u71 Z333 71),(R (R Z4966 u29 29) u96 96),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1182,(R (R (R Z5559 u29 29) u45 45) u112 112),Z1182,Z1182⟩,⟨(R u127 Z2441 127),Z6902,(R u127 Z2441 127),(R u127 Z2441 127)⟩,(R Z4093 u112 112)⟩,⟨⟨(R Z545 u107 107),Z5216,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u127 Z1597 127),(R Z5655 u45 45),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2832,(R (R Z7484 u44 44) u116 116),Z2832,Z2832⟩,(R (R Z4394 u29 29) u112 112)⟩,⟨⟨Z771,(R (R Z5333 u29 29) u112 112),Z771,Z771⟩,⟨Z1824,(R Z5781 u124 124),Z1824,Z1824⟩,Z3425,Z4674⟩⟩,⟨⟨⟨Z163,(R Z4865 u120 120),Z163,Z163⟩,⟨Z1051,(R Z5470 u120 120),Z1051,Z1051⟩,⟨Z2050,(R (R u61 Z6443 61) u116 116),Z2050,Z2050⟩,Z3789⟩,⟨⟨(R u71 Z366 71),(R (R Z4988 u96 96) u120 120),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1271 121),(R (R (R Z5584 u29 29) u120 120) u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2556,(R Z6988 u44 44),Z2556,Z2556⟩,(R Z4246 u124 124)⟩,⟨⟨Z597,(R (R Z5244 u96 96) u120 120),Z597,Z597⟩,⟨(R u65 Z1700 65),(R (R Z5689 u53 53) u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z7639 u44 44),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩,(R (R Z4438 u45 45) u96 96)⟩,⟨⟨Z811,Z5353,Z811,Z811⟩,⟨(R Z1867 u116 116),(R (R (R Z5821 u45 45) u112 112) u124 124),(R Z1867 u116 116),(R Z1867 u116 116)⟩,Z3517,Z4734⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4782 u124 124),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z886 u20 20),(R Z5378 u53 53),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1924,(R Z5854 u120 120),Z1924,Z1924⟩,Z3610⟩,⟨⟨Z286,(R (R Z4898 u53 53) u120 120),Z286,Z286⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R (R Z5518 u29 29) u96 96) u120 120),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2164,(R (R u61 (R Z6695 u44 44) 61) u116 116),Z2164,Z2164⟩,Z3881⟩,⟨⟨(R u74 Z473 74),(R (R Z5034 u45 45) u124 124),(R u74 Z473 74),(R u74 Z473 74)⟩,⟨(R (R (R Z1365 u25 25) u28 28) u59 59),(R Z5612 u96 96),(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R (R Z1365 u25 25) u28 28) u59 59)⟩,⟨Z2655,(R Z7252 u28 28),Z2655,Z2655⟩,Z4290⟩,⟨⟨(R (R (R Z678 u10 10) u30 30) u46 46),(R (R Z5285 u45 45) u112 112),(R (R (R Z678 u10 10) u30 30) u46 46),(R (R (R Z678 u10 10) u30 30) u46 46)⟩,⟨Z1750,(R Z5732 u112 112),Z1750,Z1750⟩,⟨(R u128 (R u127 Z3247 127) 128),(R Z7778 u44 44),(R u128 (R u127 Z3247 127) 128),(R u128 (R u127 Z3247 127) 128)⟩,(R Z4498 u53 53)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4813 u29 29) u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z915,(R Z5398 u112 112),Z915,Z915⟩,⟨(R (R Z1976 u110 110) u118 118),(R u61 Z6059 61),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,Z3663⟩,⟨⟨(R u71 Z320 71),(R Z4944 u45 45),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1148 7),(R (R Z5538 u29 29) u53 53),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2334,(R Z6845 u28 28),Z2334,Z2334⟩,(R Z4038 u120 120)⟩,⟨⟨(R u74 Z491 74),Z5193,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R (R Z5636 u96 96) u112 112) u124 124),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2680,(R Z7440 u44 44),Z2680,Z2680⟩,Z4348⟩,⟨⟨(R u71 Z740 71),(R Z5313 u29 29),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1788,(R (R Z5764 u45 45) u53 53),Z1788,Z1788⟩,Z3353,(R (R Z4635 u45 45) u53 53)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4832 u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1004 84),(R Z5425 u29 29),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u71 Z2021 71),(R u61 Z6299 61),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3756⟩,⟨⟨(R u7 Z338 7),(R (R Z4972 u29 29) u112 112),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1196,(R (R (R Z5564 u29 29) u45 45) u124 124),Z1196,Z1196⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z6913 u44 44),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,(R Z4107 u53 53)⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z5225 u29 29),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5661 u124 124),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2864,(R Z7520 u116 116),Z2864,Z2864⟩,(R (R Z4407 u29 29) u53 53)⟩,⟨⟨Z777,(R (R Z5337 u29 29) u120 120),Z777,Z777⟩,⟨Z1831,(R (R (R Z5789 u45 45) u107 107) u112 112),Z1831,Z1831⟩,Z3439,(R Z4686 u124 124)⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R Z4876 u45 45) u112 112),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1058,(R Z5488 u112 112),Z1058,Z1058⟩,⟨Z2069,(R (R u61 Z6527 61) u116 116),Z2069,Z2069⟩,Z3827⟩,⟨⟨(R u71 Z370 71),(R Z5000 u124 124),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1279 121),(R (R Z5590 u45 45) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R Z2582 u49 49) u54 54) u58 58),Z7017,(R (R (R Z2582 u49 49) u54 54) u58 58),(R (R (R Z2582 u49 49) u54 54) u58 58)⟩,(R Z4258 u29 29)⟩,⟨⟨Z631,(R Z5250 u45 45),Z631,Z631⟩,⟨Z1706,(R Z5695 u120 120),Z1706,Z1706⟩,⟨(R u121 Z2961 121),Z7713,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4447 u96 96)⟩,⟨⟨(R u65 Z840 65),Z5357,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1871,(R (R Z5826 u45 45) u124 124),Z1871,Z1871⟩,Z3530,Z4740⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4788,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z892 84),(R (R Z5383 u107 107) u112 112),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1937,(R (R Z5860 u120 120) u124 124),Z1937,Z1937⟩,Z3616⟩,⟨⟨Z290,(R Z4924 u96 96),Z290,Z290⟩,⟨Z1108,(R (R Z5524 u29 29) u45 45),Z1108,Z1108⟩,⟨(R (R Z2183 u110 110) u122 122),(R Z6754 u28 28),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,(R Z3967 u124 124)⟩,⟨⟨(R u74 Z479 74),(R (R Z5039 u112 112) u120 120),(R u74 Z479 74),(R u74 Z479 74)⟩,⟨Z1390,(R (R (R Z5617 u45 45) u96 96) u107 107),Z1390,Z1390⟩,⟨(R Z2661 u116 116),(R Z7256 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩,(R Z4303 u120 120)⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z5292 u112 112),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1755,(R Z5740 u120 120),Z1755,Z1755⟩,⟨(R u127 Z3257 127),(R Z7808 u44 44),(R u127 Z3257 127),(R u127 Z3257 127)⟩,(R Z4547 u124 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4818 u29 29) u45 45),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z940 u20 20),Z5403,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u7 Z1990 7),(R u61 (R Z6087 u44 44) 61),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3677⟩,⟨⟨(R u71 Z325 71),(R Z4948 u53 53),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1163 71),(R (R Z5544 u29 29) u112 112),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z6859 u44 44),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z4058⟩,⟨⟨Z512,(R Z5200 u45 45),Z512,Z512⟩,⟨Z1559,(R (R Z5641 u96 96) u124 124),Z1559,Z1559⟩,⟨Z2764,(R (R Z7449 u28 28) u44 44),Z2764,Z2764⟩,(R Z4362 u124 124)⟩,⟨⟨(R u71 Z748 71),(R Z5323 u53 53),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1814,(R Z5769 u112 112),Z1814,Z1814⟩,Z3382,(R Z4649 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4842 u112 112),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5432 u96 96),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z2033,(R u61 Z6323 61),Z2033,Z2033⟩,Z3762⟩,⟨⟨(R u7 Z342 7),(R Z4979 u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1203 u20 20),(R Z5572 u29 29),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u121 Z2538 121),(R Z6942 u44 44),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z4191⟩,⟨⟨(R u74 Z575 74),(R (R Z5231 u29 29) u53 53),(R u74 Z575 74),(R u74 Z575 74)⟩,⟨Z1659,(R Z5670 u124 124),Z1659,Z1659⟩,⟨(R Z2874 u120 120),(R Z7590 u28 28),(R Z2874 u120 120),(R Z2874 u120 120)⟩,(R (R Z4414 u29 29) u124 124)⟩,⟨⟨Z785,(R (R Z5344 u45 45) u96 96),Z785,Z785⟩,⟨Z1845,(R (R Z5803 u53 53) u107 107),Z1845,Z1845⟩,Z3456,(R (R Z4710 u53 53) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4881 u45 45) u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1067,(R Z5497 u124 124),Z1067,Z1067⟩,⟨(R (R Z2082 u112 112) u120 120),(R u61 (R (R Z6555 u28 28) u44 44) 61),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,Z3832⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R Z5014 u112 112),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R (R Z5595 u96 96) u120 120),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58)⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),Z7195,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,(R Z4264 u96 96)⟩,⟨⟨Z641,(R Z5260 u45 45),Z641,Z641⟩,⟨Z1724,(R Z5700 u124 124),Z1724,Z1724⟩,⟨(R u127 (R u121 Z3055 121) 127),(R (R Z7737 u28 28) u44 44),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩,(R (R Z4458 u96 96) u120 120)⟩,⟨⟨(R u65 Z849 65),(R Z5361 u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1902,(R (R (R Z5833 u45 45) u53 53) u124 124),Z1902,Z1902⟩,Z3545,Z4745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4793,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z901 84),(R (R Z5388 u107 107) u124 124),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R (R Z5869 u53 53) u120 120) u124 124),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,Z3620⟩,⟨⟨Z294,Z4931,Z294,Z294⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R Z5529 u29 29) u120 120),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R (R (R Z2213 u41 41) u44 44) u59 59),(R Z6802 u44 44),(R (R (R Z2213 u41 41) u44 44) u59 59),(R (R (R Z2213 u41 41) u44 44) u59 59)⟩,Z3986⟩,⟨⟨(R u74 Z483 74),(R Z5044 u120 120),(R u74 Z483 74),(R u74 Z483 74)⟩,⟨(R u84 Z1422 84),(R (R (R Z5625 u45 45) u96 96) u112 112),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2667,Z7278,Z2667,Z2667⟩,(R Z4313 u29 29)⟩,⟨⟨(R u7 Z716 7),Z5298,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1759,(R Z5745 u124 124),Z1759,Z1759⟩,⟨Z3321,(R Z7825 u116 116),Z3321,Z3321⟩,(R Z4578 u120 120)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4822 u29 29) u53 53),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z948 84),(R Z5408 u53 53),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u7 Z1997 7),(R u61 (R Z6195 u28 28) 61),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3708⟩,⟨⟨(R u71 Z329 71),(R Z4958 u45 45),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1171 71),(R (R Z5549 u29 29) u124 124),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2401,(R Z6867 u116 116),Z2401,Z2401⟩,(R Z4071 u96 96)⟩,⟨⟨Z540,(R Z5204 u53 53),Z540,Z540⟩,⟨Z1591,(R (R (R Z5647 u53 53) u96 96) u120 120),Z1591,Z1591⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7464 u44 44),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,(R Z4376 u29 29)⟩,⟨⟨Z758,(R Z5328 u29 29),Z758,Z758⟩,⟨Z1818,Z5774,Z1818,Z1818⟩,Z3388,(R (R Z4659 u53 53) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4853,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R Z5440 u96 96) u120 120),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z2045,(R u61 (R Z6363 u28 28) 61),Z2045,Z2045⟩,Z3778⟩,⟨⟨(R u71 Z362 71),(R (R Z4984 u96 96) u112 112),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R Z5578 u29 29) u120 120),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R u121 Z2547 121),Z6966,(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R Z4224 u45 45)⟩,⟨⟨(R u74 Z586 74),(R (R Z5238 u96 96) u107 107),(R u74 Z586 74),(R u74 Z586 74)⟩,⟨(R u65 Z1692 65),(R Z5682 u45 45),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2897,(R Z7614 u44 44),Z2897,Z2897⟩,(R Z4426 u96 96)⟩,⟨⟨(R (R Z807 u96 96) u112 112),(R (R Z5348 u53 53) u96 96),(R (R Z807 u96 96) u112 112),(R (R Z807 u96 96) u112 112)⟩,⟨Z1855,(R (R (R Z5814 u107 107) u120 120) u124 124),Z1855,Z1855⟩,Z3491,(R (R Z4716 u53 53) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4886 u112 112) u120 120),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1074,(R (R Z5509 u29 29) u96 96),Z1074,Z1074⟩,⟨(R u121 Z2126 121),(R (R u61 Z6595 61) u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3860⟩,⟨⟨(R u65 Z427 65),(R Z5019 u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u74 Z1317 74),(R (R Z5601 u96 96) u112 112),(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),(R Z7223 u44 44),(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,(R Z4278 u107 107)⟩,⟨⟨Z649,(R Z5265 u120 120),Z649,Z649⟩,⟨Z1734,(R Z5713 u53 53),Z1734,Z1734⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),(R Z7749 u28 28),(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64)⟩,Z4474⟩,⟨⟨(R u65 Z856 65),Z5367,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1909,(R (R Z5840 u112 112) u120 120),Z1909,Z1909⟩,Z3566,(R Z4749 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4778,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z883,(R Z5375 u112 112),Z883,Z883⟩,⟨Z1921,(R (R (R Z5847 u53 53) u112 112) u120 120),Z1921,Z1921⟩,Z3575⟩,⟨⟨Z267,(R Z4894 u53 53),Z267,Z267⟩,⟨Z1082,(R (R (R Z5514 u29 29) u96 96) u112 112),Z1082,Z1082⟩,⟨(R (R (R (R (R Z2159 u10 10) u41 41) u44 44) u46 46) u58 58),(R (R u61 Z6667 61) u116 116),(R (R (R (R (R Z2159 u10 10) u41 41) u44 44) u46 46) u58 58),(R (R (R (R (R Z2159 u10 10) u41 41) u44 44) u46 46) u58 58)⟩,Z3866⟩,⟨⟨(R u74 Z469 74),(R (R Z5029 u45 45) u112 112),(R u74 Z469 74),(R u74 Z469 74)⟩,⟨Z1358,(R (R Z5609 u45 45) u96 96),Z1358,Z1358⟩,⟨Z2632,(R Z7248 u28 28),Z2632,Z2632⟩,(R Z4286 u112 112)⟩,⟨⟨(R (R (R Z675 u10 10) u30 30) u46 46),(R Z5274 u120 120),(R (R (R Z675 u10 10) u30 30) u46 46),(R (R (R Z675 u10 10) u30 30) u46 46)⟩,⟨Z1744,(R (R Z5728 u45 45) u53 53),Z1744,Z1744⟩,⟨(R u128 (R u127 Z3244 127) 128),(R (R Z7761 u28 28) u116 116),(R u128 (R u127 Z3244 127) 128),(R u128 (R u127 Z3244 127) 128)⟩,(R Z4486 u112 112)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4799 u29 29),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z906 84),(R (R Z5394 u45 45) u120 120),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R (R Z1971 u110 110) u118 118),(R (R u61 Z6023 61) u116 116),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,Z3649⟩,⟨⟨(R u7 Z317 7),(R Z4939 u96 96),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1141 7),(R (R Z5535 u29 29) u112 112),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R Z2293 u107 107) u112 112) u124 124),(R Z6841 u28 28),(R (R (R Z2293 u107 107) u112 112) u124 124),(R (R (R Z2293 u107 107) u112 112) u124 124)⟩,(R Z4022 u112 112)⟩,⟨⟨(R u74 Z488 74),(R (R Z5051 u53 53) u120 120),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1490,(R (R Z5632 u96 96) u112 112),Z1490,Z1490⟩,⟨Z2674,(R Z7407 u44 44),Z2674,Z2674⟩,(R Z4334 u107 107)⟩,⟨⟨(R u71 Z733 71),(R (R Z5307 u53 53) u120 120),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1764,(R (R Z5761 u45 45) u112 112),Z1764,Z1764⟩,⟨Z3339,(R Z7848 u116 116),Z3339,Z3339⟩,(R (R Z4610 u107 107) u120 120)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4828 u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z998 84),(R (R Z5415 u120 120) u124 124),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u71 Z2016 71),(R u61 (R Z6255 u28 28) 61),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3716⟩,⟨⟨Z334,(R Z4967 u29 29),Z334,Z334⟩,⟨Z1184,(R (R Z5560 u29 29) u45 45),Z1184,Z1184⟩,⟨(R u127 Z2443 127),Z6909,(R u127 Z2443 127),(R u127 Z2443 127)⟩,(R Z4094 u112 112)⟩,⟨⟨Z546,(R Z5220 u124 124),Z546,Z546⟩,⟨(R u127 Z1598 127),(R Z5656 u112 112),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R (R Z2851 u53 53) u63 63),(R Z7508 u44 44),(R (R Z2851 u53 53) u63 63),(R (R Z2851 u53 53) u63 63)⟩,(R Z4397 u29 29)⟩,⟨⟨Z774,(R Z5334 u29 29),Z774,Z774⟩,⟨Z1825,(R (R Z5783 u53 53) u120 120),Z1825,Z1825⟩,Z3428,(R Z4678 u53 53)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4866 u124 124),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1053,(R (R Z5481 u45 45) u112 112),Z1053,Z1053⟩,⟨Z2052,(R u61 (R Z6455 u28 28) 61),Z2052,Z2052⟩,Z3821⟩,⟨⟨(R u71 Z367 71),(R (R Z4989 u96 96) u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1274 121),(R Z5587 u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2560,(R Z6990 u116 116),Z2560,Z2560⟩,(R Z4247 u124 124)⟩,⟨⟨Z599,(R (R Z5245 u96 96) u124 124),Z599,Z599⟩,⟨(R u65 Z1701 65),(R (R Z5691 u112 112) u124 124),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2955 121),(R Z7641 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4439 u45 45) u96 96)⟩,⟨⟨(R u1 Z814 1),(R Z5354 u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1868 u116 116),(R Z5823 u45 45),(R Z1868 u116 116),(R Z1868 u116 116)⟩,Z3519,Z4735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4785 u29 29),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z887 u20 20),(R Z5379 u120 120),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1925,(R Z5855 u124 124),Z1925,Z1925⟩,Z3611⟩,⟨⟨Z287,(R (R Z4899 u53 53) u124 124),Z287,Z287⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R (R Z5519 u29 29) u96 96) u124 124),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u74 Z2166 74),(R u61 (R Z6699 u44 44) 61),(R u74 Z2166 74),(R u74 Z2166 74)⟩,(R Z3923 u96 96)⟩,⟨⟨(R u74 Z476 74),(R Z5036 u112 112),(R u74 Z476 74),(R u74 Z476 74)⟩,⟨Z1372,(R (R Z5613 u53 53) u96 96),Z1372,Z1372⟩,⟨Z2656,(R (R Z7253 u28 28) u44 44),Z2656,Z2656⟩,Z4292⟩,⟨⟨(R u74 Z679 74),(R (R Z5288 u45 45) u53 53),(R u74 Z679 74),(R u74 Z679 74)⟩,⟨Z1751,(R (R Z5734 u53 53) u112 112),Z1751,Z1751⟩,⟨(R u127 Z3254 127),Z7798,(R u127 Z3254 127),(R u127 Z3254 127)⟩,(R Z4500 u53 53)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4814 u29 29),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z917,(R (R Z5399 u53 53) u112 112),Z917,Z917⟩,⟨(R u7 Z1984 7),(R u61 (R Z6063 u28 28) 61),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3672⟩,⟨⟨(R u71 Z321 71),(R Z4945 u112 112),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1149 7),(R (R Z5539 u29 29) u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2336,(R (R Z6846 u28 28) u116 116),Z2336,Z2336⟩,(R Z4042 u124 124)⟩,⟨⟨(R u74 Z492 74),(R Z5194 u29 29),(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5638 u96 96),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2683,(R Z7445 u28 28),Z2683,Z2683⟩,Z4350⟩,⟨⟨(R u71 Z742 71),(R Z5314 u96 96),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1794,(R (R Z5765 u45 45) u120 120),Z1794,Z1794⟩,Z3357,(R (R Z4642 u45 45) u124 124)⟩⟩,⟨⟨⟨Z88,(R (R Z4834 u53 53) u96 96),Z88,Z88⟩,⟨(R u84 Z1007 84),(R (R Z5428 u29 29) u120 120),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u71 Z2022 71),(R u61 Z6307 61),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3757⟩,⟨⟨(R u7 Z339 7),(R (R Z4975 u29 29) u53 53),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1197,(R (R Z5566 u29 29) u112 112),Z1197,Z1197⟩,⟨(R (R Z2479 u44 44) u64 64),Z6926,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,(R Z4110 u120 120)⟩,⟨⟨(R (R (R Z572 u10 10) u28 28) u44 44),(R (R Z5227 u29 29) u45 45),(R (R (R Z572 u10 10) u28 28) u44 44),(R (R (R Z572 u10 10) u28 28) u44 44)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5667,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u127 Z2865 127),(R Z7535 u44 44),(R u127 Z2865 127),(R u127 Z2865 127)⟩,(R (R Z4408 u29 29) u53 53)⟩,⟨⟨Z778,(R (R Z5338 u29 29) u124 124),Z778,Z778⟩,⟨Z1834,(R (R (R Z5794 u45 45) u107 107) u124 124),Z1834,Z1834⟩,Z3452,(R Z4688 u124 124)⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4877 u45 45),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1060,Z5494,Z1060,Z1060⟩,⟨(R (R Z2077 u112 112) u120 120),(R u61 (R Z6539 u28 28) 61),(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,Z3828⟩,⟨⟨(R u1 Z398 1),(R Z5008 u53 53),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1280 121),(R (R Z5591 u96 96) u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R Z2585 u49 49) u54 54) u58 58),(R (R Z7032 u44 44) u116 116),(R (R (R Z2585 u49 49) u54 54) u58 58),(R (R (R Z2585 u49 49) u54 54) u58 58)⟩,(R Z4259 u29 29)⟩,⟨⟨Z632,(R Z5254 u53 53),Z632,Z632⟩,⟨Z1712,(R Z5696 u124 124),Z1712,Z1712⟩,⟨(R u121 Z2962 121),(R Z7723 u44 44),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4450 u96 96)⟩,⟨⟨(R u65 Z843 65),Z5358,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1893 u45 45),(R (R Z5829 u45 45) u120 120),(R Z1893 u45 45),(R Z1893 u45 45)⟩,Z3531,Z4741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4789,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z894 84),(R Z5384 u107 107),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z5863 u53 53) u120 120),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z3617⟩,⟨⟨Z291,Z4927,Z291,Z291⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R Z5525 u29 29) u112 112),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2207,Z6757,Z2207,Z2207⟩,Z3974⟩,⟨⟨(R u74 Z480 74),(R (R Z5040 u112 112) u124 124),(R u74 Z480 74),(R u74 Z480 74)⟩,⟨Z1391,(R (R Z5619 u96 96) u107 107),Z1391,Z1391⟩,⟨(R Z2662 u116 116),Z7266,(R Z2662 u116 116),(R Z2662 u116 116)⟩,(R Z4304 u120 120)⟩,⟨⟨(R u7 Z710 7),(R (R Z5294 u53 53) u112 112),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1756,(R Z5741 u124 124),Z1756,Z1756⟩,⟨(R u127 (R Z3263 u125 125) 127),(R Z7810 u116 116),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩,(R Z4562 u112 112)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4819 u29 29) u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z944 84),(R Z5404 u53 53),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u7 Z1993 7),(R u61 Z6091 61),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3679⟩,⟨⟨(R u71 Z326 71),(R Z4949 u120 120),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1165 71),(R Z5545 u29 29),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6861 u116 116),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z4059⟩,⟨⟨Z514,(R Z5201 u112 112),Z514,Z514⟩,⟨(R (R Z1577 u29 29) u63 63),(R (R Z5643 u53 53) u96 96),(R (R Z1577 u29 29) u63 63),(R (R Z1577 u29 29) u63 63)⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7450 u28 28),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,(R Z4363 u124 124)⟩,⟨⟨(R u71 Z749 71),(R Z5324 u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1815 u107 107),(R (R Z5770 u53 53) u112 112),(R Z1815 u107 107),(R Z1815 u107 107)⟩,Z3384,(R Z4650 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4845 u53 53),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R Z5435 u45 45) u96 96),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z2041,(R u61 Z6331 61),Z2041,Z2041⟩,Z3763⟩,⟨⟨(R u7 Z343 7),(R Z4981 u96 96),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1205 u20 20),(R (R Z5573 u29 29) u53 53),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u121 Z2541 121),(R Z6944 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R Z4202 u96 96)⟩,⟨⟨(R u74 Z576 74),(R (R Z5233 u29 29) u124 124),(R u74 Z576 74),(R u74 Z576 74)⟩,⟨(R u1 Z1663 1),(R (R Z5678 u107 107) u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2884,(R (R Z7593 u28 28) u44 44),Z2884,Z2884⟩,(R (R Z4415 u29 29) u124 124)⟩,⟨⟨Z795,(R (R Z5345 u96 96) u112 112),Z795,Z795⟩,⟨Z1846,(R (R Z5805 u107 107) u124 124),Z1846,Z1846⟩,Z3469,(R (R Z4711 u53 53) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4883 u112 112),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1070,(R Z5499 u53 53),Z1070,Z1070⟩,⟨(R u121 Z2115 121),(R u61 (R Z6559 u28 28) 61),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3854⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z5015,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨(R (R (R (R (R Z1311 u10 10) u25 25) u28 28) u30 30) u58 58),(R (R Z5596 u96 96) u124 124),(R (R (R (R (R Z1311 u10 10) u25 25) u28 28) u30 30) u58 58),(R (R (R (R (R Z1311 u10 10) u25 25) u28 28) u30 30) u58 58)⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),(R Z7200 u116 116),(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,Z4266⟩,⟨⟨Z644,(R Z5261 u112 112),Z644,Z644⟩,⟨Z1726,(R (R Z5702 u53 53) u120 120),Z1726,Z1726⟩,⟨(R u127 (R u121 Z3057 121) 127),(R Z7741 u28 28),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩,(R (R Z4462 u96 96) u124 124)⟩,⟨⟨(R u65 Z851 65),Z5363,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1903,(R (R (R Z5835 u45 45) u120 120) u124 124),Z1903,Z1903⟩,Z3547,Z4746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4794,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z902 84),(R (R Z5390 u45 45) u112 112),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1951,(R u61 Z5955 61),Z1951,Z1951⟩,Z3641⟩,⟨⟨Z295,(R Z4933 u53 53),Z295,Z295⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R Z5530 u29 29) u124 124),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2283,(R Z6808 u28 28),Z2283,Z2283⟩,(R Z3998 u96 96)⟩,⟨⟨(R u74 Z484 74),(R Z5045 u124 124),(R u74 Z484 74),(R u74 Z484 74)⟩,⟨(R u84 Z1428 84),(R (R Z5626 u45 45) u96 96),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2668,(R Z7283 u44 44),Z2668,Z2668⟩,(R Z4314 u29 29)⟩,⟨⟨(R u7 Z719 7),(R Z5299 u53 53),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1760,(R (R Z5747 u53 53) u120 120),Z1760,Z1760⟩,⟨Z3326,Z7826,Z3326,Z3326⟩,(R Z4582 u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4823 u29 29) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z950 84),(R Z5409 u120 120),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u71 Z2007 71),(R u61 Z6199 61),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3710⟩,⟨⟨(R u71 Z330 71),(R Z4959 u112 112),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1172 71),(R (R Z5553 u29 29) u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2406,(R Z6874 u44 44),Z2406,Z2406⟩,Z4074⟩,⟨⟨(R Z541 u107 107),(R Z5205 u120 120),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R u127 Z1592 127),(R (R (R Z5648 u53 53) u96 96) u124 124),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R Z2771 u125 125),(R Z7466 u116 116),(R Z2771 u125 125),(R Z2771 u125 125)⟩,(R Z4384 u29 29)⟩,⟨⟨Z764,(R Z5329 u29 29),Z764,Z764⟩,⟨Z1819,(R Z5775 u53 53),Z1819,Z1819⟩,Z3390,(R (R Z4662 u112 112) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4856 u120 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1023,(R (R Z5441 u96 96) u124 124),Z1023,Z1023⟩,⟨Z2046,(R u61 Z6371 61),Z2046,Z2046⟩,Z3780⟩,⟨⟨(R u71 Z363 71),(R Z4985 u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1265 121),(R (R Z5579 u29 29) u124 124),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2548 121),(R Z6967 u44 44),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z4230⟩,⟨⟨(R u74 Z587 74),(R (R Z5239 u45 45) u96 96),(R u74 Z587 74),(R u74 Z587 74)⟩,⟨(R u65 Z1694 65),(R (R Z5683 u45 45) u53 53),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z7625 u116 116),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,(R Z4430 u96 96)⟩,⟨⟨(R (R Z808 u96 96) u112 112),(R (R Z5349 u96 96) u120 120),(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨Z1862,(R (R Z5817 u45 45) u112 112),Z1862,Z1862⟩,Z3498,(R (R Z4722 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4887 u112 112) u124 124),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1075,(R (R Z5510 u29 29) u96 96),Z1075,Z1075⟩,⟨(R u121 Z2128 121),(R u61 (R Z6615 u44 44) 61),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3861⟩,⟨⟨(R u65 Z428 65),(R (R Z5022 u107 107) u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u74 Z1322 74),(R Z5602 u96 96),(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨Z2613,(R Z7225 u116 116),Z2613,Z2613⟩,(R Z4281 u45 45)⟩,⟨⟨Z650,(R Z5266 u124 124),Z650,Z650⟩,⟨Z1739,(R Z5714 u120 120),Z1739,Z1739⟩,⟨(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u59 59) u64 64),(R (R Z7750 u28 28) u44 44),(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u59 59) u64 64),(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,(R Z4478 u107 107)⟩,⟨⟨Z859,(R Z5369 u53 53),Z859,Z859⟩,⟨Z1911,(R (R Z5841 u112 112) u124 124),Z1911,Z1911⟩,Z3568,Z4768⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24253 ok24253)
