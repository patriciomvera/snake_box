import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s22560 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 6641530511643681980440) (lf 155653) (lf 155653)) (node (lf 26941055131661) (lf 1080962874132480052) (lf 26941055131661) (lf 26941055131661)) (node (lf 12913153249393488019486) (lf 6272568601973985820684) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3211591)) (node (node (lf 1695919) (lf 83569595187224) (lf 1695919) (lf 1695919)) (node (lf 3691421747) (lf 6711476282) (lf 3691421747) (lf 3691421747)) (node (lf 136905372803303) (lf 909809594007109654) (lf 136905372803303) (lf 136905372803303)) (lf 117656804573195)) (node (node (lf 1253527) (lf 8855301932278463594524) (lf 1253527) (lf 1253527)) (node (lf 69823216705591) (lf 117654455763016) (lf 69823216705591) (lf 69823216705591)) (node (lf 2023543) (lf 127554489614374) (lf 2023543) (lf 2023543)) (lf 819754091852234763)) (node (node (lf 123705863954589) (lf 8265105209906579554348) (lf 123705863954589) (lf 123705863954589)) (node (lf 7449747535) (lf 126452293779558) (lf 7449747535) (lf 7449747535)) (lf 3211535) (lf 105562176831552))) (node (node (node (lf 2483134469) (lf 774702705502683160) (lf 2483134469) (lf 2483134469)) (node (lf 8707709976289488486540) (lf 8265006136212335362102) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6510288929) (lf 7305676342096147333132) (lf 6510288929) (lf 6510288929)) (lf 3277151)) (node (node (lf 14026940553) (lf 1008889887871205400) (lf 14026940553) (lf 14026940553)) (node (lf 1499191) (lf 123153758814266) (lf 1499191) (lf 1499191)) (node (lf 69826572574827) (lf 738678305724858400) (lf 69826572574827) (lf 69826572574827)) (lf 83571943882776)) (node (node (lf 1279039888305635340) (lf 1008892085149630492) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12953559217) (lf 8456536136) (lf 12953559217) (lf 12953559217)) (node (lf 2039929) (lf 999895880608448560) (lf 2039929) (lf 2039929)) (lf 98963160465419)) (node (node (lf 11476983971) (lf 819754093060210740) (lf 11476983971) (lf 11476983971)) (node (lf 53331750412361) (lf 675614716802023432) (lf 53331750412361) (lf 53331750412361)) (lf 3522845) (lf 9060565064))) (node (node (node (lf 106507) (lf 9150395792063801491480) (lf 106507) (lf 106507)) (node (lf 11745452199) (lf 8486466144289054965814) (lf 11745452199) (lf 11745452199)) (node (lf 6778806339) (lf 909804096448970764) (lf 6778806339) (lf 6778806339)) (lf 3441003)) (node (node (lf 1482899) (lf 7084360458003596869660) (lf 1482899) (lf 1482899)) (node (lf 16711688375) (lf 105559827742784) (lf 16711688375) (lf 16711688375)) (node (lf 1080995317645164718) (lf 8191246169420499304480) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 83571339624459)) (node (node (lf 2080595991) (lf 9150666010240467468316) (lf 2080595991) (lf 2080595991)) (node (lf 56630687899719) (lf 1035945568885309526) (lf 56630687899719) (lf 56630687899719)) (node (lf 1720444884563509310) (lf 1044946177512521798) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 100062269456395)) (node (node (lf 98967590576290) (lf 8486367063997741006900) (lf 98967590576290) (lf 98967590576290)) (node (lf 48934106488855) (lf 7305658325498614562824) (lf 48934106488855) (lf 48934106488855)) (lf 3309867) (lf 123154362876000))) (node (node (node (lf 385055) (lf 83569595072536) (lf 385055) (lf 385055)) (node (lf 11216124835161333678096) (lf 1035927978309894198) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 13208400242012121219110) (lf 7305658333195195957270) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3449251)) (node (node (lf 118209782161559) (lf 9150404801462079504412) (lf 118209782161559) (lf 118209782161559)) (node (lf 1414164371814563866) (lf 8855446067257749012544) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 9445818464107210014928) (lf 1044943976207532068) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 1116978478823964700)) (node (node (lf 35736342749213) (lf 1008900880973905964) (lf 35736342749213) (lf 35736342749213)) (node (lf 1477229061658451976) (lf 123153758847072) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 3449251) (lf 1071984269562069086) (lf 3449251) (lf 3449251)) (lf 9328951354)) (node (node (lf 1908901) (lf 9150548929844295155764) (lf 1908901) (lf 1908901)) (node (lf 48934106505241) (lf 7674737322161552801800) (lf 48934106505241) (lf 48934106505241)) (lf 3408183) (lf 8456536075)))) (node (node (node (node (lf 286739) (lf 702645111464624152) (lf 286739) (lf 286739)) (node (lf 1351106279510458380) (lf 1080962875072053300) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 15101321375) (lf 7453178237092054122508) (lf 15101321375) (lf 15101321375)) (lf 3457353)) (node (node (lf 3288473613) (lf 83571340017688) (lf 3288473613) (lf 3288473613)) (node (lf 12148170915) (lf 136347495497786) (lf 12148170915) (lf 12148170915)) (node (lf 136355549880550) (lf 127553415872534) (lf 136355549880550) (lf 136355549880550)) (lf 136348502523915)) (node (node (lf 1253513) (lf 1008892084880998428) (lf 1253513) (lf 1253513)) (node (lf 105565935550622) (lf 1117010363385823304) (lf 105565935550622) (lf 105565935550622)) (node (lf 8121147447) (lf 7453340383171314171946) (lf 8121147447) (lf 8121147447)) (lf 98965106786356)) (node (node (lf 7084274890716363292816) (lf 963864886713696300) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 6375989319) (lf 131949851967594) (lf 6375989319) (lf 6375989319)) (lf 3326223) (lf 1116998269764829248))) (node (node (node (lf 319495) (lf 9150359763266782461976) (lf 319495) (lf 319495)) (node (lf 3288719399) (lf 8855301946572114755638) (lf 3288719399) (lf 3288719399)) (node (lf 141302345490641) (lf 7010555458514021908492) (lf 141302345490641) (lf 141302345490641)) (lf 3514795)) (node (node (lf 7674638256168252833928) (lf 83571340247064) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11437512784544503578662) (lf 136347495727162) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 69826572574767) (lf 1044926383752790048) (lf 69826572574767) (lf 69826572574767)) (lf 83572212432920)) (node (node (lf 10537361549) (lf 9150593952646429409308) (lf 10537361549) (lf 10537361549)) (node (lf 17248559281) (lf 131948912394312) (lf 17248559281) (lf 17248559281)) (node (lf 25233924184) (lf 891817185730150462) (lf 25233924184) (lf 25233924184)) (lf 1116991672695062580)) (node (node (lf 15235113123) (lf 9150404814656219037748) (lf 15235113123) (lf 15235113123)) (node (lf 12396644407632502259728) (lf 6051252706886319079432) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3178789) (lf 9060728904))) (node (node (node (lf 1155211) (lf 819738699897421848) (lf 1155211) (lf 1155211)) (node (lf 16040452263) (lf 1008906378800791606) (lf 16040452263) (lf 16040452263)) (node (lf 15436898466) (lf 8781650055176219508748) (lf 15436898466) (lf 15436898466)) (lf 3375473)) (node (node (lf 98966516727954) (lf 810733701947621404) (lf 98966516727954) (lf 98966516727954)) (node (lf 1581237) (lf 1116998268757803072) (lf 1581237) (lf 1581237)) (node (lf 202317723713616) (lf 999887084515426336) (lf 202317723713616) (lf 202317723713616)) (lf 810733698323546123)) (node (node (lf 6375858207) (lf 810742497637990444) (lf 6375858207) (lf 6375858207)) (node (lf 127008023109831) (lf 117656200708182) (lf 127008023109831) (lf 127008023109831)) (node (lf 17248952545) (lf 8781587036667273412678) (lf 17248952545) (lf 17248952545)) (lf 100064618856502)) (node (node (lf 10847144907794593103878) (lf 963869282075738164) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 103367511432038939215151126) (lf 7674611221371986198536) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3457325) (lf 1117015860944044043))) (node (node (node (lf 1187975) (lf 1116976278525132824) (lf 1187975) (lf 1187975)) (node (lf 16174686383) (lf 9150666024534118629430) (lf 16174686383) (lf 16174686383)) (node (lf 135805726957799) (lf 765694405930991638) (lf 135805726957799) (lf 135805726957799)) (lf 3187075)) (node (node (lf 7895918115861830975622) (lf 963856087936090140) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12953559197) (lf 105560230625344) (lf 12953559197) (lf 12953559197)) (node (lf 9445818464106941382832) (lf 127554355396644) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 94561892663307)) (node (node (lf 35736342732825) (lf 94566456180780) (lf 35736342732825) (lf 35736342732825)) (node (lf 1712331) (lf 126450951569508) (lf 1712331) (lf 1712331)) (lf 3383707) (lf 136348502523962)) (node (node (lf 1044931881714614408) (lf 1008905279691817012) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 66526963769369) (lf 8781541966586139164680) (lf 66526963769369) (lf 66526963769369)) (lf 3391803) (lf 131950455947370)))) (node (node (node (node (lf 1204359) (lf 9150287705672744402968) (lf 1204359) (lf 1204359)) (node (lf 103915728511141) (lf 1008906378532044854) (lf 103915728511141) (lf 103915728511141)) (node (lf 1008928926440472734) (lf 7010501415318493364236) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3260747)) (node (node (lf 3288604689) (lf 8855401009271242670104) (lf 3288604689) (lf 3288604689)) (node (lf 1482805) (lf 1035945568885194810) (lf 1482805) (lf 1482805)) (node (lf 1630363545428901930) (lf 720660608680460314) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 702645106632753163)) (node (node (lf 10671595675) (lf 1080949679992668188) (lf 10671595675) (lf 10671595675)) (node (lf 1581121) (lf 123152416637000) (lf 1581121) (lf 1581121)) (node (lf 7986798679) (lf 7453340386469849055280) (lf 7986798679) (lf 7986798679)) (lf 1008905279020367879)) (node (node (lf 8265006124671490523280) (lf 94565114347564) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 14966989007) (lf 7674476113383164837896) (lf 14966989007) (lf 14966989007)) (lf 3408153) (lf 117653516124167))) (node (node (node (lf 1368199) (lf 7084360455804573614104) (lf 1368199) (lf 1368199)) (node (lf 4228243499) (lf 100062269603894) (lf 4228243499) (lf 4228243499)) (node (lf 140752589668560) (lf 855760900920426508) (lf 140752589668560) (lf 140752589668560)) (lf 3457381)) (node (node (lf 5570224147) (lf 9150666008041444212760) (lf 5570224147) (lf 5570224147)) (node (lf 16577454263) (lf 126452293746746) (lf 16577454263) (lf 16577454263)) (node (lf 69826438324271) (lf 792721501253402656) (lf 69826438324271) (lf 69826438324271)) (lf 1008889888743620632)) (node (node (lf 12684894365) (lf 1116978477548732444) (lf 12684894365) (lf 12684894365)) (node (lf 5033746499) (lf 131949851967560) (lf 5033746499) (lf 5033746499)) (node (lf 140754200477928) (lf 936853182003937342) (lf 140754200477928) (lf 140754200477928)) (lf 98964502642699)) (node (node (lf 29140078338053) (lf 98962757861428) (lf 29140078338053) (lf 29140078338053)) (node (lf 15101206673) (lf 7674566185375712411656) (lf 15101206673) (lf 15101206673)) (lf 3162407) (lf 117654858416139))) (node (node (node (lf 1155085) (lf 819738702179123224) (lf 1155085) (lf 1155085)) (node (lf 62125695688749) (lf 1008906380545622070) (lf 62125695688749) (lf 62125695688749)) (node (lf 23891583012) (lf 7010483406417541988374) (lf 23891583012) (lf 23891583012)) (lf 3482023)) (node (node (lf 30238650343447) (lf 7084369465202851627036) (lf 30238650343447) (lf 30238650343447)) (node (lf 1581209) (lf 8486466149786613104704) (lf 1581209) (lf 1581209)) (node (lf 132507192074449) (lf 747687704002871332) (lf 132507192074449) (lf 132507192074449)) (lf 864776899422322716)) (node (node (lf 14966595743) (lf 819749694074175532) (lf 14966595743) (lf 14966595743)) (node (lf 1035945575865442438) (lf 1117010363385987158) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 3162371) (lf 1044957172628963398) (lf 3162371) (lf 3162371)) (lf 9060286522)) (node (node (lf 15503646887) (lf 98963160629300) (lf 15503646887) (lf 15503646887)) (node (lf 122060220711062) (lf 8191147077034557440008) (lf 122060220711062) (lf 122060220711062)) (lf 3244337) (lf 126453166162020))) (node (node (node (lf 1302667) (lf 8265006119719660945432) (lf 1302667) (lf 1302667)) (node (lf 16174686381) (lf 963875879145439290) (lf 16174686381) (lf 16174686381)) (node (lf 135805726941383) (lf 855766398478565398) (lf 135805726941383) (lf 135805726941383)) (lf 3383707)) (node (node (lf 1253401) (lf 1080949679992553500) (lf 1253401) (lf 1253401)) (node (lf 1564735) (lf 1035933474525855808) (lf 1564735) (lf 1564735)) (node (lf 811091) (lf 1044939578295173158) (lf 811091) (lf 811091)) (lf 963864884028997643)) (node (node (lf 35736342700049) (lf 9150449846254446313516) (lf 35736342700049) (lf 35736342700049)) (node (lf 1941713) (lf 131948912394340) (lf 1941713) (lf 1941713)) (lf 3260681) (lf 105562176553024)) (node (node (lf 90067113590792198824411146) (lf 1035926877187637300) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1818778) (lf 1044949471886704648) (lf 1818778) (lf 1818778)) (lf 3350935) (lf 8456585227)))) (node (node (node (node (lf 1335443) (lf 774702702684110872) (lf 1335443) (lf 1335443)) (node (lf 130303739076749) (lf 1080963973643714614) (lf 130303739076749) (lf 130303739076749)) (node (lf 6510338081) (lf 747674509863337996) (lf 6510338081) (lf 6510338081)) (lf 3408215)) (node (node (lf 10805715085) (lf 8486511163792654336024) (lf 10805715085) (lf 10805715085)) (node (lf 20669964324) (lf 1035951066443415610) (lf 20669964324) (lf 20669964324)) (node (lf 16175177901) (lf 1044943975536443418) (lf 16175177901) (lf 16175177901)) (lf 810731504870522904)) (node (node (lf 18143888236557) (lf 8486466129995403804700) (lf 18143888236557) (lf 18143888236557)) (node (lf 175926222913568) (lf 126450683117640) (lf 175926222913568) (lf 175926222913568)) (node (lf 16712130743) (lf 8191246178216592326704) (lf 16712130743) (lf 16712130743)) (lf 98962757812235)) (node (node (lf 2886000675) (lf 9150620983040286703660) (lf 2886000675) (lf 2886000675)) (node (lf 16040714443) (lf 6493929528659879837704) (lf 16040714443) (lf 16040714443)) (lf 3244315) (lf 123154362794056))) (node (node (node (lf 9739988966106397196292) (lf 810731502521712664) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 7449600047) (lf 1116992771199664182) (lf 7449600047) (lf 7449600047)) (node (lf 140752589553824) (lf 891789697939456012) (lf 140752589553824) (lf 140752589553824)) (lf 3424615)) (node (node (lf 10403111059) (lf 8486276978811053899804) (lf 10403111059) (lf 10403111059)) (node (lf 12953510069) (lf 1117024657037197370) (lf 12953510069) (lf 12953510069)) (node (lf 132507192058031) (lf 8191210140623480274976) (lf 132507192058031) (lf 132507192058031)) (lf 83569997447179)) (node (node (lf 1302559) (lf 1035913684658733084) (lf 1302559) (lf 1302559)) (node (lf 47833655337027) (lf 1008923971389489238) (lf 47833655337027) (lf 47833655337027)) (node (lf 17181802684) (lf 127556100227134) (lf 17181802684) (lf 17181802684)) (lf 864791188308672523)) (node (node (lf 10773348923200854310916) (lf 864790089333997620) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5839151123) (lf 6272631650169745866760) (lf 5839151123) (lf 5839151123)) (lf 3326247) (lf 117656804900950))) (node (node (node (lf 9887652997286160605194) (lf 864774695634288664) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 62125695672337) (lf 1116992771199893558) (lf 62125695672337) (lf 62125695672337)) (node (lf 65428391780423) (lf 1044923084546768918) (lf 65428391780423) (lf 65428391780423)) (lf 3252619)) (node (node (lf 84022336846697872777953286) (lf 819740900799725596) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1116998272919437464) (lf 963875881829974080) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 132507057660081) (lf 7674701308757696561188) (lf 132507057660081) (lf 132507057660081)) (lf 85769020735499)) (node (node (lf 12819095703) (lf 9150404810258172526636) (lf 12819095703) (lf 12819095703)) (node (lf 48933703852041) (lf 1035951066443448416) (lf 48933703852041) (lf 48933703852041)) (node (lf 3227907) (lf 127557308186704) (lf 3227907) (lf 3227907)) (lf 123151745236999)) (node (node (lf 1368201) (lf 8265105214304626065460) (lf 1368201) (lf 1368201)) (node (lf 53332287348809) (lf 855758701897170952) (lf 53332287348809) (lf 53332287348809)) (lf 3473717) (lf 136348502524004))) (node (node (node (lf 1433735) (lf 9150449835259330035736) (lf 1433735) (lf 1433735)) (node (lf 16174686353) (lf 105560230330426) (lf 16174686353) (lf 16174686353)) (node (lf 8781695141208057757862) (lf 7674737329858134196246) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3539327)) (node (node (lf 48930482233353) (lf 7896071240443822080028) (lf 48930482233353) (lf 48930482233353)) (node (lf 35738356211743) (lf 105561572851776) (lf 35738356211743) (lf 35738356211743)) (node (lf 2023651) (lf 1044943976341749798) (lf 2023651) (lf 2023651)) (lf 1116987274648551468)) (node (node (lf 87045020344130017658339344) (lf 1035922479140896812) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 129756332376204) (lf 131949851967588) (lf 129756332376204) (lf 129756332376204)) (lf 3244301) (lf 1008911876090232843)) (node (node (lf 94569476931722) (lf 98964503035956) (lf 94569476931722) (lf 94569476931722)) (node (lf 23354671132) (lf 1071931485487562760) (lf 23354671132) (lf 23354671132)) (lf 3473729) (lf 131949851967499))))) (node (node (node (node (node (lf 286725) (lf 702645108646051864) (lf 286725) (lf 286725)) (node (lf 24741897609229) (lf 1116991671688314932) (lf 24741897609229) (lf 24741897609229)) (node (lf 12913288357932668928030) (lf 675616915825278988) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3227975)) (node (node (lf 7600842271574581133446) (lf 83569997840408) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3959857203) (lf 126450682888250) (lf 3959857203) (lf 3959857203)) (node (lf 16175145191) (lf 936831191771381782) (lf 16175145191) (lf 16175145191)) (lf 123154362793995)) (node (node (lf 10805780631) (lf 9150449837458353291292) (lf 10805780631) (lf 10805780631)) (node (lf 69823216672815) (lf 1035945568885194824) (lf 69823216672815) (lf 69823216672815)) (node (lf 8523817079) (lf 1071947978161979430) (lf 8523817079) (lf 8523817079)) (lf 98959939239947)) (node (node (lf 123705863938193) (lf 963864884968865836) (lf 123705863938193) (lf 123705863938193)) (node (lf 5302214727) (lf 9150666050922397696102) (lf 5302214727) (lf 5302214727)) (lf 3244303) (lf 105560230330379))) (node (node (node (lf 1105927) (lf 8486276976612030644248) (lf 1105927) (lf 1105927)) (node (lf 8707709974640019669132) (lf 864791190724673590) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6510223393) (lf 765688908372852748) (lf 6510223393) (lf 6510223393)) (lf 3318163)) (node (node (lf 11879587985) (lf 83569998069784) (lf 11879587985) (lf 11879587985)) (node (lf 30239992635415) (lf 126450683117626) (lf 30239992635415) (lf 30239992635415)) (node (lf 62129856929871) (lf 1044925284241145888) (lf 62129856929871) (lf 62129856929871)) (lf 83566776221707)) (node (node (lf 10805813403) (lf 8486511165991677591580) (lf 10805813403) (lf 10805813403)) (node (lf 12953559201) (lf 126450951569480) (lf 12953559201) (lf 12953559201)) (node (lf 206716307161176) (lf 127555160703024) (lf 206716307161176) (lf 206716307161176)) (lf 98965375500340)) (node (node (lf 12013854883) (lf 8264961099116549947444) (lf 12013854883) (lf 12013854883)) (node (lf 62127843434569) (lf 8191029983444245594120) (lf 62127843434569) (lf 62127843434569)) (lf 3178785) (lf 9329000520))) (node (node (node (lf 221195) (lf 810731504266543128) (lf 221195) (lf 221195)) (node (lf 12819226795) (lf 963870382929657910) (lf 12819226795) (lf 12819226795)) (node (lf 6778806307) (lf 936825694213242892) (lf 6778806307) (lf 6778806307)) (lf 3457387)) (node (node (lf 1286297) (lf 810733699665920028) (lf 1286297) (lf 1286297)) (node (lf 1499289) (lf 1035933474257174592) (lf 1499289) (lf 1499289)) (node (lf 131407076245678) (lf 1044943975939096608) (lf 131407076245678) (lf 131407076245678)) (lf 774704906874748956)) (node (node (lf 4228112411) (lf 1116978477951549468) (lf 4228112411) (lf 4228112411)) (node (lf 56630687883331) (lf 117654858530902) (lf 56630687883331) (lf 56630687883331)) (node (lf 17249018097) (lf 936857580050448454) (lf 17249018097) (lf 17249018097)) (lf 1035927978913873974)) (node (node (lf 1368103) (lf 864790091615698996) (lf 1368103) (lf 1368103)) (node (lf 52232641470487) (lf 7674593206973476683784) (lf 52232641470487) (lf 52232641470487)) (lf 3375405) (lf 123152416636939))) (node (node (node (lf 647199) (lf 1035911484024504344) (lf 647199) (lf 647199)) (node (lf 11879702701) (lf 1080963973644107830) (lf 11879702701) (lf 11879702701)) (node (lf 13208400238163494748198) (lf 747680007421476886) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3473785)) (node (node (lf 118209782145171) (lf 819740902544556060) (lf 118209782145171) (lf 118209782145171)) (node (lf 1414162721943142426) (lf 9150593972437638709312) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 9445818464107210014896) (lf 936838888352776228) (lf 9445818464107210014896) (lf 9445818464107210014896)) (lf 85770362912779)) (node (node (lf 35736342749209) (lf 94564711350316) (lf 35736342749209) (lf 35736342749209)) (node (lf 1663051) (lf 1117015860944126048) (lf 1663051) (lf 1663051)) (lf 3482023) (lf 126452897726522)) (node (node (lf 1450121) (lf 963869284760207412) (lf 1450121) (lf 1450121)) (node (lf 66526426882073) (lf 891787498916200456) (lf 66526426882073) (lf 66526426882073)) (lf 3424567) (lf 126450951569419)))) (node (node (node (node (lf 548883) (lf 8486204919017992585240) (lf 548883) (lf 548883)) (node (lf 1351104630041640972) (lf 1116991672091082804) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 123710025162911) (lf 693631314334793740) (lf 123710025162911) (lf 123710025162911)) (lf 3490121)) (node (node (lf 2214731785) (lf 8265105198911463276568) (lf 2214731785) (lf 2214731785)) (node (lf 12148170899) (lf 8456306746) (lf 12148170899) (lf 12148170899)) (node (lf 61030076604459) (lf 1071939182068957206) (lf 61030076604459) (lf 61030076604459)) (lf 9060728843)) (node (node (lf 1269787) (lf 85768618442780) (lf 1269787) (lf 1269787)) (node (lf 105565935485086) (lf 117656200593480) (lf 105565935485086) (lf 105565935485086)) (node (lf 8523800679) (lf 855777393594843178) (lf 8523800679) (lf 8523800679)) (lf 98960878764043)) (node (node (lf 8264866511433774596240) (lf 9150593961442522431532) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 7449731143) (lf 136347898544234) (lf 7449731143) (lf 7449731143)) (lf 3162391) (lf 1116998270033264704))) (node (node (node (lf 581639) (lf 774702707247513624) (lf 581639) (lf 581639)) (node (lf 4228259887) (lf 9150449851752004452406) (lf 4228259887) (lf 4228259887)) (node (lf 123710025113761) (lf 792710506137124876) (lf 123710025113761) (lf 123710025113761)) (lf 3375461)) (node (node (lf 1204243) (lf 1035911484293300248) (lf 1204243) (lf 1204243)) (node (lf 11437512784544503578646) (lf 8456536122) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 69826438324327) (lf 7010528447911373914144) (lf 69826438324327) (lf 69826438324327)) (lf 963853892201398296)) (node (node (lf 12684861595) (lf 1008892086894460956) (lf 12684861595) (lf 12684861595)) (node (lf 17248559265) (lf 136347495776328) (lf 17248559265) (lf 17248559265)) (node (lf 17249018103) (lf 8191246185913173721150) (lf 17249018103) (lf 17249018103)) (lf 1116991671687872523)) (node (node (lf 8338730055520019054755) (lf 819754096684089396) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15101206735) (lf 6493974564656153624584) (lf 15101206735) (lf 15101206735)) (lf 3195173) (lf 1008923973335646294))) (node (node (node (lf 1269899) (lf 7896026202248525037592) (lf 1269899) (lf 1269899)) (node (lf 16040583343) (lf 8486511180285328752694) (lf 16040583343) (lf 16040583343)) (node (lf 23891583074) (lf 693636811892932630) (lf 23891583074) (lf 23891583074)) (lf 3408241)) (node (node (lf 1237015) (lf 9150395794262824747036) (lf 1237015) (lf 1237015)) (node (lf 12953493657) (lf 105561572573248) (lf 12953493657) (lf 12953493657)) (node (lf 202317723713584) (lf 127554086961184) (lf 202317723713584) (lf 202317723713584)) (lf 819740903148535836)) (node (node (lf 10805829787) (lf 810742498040643628) (lf 10805829787) (lf 10805829787)) (node (lf 117661570228358) (lf 1035945569153761366) (lf 117661570228358) (lf 117661570228358)) (node (lf 17248952513) (lf 999907975236354118) (lf 17248952513) (lf 17248952513)) (lf 100064014286859)) (node (node (lf 10847144912193109417990) (lf 1008905279020531764) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 103367511405016791359471638) (lf 7305703361494888349704) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3522861) (lf 123154363039840))) (node (node (node (lf 1302673) (lf 83571339903000) (lf 1302673) (lf 1302673)) (node (lf 132504104607919) (lf 1080963974583681078) (lf 132504104607919) (lf 132504104607919)) (node (lf 135805324288199) (lf 7305703369191469744150) (lf 135805324288199) (lf 135805324288199)) (lf 3219847)) (node (node (lf 7896026202252887867526) (lf 1008892084880883740) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12685058221) (lf 1080969471202197568) (lf 12685058221) (lf 12685058221)) (node (lf 9445818463007429755056) (lf 792724799788285990) (lf 9445818463007429755056) (lf 9445818463007429755056)) (lf 864785690750451723)) (node (node (lf 53328528777241) (lf 864785691287486508) (lf 53328528777241) (lf 53328528777241)) (node (lf 1941707) (lf 1080990361923141732) (lf 1941707) (lf 1941707)) (lf 3178761) (lf 136347495383051)) (node (node (lf 1400875) (lf 8855446060660679245876) (lf 1400875) (lf 1400875)) (node (lf 66526426767385) (lf 909801897425715208) (lf 66526426767385) (lf 66526426767385)) (lf 3440955) (lf 131948912394251)))) (node (node (node (node (lf 1335431) (lf 702645113209454616) (lf 1335431) (lf 1335431)) (node (lf 97318390243469) (lf 100062269489206) (lf 97318390243469) (lf 97318390243469)) (node (lf 1843297) (lf 738667310608580620) (lf 1843297) (lf 1843297)) (lf 3342667)) (node (node (lf 5436088337) (lf 9150548914451132366872) (lf 5436088337) (lf 5436088337)) (node (lf 169328347856932) (lf 1117010363385823290) (lf 169328347856932) (lf 169328347856932)) (node (lf 1630361895557480490) (lf 747682206444732442) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 774702707851493400)) (node (node (lf 10537361555) (lf 1116978477548503068) (lf 10537361555) (lf 10537361555)) (node (lf 35738356162593) (lf 1080987063388209224) (lf 35738356162593) (lf 35738356162593)) (node (lf 7986667575) (lf 1044939578966261808) (lf 7986667575) (lf 7986667575)) (lf 1008905281637974068)) (node (node (lf 1335331) (lf 1080958476085919788) (lf 1335331) (lf 1335331)) (node (lf 16040730831) (lf 630578720528236552) (lf 16040730831) (lf 16040730831)) (lf 3490073) (lf 117656804573256))) (node (node (node (lf 1630343) (lf 810731500642664472) (lf 1630343) (lf 1630343)) (node (lf 7449468971) (lf 1035927976699035702) (lf 7449468971) (lf 7449468971)) (node (lf 123709957996704) (lf 1044939576550342668) (lf 123709957996704) (lf 123709957996704)) (lf 3539301)) (node (node (lf 1237139) (lf 1116976278928293912) (lf 1237139) (lf 1237139)) (node (lf 16577388711) (lf 131948912394298) (lf 16577388711) (lf 16577388711)) (node (lf 69826438291535) (lf 1044931881311010848) (lf 69826438291535) (lf 69826438291535)) (lf 83569594793995)) (node (node (lf 103914654638221) (lf 85770363502620) (lf 103914654638221) (lf 103914654638221)) (node (lf 5570617411) (lf 136347898544200) (lf 5570617411) (lf 5570617411)) (node (lf 2105581) (lf 8191291221909447508030) (lf 2105581) (lf 2105581)) (lf 98965375664180)) (node (node (lf 55528894341157) (lf 1035926877187293236) (lf 55528894341157) (lf 55528894341157)) (node (lf 16174948497) (lf 720650713075810312) (lf 16174948497) (lf 16174948497)) (lf 3211559) (lf 117657073172566))) (node (node (node (lf 80999653353768227677749252) (lf 8855256894083166552088) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 62126769446959) (lf 1035927976699265078) (lf 62126769446959) (lf 62126769446959)) (node (lf 1892455) (lf 7305631311597431685142) (lf 1892455) (lf 1892455)) (lf 3539313)) (node (node (lf 47830836387863) (lf 819740898920677404) (lf 47830836387863) (lf 47830836387863)) (node (lf 2040001) (lf 963875880487796800) (lf 2040001) (lf 2040001)) (node (lf 141303419363537) (lf 7010528450110397169700) (lf 141303419363537) (lf 141303419363537)) (lf 864776894657298443)) (node (node (lf 10671579287) (lf 7084369473998944649260) (lf 10671579287) (lf 10671579287)) (node (lf 48933703852103) (lf 117656200757334) (lf 48933703852103) (lf 48933703852103)) (node (lf 3187075) (lf 1071984267951456326) (lf 3187075) (lf 3187075)) (lf 4832313355)) (node (node (lf 127005875298467) (lf 1080962874132201524) (lf 127005875298467) (lf 127005875298467)) (node (lf 135254830145686) (lf 1044931879700398088) (lf 135254830145686) (lf 135254830145686)) (lf 3375413) (lf 131948912345095))) (node (node (node (lf 1433739) (lf 864774698050256920) (lf 1433739) (lf 1433739)) (node (lf 106114751766673) (lf 1008911876090232890) (lf 106114751766673) (lf 106114751766673)) (node (lf 135805189808295) (lf 8191210135125922136086) (lf 135805189808295) (lf 135805189808295)) (lf 3408255)) (node (node (lf 18143619768329) (lf 1116978477548388380) (lf 18143619768329) (lf 18143619768329)) (node (lf 35738356244535) (lf 9150620994035402981440) (lf 35738356244535) (lf 35738356244535)) (node (lf 811059) (lf 7674737338654227218470) (lf 811059) (lf 811059)) (lf 1008900880973791243)) (node (node (lf 53328528744465) (lf 864785694911365164) (lf 53328528744465) (lf 53328528744465)) (node (lf 1712269) (lf 136347495776356) (lf 1712269) (lf 1712269)) (lf 3293449) (lf 963875882433953856)) (node (node (lf 90068884478223274941366282) (lf 98963160858676) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14899822746) (lf 8781587002582412951560) (lf 14899822746) (lf 14899822746)) (lf 3375425) (lf 1117024658043895920)))) (node (node (node (node (lf 89070240874630) (lf 7084324427007554584600) (lf 89070240874630) (lf 89070240874630)) (node (lf 6936768500368374268044) (lf 1116992771199549494) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 53332690018385) (lf 8191102043237306908684) (lf 53332690018385) (lf 53332690018385)) (lf 3424599)) (node (node (lf 11879456909) (lf 1008889886529028120) (lf 11879456909) (lf 11879456909)) (node (lf 1482931) (lf 123152416636986) (lf 1482931) (lf 1482931)) (node (lf 1941677) (lf 936833390794637338) (lf 1941677) (lf 1941677)) (lf 810731499300257803)) (node (node (lf 2214830107) (lf 963856089278496796) (lf 2214830107) (lf 2214830107)) (node (lf 12953575613) (lf 7114358856) (lf 12953575613) (lf 12953575613)) (node (lf 16577781975) (lf 1044943977012838448) (lf 16577781975) (lf 16577781975)) (lf 98965375451188)) (node (node (lf 11476967587) (lf 1116987273641803820) (lf 11476967587) (lf 11476967587)) (node (lf 14966972615) (lf 7010438362724686807048) (lf 14966972615) (lf 14966972615)) (lf 3277083) (lf 123154631229512))) (node (node (node (lf 9740205138888510980100) (lf 8486313005409049673752) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11879702699) (lf 100064014434358) (lf 11879702699) (lf 11879702699)) (node (lf 1859683) (lf 8191246158425383026700) (lf 1859683) (lf 1859683)) (lf 3457383)) (node (node (lf 12013723795) (lf 8855211860285916020764) (lf 12013723795) (lf 12013723795)) (node (lf 1499317) (lf 136347898544186) (lf 1499317) (lf 1499317)) (node (lf 131957436235982) (lf 1044939577892519968) (lf 131957436235982) (lf 131957436235982)) (lf 1080947482513244184)) (node (node (lf 2214846491) (lf 1080949679992946716) (lf 2214846491) (lf 2214846491)) (node (lf 56629748359235) (lf 8855446079352376918102) (lf 56629748359235) (lf 56629748359235)) (node (lf 69826438225983) (lf 1044957172092092478) (lf 69826438225983) (lf 69826438225983)) (lf 100064618414134)) (node (node (lf 10773348927598900822020) (lf 7896071253637961613364) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1761367) (lf 7305649318299359805448) (lf 1761367) (lf 1761367)) (lf 3162411) (lf 117656200593419))) (node (node (node (lf 11611021453) (lf 83567716024344) (lf 11611021453) (lf 11611021453)) (node (lf 62126769446929) (lf 100064014663734) (lf 62126769446929) (lf 62126769446929)) (node (lf 61029808136231) (lf 7305649325995941199894) (lf 61029808136231) (lf 61029808136231)) (lf 3375481)) (node (node (lf 84023517438318590189256710) (lf 8486322014807327686684) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 34638576050203) (lf 1008911876358930496) (lf 34638576050203) (lf 34638576050203)) (node (lf 141303419314385) (lf 1044939578160955428) (lf 141303419314385) (lf 141303419314385)) (lf 1116978477548142599)) (node (node (lf 14966579351) (lf 819749698637578284) (lf 14966579351) (lf 14966579351)) (node (lf 1477229061658452038) (lf 123152416669792) (lf 1477229061658452038) (lf 1477229061658452038)) (node (lf 3285391) (lf 1071971067906162768) (lf 3285391) (lf 3285391)) (lf 123151745237003)) (node (node (lf 1908903) (lf 963869283015376948) (lf 1908903) (lf 1908903)) (node (lf 66526963769431) (lf 8191210127429340741640) (lf 66526963769431) (lf 66526963769431)) (lf 3506485) (lf 136347495727115))) (node (node (node (lf 1695879) (lf 864774699795087384) (lf 1695879) (lf 1695879)) (node (lf 132504104607889) (lf 1116998268757737530) (lf 132504104607889) (lf 132504104607889)) (node (lf 9076843046387410583718) (lf 891795195497594902) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 94567060045835)) (node (node (lf 1261056276323049494) (lf 864776897073512476) (lf 1261056276323049494) (lf 1261056276323049494)) (node (lf 69823350956087) (lf 9150666030031676768320) (lf 69823350956087) (lf 69823350956087)) (node (lf 2023603) (lf 909818390100131878) (lf 2023603) (lf 2023603)) (lf 1116987274916986924)) (node (node (lf 87046200935750735069642768) (lf 94565114118188) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 5436465227) (lf 136347898544228) (lf 5436465227) (lf 5436465227)) (lf 3260685) (lf 105562176782400)) (node (node (lf 95668988559498) (lf 1035926877456089140) (lf 95668988559498) (lf 95668988559498)) (node (lf 1826911) (lf 1044957168468213768) (lf 1826911) (lf 1826911)) (lf 3522881) (lf 136348502573176))))) (node (node (node (node (node (lf 548869) (lf 702645109585575960) (lf 548869) (lf 548869)) (node (lf 26941055082509) (lf 98964503085108) (lf 26941055082509) (lf 26941055082509)) (node (lf 15101321431) (lf 8781325796003048243212) (lf 15101321431) (lf 15101321431)) (lf 3293511)) (node (node (lf 1140957193) (lf 1080947480969412632) (lf 1140957193) (lf 1140957193)) (node (lf 3959873587) (lf 7114129466) (lf 3959873587) (lf 3959873587)) (node (lf 16712016103) (lf 8191291199919214952470) (lf 16712016103) (lf 16712016103)) (lf 126452897726475)) (node (node (lf 10805780617) (lf 864776898818342940) (lf 10805780617) (lf 10805780617)) (node (lf 864796144030826654) (lf 117654858416200) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 8121147495) (lf 1044957170481479718) (lf 8121147495) (lf 8121147495)) (lf 864790093561856052)) (node (node (lf 123708011454621) (lf 8486466138791496826924) (lf 123708011454621) (lf 123708011454621)) (node (lf 6375989323) (lf 1117019159881777254) (lf 6375989323) (lf 6375989323)) (lf 3260687) (lf 1080969472745799744))) (node (node (node (lf 73735) (lf 774702705905336344) (lf 73735) (lf 73735)) (node (lf 8707709976289488437388) (lf 8486367065097252634678) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 53332287299617) (lf 8191120057635816423436) (lf 53332287299617) (lf 53332287299617)) (lf 3375457)) (node (node (lf 14027071633) (lf 1080947480969642008) (lf 14027071633) (lf 14027071633)) (node (lf 34638307581975) (lf 7114358842) (lf 34638307581975) (lf 34638307581975)) (node (lf 69826572574823) (lf 747685504979615776) (lf 69826572574823) (lf 69826572574823)) (lf 864774700399067160)) (node (node (lf 88521223397517) (lf 1008892085552283676) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115557105825) (lf 1080990361923141704) (lf 106115557105825) (lf 106115557105825)) (node (lf 25233924214) (lf 1071953475720118320) (lf 25233924214) (lf 25233924214)) (lf 1080962875676033076)) (node (node (lf 15235080355) (lf 819754094939258932) (lf 15235080355) (lf 15235080355)) (node (lf 62128917192777) (lf 1044917586049024008) (lf 62128917192777) (lf 62128917192777)) (lf 3244321) (lf 136348502523976))) (node (node (node (lf 352267) (lf 819738698957897752) (lf 352267) (lf 352267)) (node (lf 16040452267) (lf 9150548930943806783542) (lf 16040452267) (lf 16040452267)) (node (lf 7181492323) (lf 999876089399148556) (lf 7181492323) (lf 7181492323)) (lf 3539307)) (node (node (lf 1482905) (lf 8264952078723155656732) (lf 1482905) (lf 1482905)) (node (lf 2039991) (lf 105560230395968) (lf 2039991) (lf 2039991)) (node (lf 1974385) (lf 936836689329520672) (lf 1974385) (lf 1974385)) (lf 774704900767711243)) (node (node (lf 4228112407) (lf 810742495758942252) (lf 4228112407) (lf 4228112407)) (node (lf 98531217785703672605851654) (lf 1080981565830103126) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 17249018081) (lf 8191291226307494019142) (lf 17249018081) (lf 17249018081)) (lf 1080963975187660854)) (node (node (lf 56628540137507) (lf 9150449850652492824628) (lf 56628540137507) (lf 56628540137507)) (node (lf 52232641372183) (lf 747672310840082440) (lf 52232641372183) (lf 52232641372183)) (lf 3391789) (lf 1117015860944044039))) (node (node (node (lf 81605370723245044590002182) (lf 83569997725720) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 106114751783085) (lf 1116992771199942710) (lf 106114751783085) (lf 106114751783085)) (node (lf 131407277777123) (lf 8191102048734865047574) (lf 131407277777123) (lf 131407277777123)) (lf 3506553)) (node (node (lf 118209782210711) (lf 864776894657544220) (lf 118209782210711) (lf 118209782210711)) (node (lf 12953559221) (lf 1008911878103760960) (lf 12953559221) (lf 12953559221)) (node (lf 8892402629997261095088) (lf 1044949473765752868) (lf 8892402629997261095088) (lf 8892402629997261095088)) (lf 810742494416699403)) (node (node (lf 53328528793625) (lf 94565114003500) (lf 53328528793625) (lf 53328528793625)) (node (lf 1486230763019452426) (lf 123153758896224) (lf 1486230763019452426) (lf 1486230763019452426)) (lf 3514795) (lf 7114014731)) (node (node (lf 1908913) (lf 1008905279289163828) (lf 1908913) (lf 1908913)) (node (lf 66526963769417) (lf 8191246156226359771144) (lf 66526963769417) (lf 66526963769417)) (lf 3522871) (lf 1117019160485757030)))) (node (node (node (node (lf 548899) (lf 702645111867277336) (lf 548899) (lf 548899)) (node (lf 97318390292621) (lf 100060390441014) (lf 97318390292621) (lf 97318390292621)) (node (lf 14967038159) (lf 720652912099065868) (lf 14967038159) (lf 14967038159)) (lf 3162443)) (node (node (lf 3288473609) (lf 963853889852588056) (lf 3288473609) (lf 3288473609)) (node (lf 12282388643) (lf 1008923970718318650) (lf 12282388643) (lf 12282388643)) (node (lf 1630363545429098570) (lf 1071984264730230806) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 702645106632753159)) (node (node (lf 85231410240267290920763402) (lf 1035913683047874588) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 864796144030826654) (lf 123152013983816) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 8523800663) (lf 1044939578563608618) (lf 8523800663) (lf 8523800663)) (lf 963869285364187188)) (node (node (lf 8265006124671624773784) (lf 1008900882987483180) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 7449862223) (lf 1117024657439916144) (lf 7449862223) (lf 7449862223)) (lf 3227927) (lf 105562176995392))) (node (node (node (lf 1122439) (lf 6715425574329711493144) (lf 1122439) (lf 1122439)) (node (lf 7449485359) (lf 963870381587365942) (lf 7449485359) (lf 7449485359)) (node (lf 141302345490593) (lf 7305766414088694906892) (lf 141302345490593) (lf 141302345490593)) (lf 3391845)) (node (node (lf 1812127763) (lf 1116976278525526040) (lf 1812127763) (lf 1812127763)) (node (lf 12819292327) (lf 126450951569466) (lf 12819292327) (lf 12819292327)) (node (lf 61030076833871) (lf 765699903489130528) (lf 61030076833871) (lf 61030076833871)) (lf 1008889888475185176)) (node (node (lf 103914386186381) (lf 1035913683048103964) (lf 103914386186381) (lf 103914386186381)) (node (lf 141300197630113) (lf 8456585288) (lf 141300197630113) (lf 141300197630113)) (node (lf 16712130793) (lf 1044943977952362558) (lf 16712130793) (lf 16712130793)) (lf 1116991672963498036)) (node (node (lf 1351717) (lf 98960878813236) (lf 1351717) (lf 1351717)) (node (lf 16174948559) (lf 7010483398720960593928) (lf 16174948559) (lf 16174948559)) (lf 3227941) (lf 1035945568885194759))) (node (node (node (lf 1400971) (lf 819738701776470040) (lf 1400971) (lf 1400971)) (node (lf 1450033) (lf 1008906379203444790) (lf 1450033) (lf 1450033)) (node (lf 195719848542244) (lf 6051252714582900473878) (lf 195719848542244) (lf 195719848542244)) (lf 3441009)) (node (node (lf 30238247673875) (lf 810733703289798684) (lf 30238247673875) (lf 30238247673875)) (node (lf 1482905) (lf 8265105220901695832128) (lf 1482905) (lf 1482905)) (node (lf 202317723467824) (lf 1071944679627096096) (lf 202317723467824) (lf 202317723467824)) (lf 85770967138332)) (node (node (lf 10805829783) (lf 9150395803058917769260) (lf 10805829783) (lf 10805829783)) (node (lf 126457663250566) (lf 8855473100950141190230) (lf 126457663250566) (lf 126457663250566)) (node (lf 17248821441) (lf 127556637098054) (lf 17248821441) (lf 17248821441)) (lf 105557411708939)) (node (node (lf 12282290339) (lf 98962757976116) (lf 12282290339) (lf 12282290339)) (node (lf 103367511432038939215052822) (lf 7674638242969750470664) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3178801) (lf 123153758814219))) (node (node (node (lf 1433745) (lf 864774696171208728) (lf 1433745) (lf 1433745)) (node (lf 12953460909) (lf 1116992771602710582) (lf 12953460909) (lf 12953460909)) (node (lf 131407143526599) (lf 792716003695263766) (lf 131407143526599) (lf 131407143526599)) (lf 3416479)) (node (node (lf 7896026205551489900678) (lf 1035913683047759900) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12684992669) (lf 1116998268758032448) (lf 12684992669) (lf 12684992669)) (node (lf 974947) (lf 855775194571587622) (lf 974947) (lf 974947)) (lf 94567060275244)) (node (node (lf 35736342732817) (lf 7896071249239915102252) (lf 35736342732817) (lf 35736342732817)) (node (lf 1663117) (lf 1117019159478976612) (lf 1663117) (lf 1663117)) (lf 3211529) (lf 136348770959418)) (node (node (lf 58827831877675) (lf 9150593965840568942644) (lf 58827831877675) (lf 58827831877675)) (node (lf 14966939803) (lf 936823495189987336) (lf 14966939803) (lf 14966939803)) (lf 3473723) (lf 136347495776267)))) (node (node (node (node (lf 1204363) (lf 6641602569237720039448) (lf 1204363) (lf 1204363)) (node (lf 103915728511117) (lf 1035927976698921014) (lf 103915728511117) (lf 103915728511117)) (node (lf 6510338137) (lf 6272640659568023879692) (lf 6510338137) (lf 6510338137)) (lf 3342673)) (node (node (lf 5436219409) (lf 963853891597418520) (lf 5436219409) (lf 5436219409)) (node (lf 20669964338) (lf 117656200593466) (lf 20669964338) (lf 20669964338)) (node (lf 13355938164155175485482) (lf 792718202718519322) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 774702701744422923)) (node (node (lf 711654513434574986) (lf 85770363273244) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 175926223028272) (lf 1117015860944044104) (lf 175926223028272) (lf 175926223028272)) (node (lf 16712130791) (lf 7674737344151785357360) (lf 16712130791) (lf 16712130791)) (lf 1008905279020367883)) (node (node (lf 2617548835) (lf 1116987273641754668) (lf 2617548835) (lf 2617548835)) (node (lf 13893198023) (lf 6051207670890045292552) (lf 13893198023) (lf 13893198023)) (lf 3162395) (lf 117653516124171))) (node (node (node (lf 1122313) (lf 7896017195049270280216) (lf 1122313) (lf 1122313)) (node (lf 4228243495) (lf 100062672257078) (lf 4228243495) (lf 4228243495)) (node (lf 140752589668512) (lf 8781505939988143390732) (lf 140752589668512) (lf 140752589668512)) (lf 3359079)) (node (node (lf 1269907) (lf 774704902646890524) (lf 1269907) (lf 1269907)) (node (lf 16577388695) (lf 136347495776314) (lf 16577388695) (lf 16577388695)) (node (lf 69826438291503) (lf 7674701306558673305632) (lf 69826438291503) (lf 69826438291503)) (lf 1035911486239457304)) (node (node (lf 12684861581) (lf 1035913683316555804) (lf 12684861581) (lf 12684861581)) (node (lf 6644359235) (lf 1008923970986836054) (lf 6644359235) (lf 6644359235)) (node (lf 2105533) (lf 1044949475510583358) (lf 2105533) (lf 2105533)) (lf 100059450884107)) (node (node (lf 55528894275589) (lf 98963160514612) (lf 55528894275589) (lf 55528894275589)) (node (lf 1080987069898670224) (lf 8191075019440519381000) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 3227943) (lf 1080981567373705302))) (node (node (node (lf 9887580933094851559428) (lf 9150404799263056248856) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 35737416605713) (lf 100062672486454) (lf 35737416605713) (lf 35737416605713)) (node (lf 61029808365639) (lf 720658409657204758) (lf 61029808365639) (lf 61029808365639)) (lf 3359091)) (node (node (lf 47832447000599) (lf 7896026204447548293148) (lf 47832447000599) (lf 47832447000599)) (node (lf 16711688345) (lf 8855401031261475225664) (lf 16711688345) (lf 16711688345)) (node (lf 132507191877809) (lf 7010555471708161441828) (lf 132507191877809) (lf 132507191877809)) (lf 85768618082315)) (node (node (lf 12819095707) (lf 819749695013699628) (lf 12819095707) (lf 12819095707)) (node (lf 44535120453641) (lf 9150666042126304673878) (lf 44535120453641) (lf 44535120453641)) (node (lf 3195139) (lf 127556905533514) (lf 3195139) (lf 3195139)) (lf 117656804573242)) (node (node (lf 8486322024707295297670) (lf 1116991671688036404) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 135254360244374) (lf 7305766411889671651336) (lf 135254360244374) (lf 135254360244374)) (lf 3391797) (lf 131950455947364))) (node (node (node (lf 1695883) (lf 864774698452910104) (lf 1695883) (lf 1695883)) (node (lf 132503030833297) (lf 105559827677242) (lf 132503030833297) (lf 132503030833297)) (node (lf 9076870068535266394310) (lf 1044939577221431318) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3441023)) (node (node (lf 48930482233367) (lf 85770363158556) (lf 48930482233367) (lf 48930482233367)) (node (lf 35738356244527) (lf 1035933475868033088) (lf 35738356244527) (lf 35738356244527)) (node (lf 679987) (lf 891803991590617126) (lf 679987) (lf 679987)) (lf 94565113888779)) (node (node (lf 53330676293657) (lf 963864884029227052) (lf 53330676293657) (lf 53330676293657)) (node (lf 15906513037) (lf 8456585316) (lf 15906513037) (lf 15906513037)) (lf 3178765) (lf 963875879145439243)) (node (node (lf 783720904639398026) (lf 1080962874132430900) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1654938) (lf 999873890375893000) (lf 1654938) (lf 1654938)) (lf 3408193) (lf 1117024658312331376)))) (node (node (node (node (lf 872488965) (lf 774702703623634968) (lf 872488965) (lf 872488965)) (node (lf 8707709976289488486564) (lf 864791188845625398) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 53332690018337) (lf 1044926382410612748) (lf 53332690018337) (lf 53332690018337)) (lf 3178845)) (node (node (lf 14026940557) (lf 8855446045267516456984) (lf 14026940557) (lf 14026940557)) (node (lf 1548469) (lf 1080987063388209210) (lf 1548469) (lf 1548469)) (node (lf 1957999) (lf 127553684307994) (lf 1957999) (lf 1957999)) (lf 819738704125280280)) (node (node (lf 1946378253) (lf 9150548916650155622428) (lf 1946378253) (lf 1946378253)) (node (lf 12953575585) (lf 131948912345160) (lf 12953575585) (lf 12953575585)) (node (lf 16577781943) (lf 909823887658270768) (lf 16577781943) (lf 16577781943)) (lf 98963160465415)) (node (node (lf 12013838499) (lf 9150666019036560490540) (lf 12013838499) (lf 12013838499)) (node (lf 16040845519) (lf 7305586267904576503816) (lf 16040845519) (lf 16040845519)) (lf 3293467) (lf 9060515912))) (node (node (node (lf 83572548509830) (lf 810731502924365848) (lf 83572548509830) (lf 83572548509830)) (node (lf 12819243183) (lf 8265105215404137693238) (lf 12819243183) (lf 12819243183)) (node (lf 6913040483) (lf 1044943974596919308) (lf 6913040483) (lf 6913040483)) (lf 3359083)) (node (node (lf 1253523) (lf 9150359765465805717532) (lf 1253523) (lf 1253523)) (node (lf 16711606453) (lf 963875879145504832) (lf 16711606453) (lf 16711606453)) (node (lf 131957436235950) (lf 7674737335355692335136) (lf 131957436235950) (lf 131957436235950)) (lf 1116976279532273688)) (node (node (lf 2214846487) (lf 1116978477548781596) (lf 2214846487) (lf 2214846487)) (node (lf 47834058006599) (lf 9150593984532266614870) (lf 47834058006599) (lf 47834058006599)) (node (lf 1720444884563640414) (lf 1071984267414585406) (lf 1720444884563640414) (lf 1720444884563640414)) (lf 963870384875814966)) (node (node (lf 11611185315) (lf 8265006135112823734324) (lf 11611185315) (lf 11611185315)) (node (lf 52232775721031) (lf 7674584199774221926408) (lf 52232775721031) (lf 52232775721031)) (lf 3195179) (lf 123152013983755))) (node (node (node (lf 11611119757) (lf 963853888912834584) (lf 11611119757) (lf 11611119757)) (node (lf 11215908654132681342992) (lf 1035927976967716918) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 65427854647335) (lf 7674584207470803320854) (lf 65427854647335) (lf 65427854647335)) (lf 3408249)) (node (node (lf 84023517546408279848181766) (lf 819740901202378780) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1414164371814629418) (lf 8486511185782886891584) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 132506789224625) (lf 7674737337554715590692) (lf 132506789224625) (lf 132506789224625)) (lf 1116978478555529244)) (node (node (lf 14966841503) (lf 864785690750566444) (lf 14966841503) (lf 14966841503)) (node (lf 1477229061188665352) (lf 1080987063388242016) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 3293443) (lf 127558247759960) (lf 3293443) (lf 3293443)) (lf 123154631229498)) (node (node (lf 1450149) (lf 8486466143189543338036) (lf 1450149) (lf 1450149)) (node (lf 53332287348761) (lf 1044939576281907208) (lf 53332287348761) (lf 53332287348761)) (lf 3522869) (lf 136348770959460))) (node (node (node (lf 1433759) (lf 963853888912949272) (lf 1433759) (lf 1433759)) (node (lf 8855301943827497320592) (lf 117653516124218) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 9076870068535266164902) (lf 8191246163922941165590) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 100064618266635)) (node (node (lf 10330573015638421454856) (lf 8486367050803601473564) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 69823350956063) (lf 1116998269160849472) (lf 69823350956063) (lf 69823350956063)) (node (lf 1859763) (lf 936839987864404006) (lf 1859763) (lf 1859763)) (lf 94566456066059)) (node (node (lf 87046201075363972919787536) (lf 1116987273641525292) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 5436465223) (lf 1080990361923174502) (lf 5436465223) (lf 5436465223)) (lf 3293453) (lf 105559827677195)) (node (node (lf 1417261) (lf 9150620987438333214772) (lf 1417261) (lf 1417261)) (node (lf 69825498701911) (lf 8781650052977196253192) (lf 69825498701911) (lf 69825498701911)) (lf 3547567) (lf 136348771008632))))) (node (node (node (node (node (lf 548871) (lf 7895909108658213191704) (lf 548871) (lf 548871)) (node (lf 1351106279510458404) (lf 9150666023434607001652) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 15101321423) (lf 7010456379322219577356) (lf 15101321423) (lf 15101321423)) (lf 3408201)) (node (node (lf 2214731789) (lf 1116976278525247512) (lf 2214731789) (lf 2214731789)) (node (lf 12282405043) (lf 131948912115770) (lf 12282405043) (lf 12282405043)) (node (lf 16712081641) (lf 999881586957287446) (lf 16712081641) (lf 16712081641)) (lf 131950455947275)) (node (node (lf 1319065) (lf 963856087936204828) (lf 1319065) (lf 1319065)) (node (lf 105565935550638) (lf 1080981565829988424) (lf 105565935550638) (lf 105565935550638)) (node (lf 8121147479) (lf 7010555475006696325162) (lf 8121147479) (lf 8121147479)) (lf 864790088797028363)) (node (node (lf 123708011454617) (lf 9150548925446248644652) (lf 123708011454617) (lf 123708011454617)) (node (lf 7449731147) (lf 1117024657037197418) (lf 7449731147) (lf 7449731147)) (lf 3293455) (lf 1080969471201902603))) (node (node (node (lf 188423) (lf 8855211858086892765208) (lf 188423) (lf 188423)) (node (lf 3288719403) (lf 864791191127326774) (lf 3288719403) (lf 3288719403)) (node (lf 12986944728738332016672) (lf 8781415867995595816972) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3490145)) (node (node (lf 14027202705) (lf 1116976278525476888) (lf 14027202705) (lf 14027202705)) (node (lf 65424633159703) (lf 131948912345146) (lf 65424633159703) (lf 65424633159703)) (node (lf 69826572574799) (lf 8191102054232423186464) (lf 69826572574799) (lf 69826572574799)) (lf 83571943997464)) (node (node (lf 103914654638235) (lf 8855446047466539712540) (lf 103914654638235) (lf 103914654638235)) (node (lf 12953460897) (lf 126452293746760) (lf 12953460897) (lf 12953460897)) (node (lf 206716307161176) (lf 7674737351848366751806) (lf 206716307161176) (lf 206716307161176)) (lf 1080962874132037643)) (node (node (lf 12013887651) (lf 819754095341912116) (lf 12013887651) (lf 12013887651)) (node (lf 53331750363153) (lf 693629115311538184) (lf 53331750363153) (lf 53331750363153)) (lf 3277089) (lf 136348770959432))) (node (node (node (lf 614411) (lf 7084369463003828371480) (lf 614411) (lf 614411)) (node (lf 12819226791) (lf 963870384271835190) (lf 12819226791) (lf 12819226791)) (node (lf 15504007331) (lf 127552744783884) (lf 15504007331) (lf 15504007331)) (lf 3285391)) (node (node (lf 1482909) (lf 810733701544968220) (lf 1482909) (lf 1482909)) (node (lf 16711606425) (lf 1080969471201968192) (lf 16711606425) (lf 16711606425)) (node (lf 62129856716849) (lf 1044949473497317408) (lf 62129856716849) (lf 62129856716849)) (lf 810733703893778460)) (node (node (lf 6375596055) (lf 8264952087519248678956) (lf 6375596055) (lf 6375596055)) (node (lf 98531217821735768159698950) (lf 1117010363385938006) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 17249018049) (lf 1044949476047454278) (lf 17249018049) (lf 17249018049)) (lf 1116992772206690358)) (node (node (lf 10846928735012479320070) (lf 864790092957876276) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 103367511432038939215151174) (lf 8191102041038283653128) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3440941) (lf 1117015861950873696))) (node (node (node (lf 1187979) (lf 1080947480969297944) (lf 1187979) (lf 1187979)) (node (lf 132503030849709) (lf 100064014712886) (lf 132503030849709) (lf 132503030849709)) (node (lf 128108608643271) (lf 1044926383081701398) (lf 128108608643271) (lf 128108608643271)) (lf 3539321)) (node (node (lf 6715326495144419672198) (lf 85766739279900) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12953559213) (lf 1035933474257403968) (lf 12953559213) (lf 12953559213)) (node (lf 9445818464107209818288) (lf 999889283538681892) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 819749693805658123)) (node (node (lf 53330676293663) (lf 1116987273641410604) (lf 53330676293663) (lf 53330676293663)) (node (lf 1695947) (lf 1117015861346893920) (lf 1695947) (lf 1695947)) (lf 3547567) (lf 131948912001035)) (node (node (lf 1908873) (lf 8486511179185817124916) (lf 1908873) (lf 1908873)) (node (lf 53332287234073) (lf 1044943974328483848) (lf 53332287234073) (lf 53332287234073)) (lf 3359035) (lf 126452897923174)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8855139800492854706200) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 103915460059277) (lf 963870381587251254) (lf 103915460059277) (lf 103915460059277)) (node (lf 14967038111) (lf 1044923083875680268) (lf 14967038111) (lf 14967038111)) (lf 3195211)) (node (node (lf 5435957257) (lf 963853890255241240) (lf 5435957257) (lf 5435957257)) (node (lf 12282388627) (lf 117654455763002) (lf 12282388627) (lf 12282388627)) (node (lf 1630363545429098538) (lf 7010483408616565243930) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 702645113813434392)) (node (node (lf 10404098780955983101962) (lf 85769021095964) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 105015575691422) (lf 1035951066443415624) (lf 105015575691422) (lf 105015575691422)) (node (lf 8523800631) (lf 8781505956480817807402) (lf 8523800631) (lf 8523800631)) (lf 963869282075574283)) (node (node (lf 8265006124671624741008) (lf 1035922479141126188) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 14027448519) (lf 7305541231908302716936) (lf 14027448519) (lf 14027448519)) (lf 3293463) (lf 105561572507659))) (node (node (node (lf 1237127) (lf 810731499703140376) (lf 1237127) (lf 1237127)) (node (lf 3154468903) (lf 1008906378532159542) (lf 3154468903) (lf 3154468903)) (node (lf 141302345375905) (lf 7453340366678639755276) (lf 141302345375905) (lf 141302345375905)) (lf 3424613)) (node (node (lf 3422740499) (lf 83571340296216) (lf 3422740499) (lf 3422740499)) (node (lf 12819292311) (lf 1117019159478976570) (lf 12819292311) (lf 12819292311)) (node (lf 69826438324303) (lf 8781415878990712094752) (lf 69826438324303) (lf 69826438324303)) (lf 1008889885857349643)) (node (node (lf 10805813389) (lf 85769021325340) (lf 10805813389) (lf 10805813389)) (node (lf 9445602264933595480224) (lf 1117024657037197384) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 17249018089) (lf 1044946176975650878) (lf 17249018089) (lf 17249018089)) (lf 98965107228724)) (node (node (lf 55528894275619) (lf 1008905279020417076) (lf 55528894275619) (lf 55528894275619)) (node (lf 16175079633) (lf 7305631303900850290696) (lf 16175079633) (lf 16175079633)) (lf 3309861) (lf 1035945571099918422))) (node (node (node (lf 1663115) (lf 8486322012608304431128) (lf 1663115) (lf 1663115)) (node (lf 35737416622125) (lf 9150593966940080570422) (lf 35737416622125) (lf 35737416622125)) (node (lf 195719848542244) (lf 6493974572352735019030) (lf 195719848542244) (lf 195719848542244)) (lf 3457393)) (node (node (lf 47830433718291) (lf 819740897981153308) (lf 47830433718291) (lf 47830433718291)) (node (lf 2039989) (lf 963875880085143616) (lf 2039989) (lf 2039989)) (node (lf 141303419363561) (lf 1071984265401319456) (lf 141303419363561) (lf 141303419363561)) (lf 85765799510027)) (node (node (lf 12819112095) (lf 810742499382820908) (lf 12819112095) (lf 12819112095)) (node (lf 126458200121478) (lf 1035945570495938646) (lf 126458200121478) (lf 126458200121478)) (node (lf 1157561459784024256) (lf 1071965570348023878) (lf 1157561459784024256) (lf 1157561459784024256)) (lf 4832313351)) (node (node (lf 15503515811) (lf 1035926877187407924) (lf 15503515811) (lf 15503515811)) (node (lf 135254830145734) (lf 792708307113869320) (lf 135254830145734) (lf 135254830145734)) (lf 3211569) (lf 126450683117579))) (node (node (node (lf 1695889) (lf 7896071238244798824472) (lf 1695889) (lf 1695889)) (node (lf 11879686289) (lf 105557948629050) (lf 11879686289) (lf 11879686289)) (node (lf 127008828350631) (lf 7305766419586253045782) (lf 127008828350631) (lf 127008828350631)) (lf 3359103)) (node (node (lf 7896026205551422750854) (lf 85769020981276) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 864795044384964764) (lf 105561572802624) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 974899) (lf 8191210143922015158310) (lf 974899) (lf 974899)) (lf 963864887317676076)) (node (node (lf 53330676293661) (lf 864785693166534700) (lf 53330676293661) (lf 53330676293661)) (node (lf 15906463885) (lf 126452293746788) (lf 15906463885) (lf 15906463885)) (lf 3227913) (lf 8456192011)) (node (node (lf 58827831894059) (lf 1008905281033994292) (lf 58827831894059) (lf 58827831894059)) (node (lf 1818826) (lf 8191291192222633558024) (lf 1818826) (lf 1818826)) (lf 3522875) (lf 136348770959466)))) (node (node (node (node (lf 1335435) (lf 6715389545532692463640) (lf 1335435) (lf 1335435)) (node (lf 103915460010125) (lf 100062672142390) (lf 103915460010125) (lf 103915460010125)) (node (lf 6510338129) (lf 7010510422517748121612) (lf 6510338129) (lf 6510338129)) (lf 3359063)) (node (node (lf 9731940489) (lf 1008889886126374936) (lf 9731940489) (lf 9731940489)) (node (lf 169328347856932) (lf 123152013983802) (lf 169328347856932) (lf 169328347856932)) (node (lf 1974509) (lf 7453340374375221149722) (lf 1974509) (lf 1974509)) (lf 810731499300257799)) (node (node (lf 1286173) (lf 8265105201110486532124) (lf 1286173) (lf 1286173)) (node (lf 175926223028256) (lf 123153758814280) (lf 175926223028256) (lf 175926223028256)) (node (lf 16712130775) (lf 891809489148756016) (lf 16712130775) (lf 16712130775)) (lf 1008905281906409524)) (node (node (lf 2885984291) (lf 94566456524844) (lf 2885984291) (lf 2885984291)) (node (lf 14966972619) (lf 6124994647185017716744) (lf 14966972619) (lf 14966972619)) (lf 3195163) (lf 123151745351687))) (node (node (node (lf 40133852209157) (lf 8264952076524132401176) (lf 40133852209157) (lf 40133852209157)) (node (lf 7449468967) (lf 1080963973643829302) (lf 7449468967) (lf 7449468967)) (node (lf 1153045214564843680) (lf 7674737324360576057356) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3408231)) (node (node (lf 1466515) (lf 7895981168451274506268) (lf 1466515) (lf 1466515)) (node (lf 9076653868811560468630) (lf 8456585274) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 132507192058063) (lf 855771896036704288) (lf 132507192058063) (lf 132507192058063)) (lf 83569997447175)) (node (node (lf 846764701413228684) (lf 9150620974244193681436) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1630279) (lf 8486511197877514797142) (lf 1630279) (lf 1630279)) (node (lf 1941693) (lf 999903577189843006) (lf 1941693) (lf 1941693)) (lf 864791193073483830)) (node (node (lf 10773132750418740527108) (lf 1116991671687921716) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 5839151171) (lf 1044923083607244808) (lf 5839151171) (lf 5839151171)) (lf 3309863) (lf 1117010364392734806))) (node (node (node (lf 9887652990688889487364) (lf 819738703521300504) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 62126769446957) (lf 1080963973644058678) (lf 62126769446957) (lf 62126769446957)) (node (lf 56631493189671) (lf 8191075027137100775446) (lf 56631493189671) (lf 56631493189671)) (lf 3391859)) (node (node (lf 47832447049751) (lf 8264961085922410414108) (lf 47832447049751) (lf 47832447049751)) (node (lf 2039961) (lf 9150548936441364922432) (lf 2039961) (lf 2039961)) (node (lf 132507057856721) (lf 792723700276658212) (lf 132507057856721) (lf 132507057856721)) (lf 1035913685262712860)) (node (node (lf 14966579355) (lf 819749697295401004) (lf 14966579355) (lf 14966579355)) (node (lf 48933166964745) (lf 1117010363788755030) (lf 48933166964745) (lf 48933166964745)) (node (lf 3219847) (lf 999913472794493008) (lf 3219847) (lf 3219847)) (lf 117653516009483)) (node (node (lf 1368229) (lf 98964502806580) (lf 1368229) (lf 1368229)) (node (lf 1108007568553853078) (lf 7674701293364533772296) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3424565) (lf 131948912345099))) (node (node (node (lf 1302663) (lf 8855301930079440338968) (lf 1302663) (lf 1302663)) (node (lf 16174817457) (lf 1035933474257109050) (lf 16174817457) (lf 16174817457)) (node (lf 9076870068535266394278) (lf 7453376400973216923670) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3473791)) (node (node (lf 48929945346057) (lf 864776895194464284) (lf 48929945346057) (lf 48929945346057)) (node (lf 69823350956091) (lf 1116998268758081600) (lf 69823350956091) (lf 69823350956091)) (node (lf 1666396739890462770) (lf 8191246172719034187814) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 1080958476085461003)) (node (node (lf 53330676293649) (lf 1008900880974020652) (lf 53330676293649) (lf 53330676293649)) (node (lf 1941645) (lf 1117024657037197412) (lf 1941645) (lf 1941645)) (lf 3195149) (lf 1008911878707740736)) (node (node (lf 95669055742090) (lf 1116991671688265780) (lf 95669055742090) (lf 95669055742090)) (node (lf 794653) (lf 127552476348424) (lf 794653) (lf 794653)) (lf 3440961) (lf 131950456062064)))) (node (node (node (node (lf 2483101701) (lf 7895981166252251250712) (lf 2483101701) (lf 2483101701)) (node (lf 8707655931444491223180) (lf 7896071254737473241142) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 53332689952801) (lf 7010528436916257636364) (lf 53332689952801) (lf 53332689952801)) (lf 3162463)) (node (node (lf 10805715081) (lf 9150593950447406153752) (lf 10805715081) (lf 10805715081)) (node (lf 1482917) (lf 1117015860944044090) (lf 1482917) (lf 1482917)) (node (lf 62129856929895) (lf 7674584212968361459744) (lf 62129856929895) (lf 62129856929895)) (lf 819738698689216523)) (node (node (lf 2214830093) (lf 963856090620674076) (lf 2214830093) (lf 2214830093)) (node (lf 17248559295) (lf 136347495727176) (lf 17248559295) (lf 17248559295)) (node (lf 16577650871) (lf 936845485422542896) (lf 16577650871) (lf 16577650871)) (lf 98965107064884)) (node (node (lf 15235063971) (lf 1116987274044571692) (lf 15235063971) (lf 15235063971)) (node (lf 1712209) (lf 7674521149379438624776) (lf 1712209) (lf 1712209)) (lf 3440925) (lf 126452897726536))) (node (node (node (lf 1138699) (lf 8855247886883911794712) (lf 1138699) (lf 1138699)) (node (lf 16040468655) (lf 963870382527004726) (lf 16040468655) (lf 16040468655)) (node (lf 7181475939) (lf 8781541968785162420236) (lf 7181475939) (lf 7181475939)) (lf 3391851)) (node (node (lf 1286291) (lf 810733698726395932) (lf 1286291) (lf 1286291)) (node (lf 1581239) (lf 1008911876090298432) (lf 1581239) (lf 1581239)) (node (lf 131957436039342) (lf 891800693055733792) (lf 131957436039342) (lf 131957436039342)) (lf 83571944439832)) (node (node (lf 6375612447) (lf 85770363551772) (lf 6375612447) (lf 6375612447)) (node (lf 56630151028807) (lf 1008923972731666518) (lf 56630151028807) (lf 56630151028807)) (node (lf 1720444884563640382) (lf 909835982286176326) (lf 1720444884563640382) (lf 1720444884563640382)) (lf 1008906381149601846)) (node (node (lf 12148121765) (lf 864790091213045812) (lf 12148121765) (lf 12148121765)) (node (lf 52232775720983) (lf 738665111585325064) (lf 52232775720983) (lf 52232775720983)) (lf 3244331) (lf 1035951068658057312))) (node (node (node (lf 774704907479523466) (lf 1008889885857628184) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 11216124826914795126800) (lf 9150620988537844842550) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 13208400242012121219142) (lf 738672808166719510) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3424633)) (node (node (lf 84023517546408279781031942) (lf 8855256896282189807644) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1414164371814629402) (lf 1008911876761583680) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 141303419117745) (lf 891802892078989348) (lf 141303419117745) (lf 141303419117745)) (lf 1116978477548142603)) (node (node (lf 1318945) (lf 94562832302124) (lf 1318945) (lf 1318945)) (node (lf 12101460473106039095304) (lf 1117015860944076896) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 3318163) (lf 130857453863000) (lf 3318163) (lf 3318163)) (lf 6711361547)) (node (node (lf 1351817) (lf 963869283418030132) (lf 1351817) (lf 1351817)) (node (lf 66526426882121) (lf 7453376393276635529224) (lf 66526426882121) (lf 66526426882121)) (lf 3359031) (lf 8456536071))) (node (node (node (lf 1695903) (lf 1008889885857742872) (lf 1695903) (lf 1695903)) (node (lf 1466419) (lf 123151745351738) (lf 1466419) (lf 1466419)) (node (lf 9076870067985174806694) (lf 1044943975268007958) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 105562176487435)) (node (node (lf 10805780631) (lf 864776897476165660) (lf 10805780631) (lf 10805780631)) (node (lf 34638576148511) (lf 1008923970718318664) (lf 34638576148511) (lf 34638576148511)) (node (lf 16510632114) (lf 999890383050309670) (lf 16510632114) (lf 16510632114)) (lf 819754097288069172)) (node (node (lf 106113677910173) (lf 94566456295468) (lf 106113677910173) (lf 106113677910173)) (node (lf 6376005711) (lf 1117019159479009382) (lf 6376005711) (lf 6376005711)) (lf 3162383) (lf 1035933476472012864)) (node (node (lf 26941055131685) (lf 1035926878798266420) (lf 26941055131685) (lf 26941055131685)) (node (lf 69825364418639) (lf 1071984263790706696) (lf 69825364418639) (lf 69825364418639)) (lf 3162439) (lf 6346382606463792283672))))))
set_option maxRecDepth 524288 in
private def p22560 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe60128038821b010c08641c78052071a02bc04100ad07ce02281f2821f010c087434580560d12029c04100a50d1e015834681bb009c06e4365808e0d9202ac04100a9016602080588c53198431c461b8cc2186a2f1c6610bc51836330862e8b8b19b42e2400f8cb2003a2d6c6590b5915fe334857e8aa319a42a845fd8cd218322fdc5fd0bf517be2fe85ee8bbb17f42ee45cb8bfa172a2d0c5fd0b41189e31486268c1718a430546318ca2190a311c6510c75182632886088c43194431844f78ce213da30ec6710c79185633886348be317c430a45af8c4616ba2d5c6470c41169e32385a68aab19ac2aa45598cd616aa27bc65509ed0fe630e83f8801f156400745558aaa003a2a8c551001d05e6045802502f1184605680270c210906026824083f701340fd41f5809a07d20fbc04d03ed07e602681f881cf00bc07340ed805e03b2077c02f01dd00f6016803c81d700bc07540e9805e03a208ac04b02290d3e019834e869700cc1a54e178202385a6d2c5151b49075601881d482f305e401c4de1829a00bc07f8de09c4f082c2ec85c98ca21722712c2c90381365e2a68d969bcf0bac6e9c49b043935f62a286138a2e14c22decde70b7916de2a682e71aed0d4601983508b6317c430945958cd21652109c2290112374c10082128abb003c2ae85b684c301346be406580ca131c13041c9805207222c2c58500c9021e04385b08abf157c02b4e23919e0bec472426984d2020a2cbc5970ad5388632985fd0bf60c62307c049009e0de20e5c1cb00c91806300858d8cd6183a13ac2750105036e032858d01b538760a180431c39387e15280d89c3b02b415280de9c37007402b45cd8abe014a2c4c58900c915fe2bf806484c317341304ddf9baa072232bc66d0cae13da109c053042616da302c0250c0917462b785d08c0b007c01c458f81e6022c11480d9804a036431185b7038e00240018dde81b300942b9858f01b1072e30281ca8aaf003c03285570aa9170631185c09c33066c1104e17816605622afc55f00c916062c080649c2b08fc27045a59b6a0c620bcc5a502f1384e2b7857883e30b6c0f8423d847a0c2a708c04503e1383e17b83149c1b19cc2f4c66d0bd1091e0aa8247061515f62e082138c4615f202fc0490136084c02f4e0b830e10e26dac65f0bed1576311855c8bcf36d42f3465f8cc2197a2c3c58700c9382614182949c0f285c70382f306022be2703ca6705ee289a702c3151b7736ec2f34e039b8a0a4a700c3af09cd37fe28683fd0a8137f614182929bf705541874df9850a0c0416f466f8ce219bc6e64df78bce19c432d8524855f025c2a94159805e056415780e69be70a0c6f94df583e601942ab85bc8b7719a42dd45b58cb216d22d2c5a50adf19642b740df804e01942c680de9be70a4c0d282de9be319c42f34def8082081402b4ded9b8a14926f1c5bd1bce097a6e3cdc70a4915de33585769b5b36b412f45698ad219bc2a04ddb89ee376c3154199808a00a40cc8ded03e616cc33585bc8c0b378c2da45b18276046403280550abf15fc33485748aa7012402f40058b6216dc2a9855f0ad6181400245838b060192002c0050075180e32c86029bdb06640e440d98072000406c4deb80a609746f4c5771bcf19ac2e74de580ca16362c68de38cb2160a002c0050689193e013801f011603cc01c80650c9e15aa2cdc6470b3537766ee85b08c23050406c45ff8cd216c22cbc6690bfd156e03285970aaf19ac2c04007821e165c2cd85570ab616043088065000e0d922d1c5a302f5378605980e69bbf036401c858b8b163776334856a9bb719c432a4dd98abe16da6ebc6730c7f19b431f4dd58b6e01942af85869ba706640e34dd184ba36b603285cd8b9a193e334857e8ac7158c3274d758a06370c29f45e58a0635d2184c5030a490c1e184807d060d159e2b385e4834b36b42f341a38346069427f4dc39b8619ba6e7c5050a45373628185409b4f369c2f34dcb850637262938dc7852a371632e85d58cda17522b0c65f0ac217dc18a4dc38ad2196c2934dc18a220d041e34db182ba36c41854da58a8636926dfc5030a4d36f60ce801a9b7715a42f94db98a1e15026dbc175062d36d62b485f3062d36ce18b82ab0be6177e33885de9b63020420845d78bae0c5c2b085f69b5f19bc6d6c6710ba536ae14082949b5312941a08d488b27035415545658aca164a6d3c6710cb5369624085309b4715842f182aa8c2f19c430b4da19b3e13fa13dc6610bad09ae13d826b0105367e00c844882e3096c0b88318848309040fa4d9d8a8a14c26cdc53d099219bc33886489b33143c17d82a89b2f0b9c29c4d9586a62f9a082c02d013e041401e446780660e541a6c34d033f119c23584fe833b06740cf84fe9b27146c1e88d9180660e541a64d8f80660e541a5461f89c213ac11f839d01050646334861e831b0644035818c9b1b0e441da4d8b885e14e26c4c4290a71361e1e983d10a3636161c78d8380660d32050c02d014200f26c0c2ed0a7135fe17485389afb09140fb4d7b8a4a11346bcc65d0c5b19b43164d77893614e26bac5250a7e35ce32d8d718ce219ba6b7c50707c6149a6b6c5090a4d35ae12b84cc9ad30a1417982dc83ab068412081d49acf359c1ed83df157d359e55e83e51599359656b8ae307b22b226b1c34106b5) (q (ReplayFast.packedGroup 6 0x3bae019802f06aa31ec0798cbe9dd31ab41d286ba9acf0a046b34ee78a2e33ba772c033006200b41a983591781397e72f8e1c9dc700cc0168bf908b62f8a6b0c077006600bc6418d43054a116c69886591ab513466b084d09dc301ec03b8033005e0f542084edf806200bc0168bc518c603cc6524edd9dba3b7c3d583e70f253b7e1ee83e10f313b7635686a707b21aaa677c033005e0f52632c07b00d236941da44d185a600c42688cff005e321c6328ba300f201dc03482d7031e332407982c50d3a0a941868d3689a3319467782d305ae2e8c017803318fa0d5c03b8069031e134462b4cef85a631941e08ba301ee0b5c162803300ee00c467b80790d3a0a941868d2a974700cc017802d17ea2e8c1e08be498cb00bc01983d100f201dc01687ab18ca33bc5fa8edb0ee63b7435582c7061a2f2439e4edd80ee01a401680f102ea063c5da4edb805e00b45d182d505821aac39e80f517920c745da4cef85a633ba6d9c4bf08f933be017803307a21ee43d5807900ee1dcc6778db30d560b1c186873d05f631ca6d9c07700d200bc0788175031e315a677c02f00660f443b987ab00ee01a416b818f0d5605d407b8cc898cb00bc01983d10f7201e403b8031005a33fc5e38c6501ee1aac16a82c70ee60c3439e82fb19dd35162858d9a990b00bc01983d100f601a41da8d57190a35141ab83c10f25366e2528d9a9ac301ec03b8033005e104428b83d49a0b01dc034818f05d2062a5edc07b00d2125c1da4bc9805e00b45d182a517b517066828d5108b635822cec2fb1b72166e18a857b8bf619e2268c7990d4e05d43b8422780f601a426841438452190a002c005039105060a081431b6504360ca82370391025e04b803c80a701bc03684c280130b6c1008053021a0004004822680a716742cd85c10af607c400180528afb07f410081f51791089e113857c89d3009c0a3858681ff03fc07444e589ca14cc2744ed985420a941878bd69c770d9c71d4ed7830614a276ac12b1c9d3b4e1b1848c9da315241d784389d9f1974766c62d08953b2e28f84fe9d9310fc2254ec78a3e0f4a762cec50c42113427684f31c061492762c5d90cc60a5c27785249d8710ac71983f09d8312346eb853c9d7f147c1e74ebd9cb60a5275dc4a1087e398c2464eb989423a0c21f862b0c3a123275bc2ed093601741104eb585f60c5a326c60d0c993ace21f8eb1889a397e72f86329d5f175414b43f387f6013c02583f289a313441da4ead9ae214fa755c49d0a7d3aa632e8ea78baa3822751c4971d453a962268cd58c421762614c3010bc9080e10181ff18513046608820119a93a8e0278049075e0de22c9c5130b253a8616882c90191119623284fe9d370bac74d4e9f8932088274ec6310bd93a6e0df82229d33142474c4da39b4619d22b3c56705553a6615585270acf159c3334e97876a0de274ac04f00960fd2749c65505553a46024804b026d06a627684f1078d069e0d381a909fd154601481950aa10e1e1c3833108b60d1a1c2c047070a15fa0dbc195036d3a3e285853e9d1b0dac29c4e8b814605440414e898cde196a743cd5f1a02116c6a64e859af21492708c02f1c213a0e21f844e9d03132c73fc5630cc539f60c18d6c9c2300cc1e8457d8402014c2be8e109bd300846f44e7b99d6340c046838701b539e60268243010539de2aa856c9ceb17d418b40db804e036a2dec22704ba16f47084e73844e065c0ff81f29bd3081402b8de904bd39c60a980b901dd37961cd835081bb04f46f280dc9cdf09ec2fb4d0f83da12846874e6d9ae214f2735c6150c5539a62a385389ccf128429f47e38a86378a3e7c7cf0fc6399621f8e3f1cc7112c30686409cc3150c29c4e5f8bba0a4a72ec15f0869396e279844a9cb30bdc1704e578a9214e272ac3fb0a79394e14082fb0555394617285389c9f02d408a4e4d8bd609ec7044e4b87f60fc2724c4a10921391e28f80e107a5391629b853509c109d62a5853884cf099c13a4181830210da0c1cdb5062d06060c181810105082612b82089c87172c1054e4185060b8a71fc047008a38f621f84929bf7090c6fd4597808e0e1c2bf4099809202640414345868a165c01d4e3b881a0fba71cc1530172045271bc06f00da12fa71ac40507dd38ce05a814b02460452335c1ff032e19aa718c56b007538be02e813688e311b423884fe8893112427f414f829e0622716cd8b03190cb61618304864b0cb419285389bbb06543028ddd038d38ae08080c89c53056c07344d989be136429c4e1d887a113a70dc085003a00e26f5c2db028604326f1c4970a71377e05980ee9b2b0a0c16e4d93871e0d2a6b3c2930baa17d418a44d789b6135c29c421980da01ac18542178432085c29c431f863e14e22d1c57f0b45193e0fe864e9acb0a841824671833a0702336c4f70ba5087e05980e68437087c29b821a8cd7089c6f181f28cd3092c18546618132085c09985528c2317ec18b458b8072162c308465984960c3232ac5df0ba5194611486478112008410286468c9f045c2a94007808e001a323c0411bd5084e02082128abf01042af46438052377a0e5c02903950d36019834c800b00ac002463d827a193a31dcd9307a507c602281f08c7308d470e46359ace35922c7c13d0b1d08be0208e1a833308bc0cc462f86b2365201dc0250075) (ReplayFast.packedGroup 6 0x33bc28f82d10e7e0c341528d26866700cc0188cf51dca33ca0b2ccdf06b2337206fcd4706b23532005c45b046e160c301834700160cd419980df054e0a8c29184f70cb5037607a83c10d5503360b2841301ba00cc01680cd17c5059620984d10e8903362688745019a03740168bbf03c22fda066c0dd09a21d143a180dd09a20594066874500f601a40168bed17660ed45ed84db08ae341429c4457820e2eca066c1ad01ba01ec0348031005a03341da845709ba13540f444dd819a2f6c03d8069076a137426f84d10a7200c40198479005e00b4190829d04e21be41f28e8717f22e845e286850efe0e2c11b813d032a05dc321455589f20f5226ec031035a00b40f4445780f601a406e80cd076a0594268801109ba135c22b829d0191115e06382ed08ae1be226ec0dd02ca134406182d1070e115e1f2852906c2182c33243878dba05bc3c440cd82ca134403c8077006200bc0168bc3173e2fb41f283d90f6e33bc28f8ed90e8d02be11480230b02161c0a185551bb2117422b80af0162071c27b80cd0cb6148c35e4179867e0722043c043010d03763478165070e0d5c06e85290cba1994333862d0baa189c2fd842707ee07842688031005e1f940bc822709ba1fa42b68cd118be0a6426b858f053a0a8477a86c68adb022c0af8031005e008c00f856d1a06318c76f8369045a04f401c8cfb0b2e15aa2b6c56d19160da41c5845b19020434198c33106ca16342d9456d832a08a400f808b01e6163c01c82a30ad615b414a85ff0ab206ec77981c88fd300c40178ceb1a4a31b466b8369071608dc68e866d808e18f20bcc08b006200bc6418cfd19c603cc09e801f032a00e40bc856b062217fc3368315046a387a3f2c08b00f601a4018802f076a320c67e8ce301e604f400f8195007205e42b583110bfe19b43ecc1e51a3d19b60188cfd005e320c114858f03920a846b040dd870e0d5c347816509a201ec034803101ba0ed467e81e119c6007c0ca81e51a3e023411484590d7a00e46ee82d1058615ac6b085ff039111660188cfd045200bc641807700d203c40798cc50316063c08b812f0622191c62140dd870e1a3c0b284d109061f941a080dd0f6e1f6421e8cef0ff6140429e84559d9a19ca06ec38b093a1344344835700620d0422d845508b233f45ed84db09ba0da429c8ceb19f60a74116872901ba1af46828ede81bb00c4675808d005e318c01180f1020e329409e80dd1cf60a04058866d05290e1e26883870e8b0f941f386bd01861ad61fb86dc870f1a3c0b284d100f601a40198d43076a089c26e8d4f1a2e1ad41c38cbf020e341426b4387806600c467a808d046e00bc63d807900ee03cc09e858f0d7a387c15083868d6b14a4331860906b51a3e0b284d10d1e11f435a83e507b21edc36bc51b19dd11f61ab8d591aba0da423e8d548d6b01ec03b80331a961a66208851b1dc11a3e0b2868f09a201dc01980111a8e1a641f283e70d7a030c1b4811507e91a660198d4c8d1f0d5c0b2807b00ee01a46ac83b517b61a3c66581071a0a09d40c7468f86ae01ec03481651ab20dcc623808506d235541c1804717b60ed40188d011aba00bc6448077004603cc347834108b619f46af8d3909a614e42088ee10a3e3bf2347c6b501860fdc36b46018baa0a6223ec331070601ec03b845308220eec300834688f311f427c8478878f04d42a9434589ea13bc1e3416582ca0d141ac807b00ee10447764165868a0d641d2816501e23bac268807700d234140c7832b0a72125c3f487f30faa18e621f83a79d9e14a21d0c5030a7905961a2835902ca0e841d384d10c721af4294865d0baa0fdc34780c70d323824350467d854a08d406e46398066041c65f8033006233d40178c7b077601e403b8cef0a3e19f41c3c2d1061a34a21a2c16509a200cc016834507ca0f9c21286bd020e2eba1a2c165005a00cc5f14165874a0e1c31c84d10fe60d4c29486670bf60d541d083a702ca1a1c018802f005a008c5d08bc50faa0b4416681e503c20b0c1a28725179e2efc3a281b304520a946d6813d062d059631c84d1074a0e1c3f983530a5219942b2868706aa0e841d3807700d200c40168ee902ca2f1424481e503c2114c5e78bbf045206543218145027a2f645d98b97863a063a0b2c031005e00b45cb80fd02ca12240f281e108a62e645ca8bc9832a050a3a1c02d17ed0e1e1c3863986aa00b41a98bf6870f0d541a9807b00ee00b41c3841117e90e1e1d0835306aa3be42a584cf0c720e1c018802d17890e1e1dd802d0e860fb45fc838717d51d0e03c8077006600bc0168bfd07ae116c28f851b061a2f243a1438786620e1c300c60106c92e9e17b8dcc8c730e9c1d0835306aa3be42a5802d17ea01dc03d8411077601e4018802f005a2e845e28ee1174e147c31c830d17b13bfe17a82dc9dfb01e403b8ef69df3125c1aa835307420e9c77c8eec9df707942734ef9806200b45e2802f1742134403d807900ee004477084110a3e0eec29c829d1dea03240788107176619f45ec8ef786360c3233ec023054a08d433e80dc9deb0a7417480c305b11be637c872903661f62779c43d08953bc675485288eef06cc22846198c5a18621a2c777074a1e12006c5d71c11000e006800306891fa624b87e89ddf121c3da40cd81a203342ab4eed806600b45fa83551a95))) (q (ReplayFast.packedGroup 6 0xddc0a285cf0871051619a809306f60d5c1bb85cf006200bc0a28ccb1a023224691808b01e604f42c782291c3e0a8477e8d38828b0cd4049837b06ae0ddc2e78031005e051462a8c6d18c6022c14e81e10452317c00f8179067e300c1028009805e0cfc601803118c608a403c80770046004c76a81f5189631a409d81190426002436182a118e20ba41824179805e0d5c0188c63032a022c03b802300220bb476a80c9189603c4021813b0c0a15ac2ff81790afd0516049837b06ae173c0668077028a32c40f0808b01e604f466b86050ae2169c0bd8ed5192a04641b98c2a828b024c1bd83570b9e0334018808d028a329476f81e1027a334400f80390ae2169c0be8311062633b403c807700623b541828c930542162a0a2c09306f60d5c1b4814506e607f41c1855f008e31020a2c09306f60cd41d7833f0ada137c1bd829d028a161c1a0858304ae1c143bf877b090a06cc76284dc8b071c943ea857d83660a642b7ccd508a115b633d838384520d5c1b4855f181a31040f083830c7a304a2afc229011a0d5c011801d00ae15e42b785b5007203cc0f08ca1032a0f1c06881c686ef018c23e835706aa00c401780231ab233f46418d1f087214e40f0808d020e125c67184df003e126c1bb8c43040a19fc1e3437b866a024c0318033005e15b406f837b06b231e40f080f70872337408385cf0a72079468a849b06ee1a4c1028c3686f70ccc01980df005e008c63d8d43011e078421c8cdf020e173c00f8539092e079426f8d171d1a126c1bb82291a7e30e41bd855e8adb0cd4049806306e20da42b6853889bb1fcc12b8788828b0a74008860a80c700cc0318145039210a468c81e51aa1072601980df03ca34541ac8d16828b0d541ab814508521f646ac41459aba07946904063806200bc011808d00c60d541ab81450392355c6438d5d03c210bc6738cc906e6007c09e83c7188907262a6807900ee00bc2168429198a320c2c782a1054a0c34698414599fe10a467e4063806600c40318cf708520cca031c063045207240468033028a352c66f842903c2037a0a2c0f706b213740a28e1e89bb15142a6807900ee00cc2be830d09ba196416186bc89bb0b0c35f40638452072404685450a9a01e403b803300c6137434280f706b2377415082a5061a15f226ec195045202342c7867d0c7a1a2434583091ae636e20e4c033005e31ec63e8359085231e2031c229011a15142a4854d00c607242cb858309b9165e2a6807900ee00cc2cb868501ee387c6ee8d650af91a166a5842d197d165e019802f18a610b463e4583845202342a6807900ee00cc01783130afa0c34150858f1bba03e463d457d9a4e10a469544dd8f0a1e243c683090a06129c6b9853c839315142a4854d00660d647768381074610b43fb87850fe632fc18985e481270cd4019802f005a13742cb81c917c60ccc5f08b9d17ce07845dd81950afa15342a48545085a07945d78bcb01ea024c3428583062619f41d187848b0700b4019807900ee0cb61968bd48afb00b401981e1177600bc5ce8be1004610e408385cf0a72125c0f284df17963a341bb849b012a08a45ef8b8f06f600842afc2050cfe157a0e4c02d09ba00c401780230afa2e845e28bed17ee0df40f08bbf032a160c21c81070b9e14e424b81e509be2f3c1bb849b012a08a45c98021040a072433fc69301a61bba2c1c031005a2f140ca8bf7005e2e8403c8077004615342a48545085a07945d98bcf027a024c114867d17b20c3415081c70b6a160c344868b0d0e131c6ba467d845204f401182a50626071c33f8dd48afb00b426e807900ee00c4017835317862e7c5f883c10afa15342a2842d03ca2ec45e680f50d0a1a6433e868f0f111a6603c8077005a1e34347c31305860c345eb467d8122008c28183090cb635c429e854107160c4c33f867c8d0b1a9435f86bd0626196674483088afb00b403c80130872173c29c849703ca137c5e6837709361bbc2be8b908b9f041c008829d0262032212fc25f0ab2173a328c4990a710f1e1148195040a072219fc069078d07262af8057067e15e42da81c88c170ba416880c88c0f1424301cded1b55165e1b8833509ba0da42b68d888b1b08041028bb88b0f1ed43b982570ddd15b603b8ed507e9137e36b8ee709111376019802d17ea2f947088ba306a62fbc5fd81e109ba14cc29a854d0a9207943b987b517a20dcc12b82250ddd1376016803317ca2fd41a98bef174638440188bc700ee01a421a81070d560fac3db8edb031204c423ec3710a7111760d4845e866b0cd4066807b00ee13741aa835708ba1efc23e86d70822120c642445d806211746808cfd044e1f2c68184ab0f81137619a80cd00f601dc018802d09ba2fd45e2845d0d321efa22ec4d10f8e117422d85230cb639b43e54335819a1a0c03b8033005e00b419a839f066613746a68be318f60784047816503ca345c114835b197e3bac09e858f0c7a1ab470f82a107020b4469486591a9d0d6e03b80690066041c0c5818f022e04bc188865118710cd606684d10f8e0cd403d8069076a00cc26e835b1a9a181c30484d70baa198c14e85230e2613bc14a44dd819a13443e383eb07be1ab43d580c519de1c4c3e5851f06121cfc22bc65d068f17546d543358f8e01e403b8033006200bc6798c791a860fac1ef86ad0f56) (q (ReplayFast.packedGroup 6 0x16b40dc408b9b8614f2031c5610a51015e12b831880ab04cc29c403786b231ea011c2a50b1d00760ca81c6802707b46b4400b894a117a004c4a505f63a3a000c06307f63844018802f005a015c0048001003a0e24045800b179e2fb45d08bc5012a08a41e2868103c213a45df8dd9032a071c15082a517b2008c0098430804701dc0348145020e2e5a005c01d01160fec708802d06a60ef40058edd0f56041c0e4400b9c22002a00ec033005a0fec708802f17c22f8c5ce8be708360efc3d5800b886210cc29781070f6e0fac355400187f63844019802f0002002c1ac8c7901ee0efc35582d7020e1edc21983e50f55002e01980df06660fec0178d431a2e31ec047837f0452051c0f08165003e002c1ad8cbf083e1a0c31e400b80ee01a40198023086210cc2a681070312045c0978c39008208142e6400187f63844018802f071203341ab835519fa320c68f81e1028e0f14046800119c61a040788037032a11640a18431067614bc057400980ae018c1fd802f0046002c004801d06ae024c02a8c6d1912084c046837103c2362c62f8c55003e0dcc09f83c71805015603180570016002400e835701260fec70880551a460dc410980011b1603cc665405580c6007402b800b00120f141fd8e1104260152049c3fb1c2200c40178c631a02084c1e28054803b018c02b800b00120fec7088033006200bc00e8cf518c20efc1098cf900ab135c182401d80c6015c005800907f600cc0178023003a31ec6358213011a08a463f837103c2362c62d8c5306d2007c07c813f18ee00e41c2856a803b018c02b800b00120fec7088033003a345c1098371077e14e468d84db060900760318057001600241fd8033003a03dc0798cbf04260dc46c5401d8452002c0468063028e015c00483fb1c22036470f82a1054e0a8c00e83bf0d560b5c16687b71b8e1c3200ec0331a52084c23e801380f201dc2a6830c80130fec708807b00f201dc0348033006200bc1da8093003a002468b8c7b19ea023411484d7028e173c65f80f30b1e387c1508ef71a51002600e822707f63844049807b00d20ed403c802f0026135c2e78055011a037406d80f1006e05e419f81f5021a31546018c6904020022086c3fb1c220f1407986ef181a080465640dd87120fec7088031005e318c6818ca5078a078411686810c7a334206dc08d07f6384401780230002315409f81e106e6317c601801f078d00061c48023028e0f14340800080ab32c40f087e880030234114857f01b615ac0008038803b0fec7088093006200bc01680230022348c6808c8906d20dcc0468229028e35546238385003a07a42ba856b00aa0a7c01c811701e20322049c03306ae3b7404987ab02f610740838cc281270f641ef82d70f8d002e02b806307f6384406e800b1dba041c08683bd02f6024a086c033005e00b40be400b87f63844019802f005a2f3c5f18ba10712051c1e28bf70d0200b40188bc5005e2e840198be300f601a41da802309ae089c2e78bf91dc62ecc3d7809118ca002c3db40dd80ae018c1fd8e1100f200cc017802d0026084c06e8bcf17c62e841c48147078a0c9c26b810d09360dd42c386ef03ea0c845c9410d9c2200b426b87b50d0200c45e2802f174200cc5f180230a7204346c5852f0ee62ecc3db87b904b60c4c0058d74864f00b45fb80dd80c60fec10980571c220c9c1b883290a72362c2a280dc865300cc0168be6864f0fec10984d707f6084c7088079006600bc0168013064e2f2c5ce83bf065214e424d83750dde161c0fa8321171d0ca603c8077006600b4297854d085e1edc3b98baf07d60c4c19686aa864f0fec1098e11077a0c1618287b4864338942c64305873e0dc40f08373044a1bbc29c852f0a9a1edc3b987b91ad639fc18442138a6a173c21a417b80f601a41da87ab098a0f9477787b6821b153429c83230869015e031805702f604320e4c41d176105ee0bd853507f6384403d8069006600c401781dd0b9e10d40f283b509aa11e40e483571a0232246af83c508b61eba0e4c369006600c40178d5319c233e463f8cc31a820e3411b866c82f714d41fd8e1100f601a4019802f005a173c21a81e5076a13540bd8be302fb2e745d783bf083a1eaa0bdc031006611e41fd8e11005e00b40498ba1178a3b8c1e287ae812700b41de87ab083a2eda02bc0570219022e01680cd0e860d4c5f8405780c6024c194807b00f201a401784d903ca0ed40ee827d0a8a10bc0fe808b02f60d5c1b98ccb191233a402b8c4682f7018c1fd8e11005a2fdc06ec063005e00b41de87b70f722edc5d2830901ba197416682c30baa1c346d5873c811700cc0168be706e600cc0178cc319c231fc61e8057811603cc00f86051c26015a049c3fb0a72024c21a8bdb021903361ab80cc828b0fec708802f005a2ecc5f68ba1083e0f143d5410d849a00cc01681e5021a18bc0a281c917c105161ab8bf0821b1d0c0e480cd86aa3562049c53900f201dc0348107064e063c21884d9093609f2031c0cd066a024c1bd835506ae051403181e51ab1018e1ab806306e214e42e7810c82f3004417582ed0191043603c807700d200c4017832103ba07946748ccb1a02322400f808b01e604f401c856b0ae217fc2d3817b02f209f426a8d5f08b604320bcc2151daa311c08c8c9c828b024c1bd833500c6) (ReplayFast.packedGroup 6 0x390e0f68d889c3f147471284fe9baf375c70f4e3385ee2832714c2f3156d21f654f83fd1525109643e84249c4f26dc0f68a0285172e2c0f68aba85130a24145801a9c4b0a34147801a9c43130c2724e1f94f60c045154e1585ee150470682e09c072ad42558aae9be702fc00d4def85ee0c841704a0f85ee0bec5074ded85ee0b726eec2f310d5375e17d82f7143537562f186749b8b02dc27f4d1d8a0634726e1c06f00fe063a6c5c151082136266fe82f70349361e1418281142135e617b8374990314941848c809acf0ddc1d04d65873e057c21c4b9f83662e7a6b0c51b08ed15be2b782929abb0f5471483ce9aab2af450e80d510d93546513887501aa2b4a6a7c5030a1229aa6a3c06d00d60c326a1c999036627f26a0c43f091934fe17d83149a6712847408dbe89bf127c26f4d25890e14c2690c99d0366281a2c6c62d0b193476286850f148915c617d86110b9d0ec61fd857087570ec41d580828d87030c361456987f615a265ac4471969346e28d81788ab3140c2ac4d1983660a047584d1584ae35ac2118318992b0a0464a4d058b8a17d2109c21319f51eae2918d791d0519262878513167d16ae75686488b0b0bec25087aa880316142d584009a0703541f0834118f533a60d98ce899df0e946774cff845e36bc3a14c95836632521bdc37b19f710fc24745c7850233b2105c1b30b8e082a67cc1b31d6533de12b8cef9c421332670cce1062933b66db8ceb9cde0a52674c2811cbd339e037841099c3158c2fc4c658942319266bc4a10b9d33462858b029973095c2654c6398c639fc6e74cb5839e11ea64ec175063132567138292992712ac24740dd8a1e0372642cde11b0d320628289fe872f0e5c2084c7d8092013c03380751d2d1a9e00086a698f30d2c23c4c77888a127c247487d87d20f6c1f2887c95ff019c038818f1d21109621283e307d62bfa212c87f07be222a20dc41b1a66109465c441b883a106c65a441f996e34c420f8d3698d7140c6e44c6989420e822cdc59b0a7d3196740830898c712942644c6187fa0f6c04545c78b0e171a62dc4a1091a13b429f4c538682002a620c1b30a063102625c5030a12299a622c2570366359a362c6c5053131061848d7b0cba13cc7574c3783663b12609cdab12ad30464648bfd87ee27a25fdc3f711b92fe61ed83e516092fbe1fb893c97db24fc5b2c3f716c92fae1fb88cc97cb0bec6ff459782d2165a5f0c51d088e13fa5efc419062d2f6e1ef8b34852f09ec14b4bd19af2148a5e6cae317970fdc4814bc7888a1f2a5dcc51b09fd2e8e3df8e82973f3a9414c4b9793da2e461fb88ca971f0bec5918421082a2c9618b857b1b712c8e17d8d6d0cfa196c20c8d711b71278e255873f1bae3a3a2b0c5610a491fde17d8d668fe73a1476447e98e7e375c3ec47e58ce61f66255850b0a791f561fe853c8f970d041ef85270cc6188c22f47c7887a14146bd45ff875e17fa3e0c4450956137a305c49d0c16139a3dfccd505311ed670a84ea8f57166c2e747a180fa062237cc1b30df235b20acc27702b11e161d7843684f30ebc270426984f209a23bdc16f02d220da3b8c18708691d160d9874385020a4a39fc445095612322b8c15f0ae11c961c68dac8b2f0bec2cb471382160fc223ac48108e91c2613884ea8b4f169c50246118c2219e237cc2811c051bbe70482950502284a363c16f02d2225a23fc51b08fd12ee17384ba8af315e429346c59b8a14a2306c60d1d050cb619688fa8d5b1ab4361cb0d07d6225a356c3e507d2220234cc16f10191a4e1738e688d1f02d406446899c6610d21e3c089078d1a1e1f283df16711a161798e7c8d0700043d2468180021dc233fc16f0cfb0bec73e467b80021e82336c2430c7b0554185462f8a8a14e2305c24d063116962d285268bff152421845cf8a1e0bec29f457f875e15242bf41a5834a36522e6c2f70612369c6ca45b59c123714184437786ee19d22d6c4a51ae9169e17d89a68b2f175c6d5458d8c9613222c5c50b094a14f219fc1ad067d11d628a84748b0f09ec14c4583894212ac592457f84e2139a2bcc6010cb915d673783188ae3152421b456d9c82157e0d28dfc8ab33a2429344df8682117a24ac4450956125226ec2f7155112f628389e2897709b4112418b83162ca222cc4a11ae9115e2ee8294870b115c6b643838bba36aa1bdc6310cee14fa1bbc65f06110dd62528e8e86b7052c041433f849a089219dc5e91ad10cd617b8df286670004384432d82d621ca194c17510010c9e036806b03f6006408a426f84de0892190ce0d0a7d0c162528c288553140c28489aa8017142c005420384063042118c0211bdd06de00f81b683e308c40f840ff829a03fa117c2fb1b710216042822e846b010402286d90d8a08d436a42a78ebe0a8e02180451c8109060d9820a846b38fc0d98e430c89089e38c8e650e41084e21f8e62800b133473f85288007023400180048393147c28e834e8343062c593849f1659062e25284a11645037e0668bf10c5e2fda066c0cd01bd05f60ca8235038d05ee0ab8e4e82f313fc0b2c4470035022e281808a82b3152c2734145834209020a1c0b902b104ce176812f8a921942086c4bb010212f206ec4a50a7e19d42f18629055213cc23040db8ab216ca06cc18b1b2e0622057c505087a3b3c29240938af2)))) (q (q (ReplayFast.packedGroup 6 0x369c6b44bd18092013474d4bb5802e2ed253bc2ed14ed1d1e3a3822e976b09c40e04b998a6a2bfa5cac049009a14cc29a822295eb09c42714a778092013474f486f850633aa405c1d104e2126424181e90586025c1128535014213aa403c4991cc1115e76487f30c6613bc22b47fb8a0e1f7220fc3f5083e0fba3eecbd11d911ede1bc83631d75101e1b3840707dd087617581bf0439154617b85511c9d021670980848f1b027c01e464789e60a4a1d4cddb08950df61be83a8830714240c144e1908206cc45340958c8e1382032c09500c91e2628e82b68f030a0c0f682e286770cec2fa477f849a1a923b9c3f502f60fba3b4cbbd06ae3372302c08d0c09191e1ce8ec484570c4c115864684bb097430247558a3e03841ea47518a061fca2d9c301050a0b72118c5b30aee08c23a4caf514ee0c045124245848a07ea1c7c38f06a113d66b482f31c090f2e27a83ca8e8f15ec75a473d8862029421a42058fba1bec0d9872c81270084102809304611cde39b80f901e631b239bc73d1731134639b80f909a11cf607a8bce8e6f2efc07a8b948e5f371406445d188fa10e212ec5d104b91ca60598e2a8b7b0d8c1f742df850a0b7a20fc157022901961168064832f065c0ff85bc8837248c405817511f908362a2843882a7106c20f405f80be08340d540b98172054a386c0ed00d600f21cac39506a11c16382817502de201a382c86f02d623e237fc6ff15ca21ec0b589048dff1bfc495816911411bfe0ba816f10251b4608086cb816603aa362c505095614f2355c4fb07a51936264864d08950c0e31186768293052418186aa836306c46fe46ab812a0dfc6e846a5887e18843188ed9089919566f882de8c9f143c32a45c78a1e368c6dc4575824a052c08a8011013107c66f5864f03e1154677c85f489a303cc62f42f585ea0c521c5c2f10ae90e1e72682de86870a0c63540038f321d4400183870a42134428c851706863b741c580c31dce0f743dc870d0d42171a1c5c38700220b5c06443878ea21e641c5838707ee1b421c3c79900060e1c1ed8ef50f32000c1c383e50a3e38441fd87a90aa21cea1c5c79900060e1c1f487510d560e2c06186a48d571e641f483db01861aaa1c5c79900060e1c1f4851f1c220fec1c5855101861a722a8c2fb0cb10e2e06186be870f000c3a8879906861ca42a8841d070e0e2c3fd87b70a3e1d1c3b486bd845e1ad66d78e088aa31e6435a87510686000c3fd838b0aa21edc1fd851f0e8e1da4117868b8af6393a1c5c79907ba030c35e400380060e2c268868287171d4400183430f3201e403b83fb0716154428c8517061a3b743dc82fb0a5a34e22a8ce110f6d0e2e001879907763b7c3a8800306860b5c28c879907fa1d241dd807700d200bc0c78ee702ea035462a43438f321e2426885170715000e3a8800307f60d0c3458e110ee50e2e3b983fd0f190d0e3cc80030832140429386670bf6000418b838b0d161cec28f83430aa11a2e3cc800300023b821c5c38b0a023bda1c5c0030e5e0fec3cc8033005e0ff41e8870c8007000c16185010a4e196c6b8838b0d161cbc11786fe8d171e6428083f70006030c77b86ca87171d4428087051dee1cda1a1c2f70ea9000e3cc87510a0201ec03b8069006600c4016818f06861a2c000838b1dca147c3b9841100051a863b982fb0e790e2e3a8852105b20d0c03b851d0d161d44034818f0a021e64045800100f601dc1dd8411006600c401680030efe12ac3c040038ab2022c11c8175194e33045da85a507163bac001468b86861d44352855905ee1a821a1c5210ea20d0c16c85518a3e1ee21a1c75100d201dc0c787990a0201ec0198031005e00b41dd8ee50a3a1f9c3c684110e5e1a2c35f81750002315c6538cc1176a16940678343011a15443624ee58ea23b6e29082d88ea31e647728edb0ea20f6c1f287929def0a046e447519dca0afc28085270cba17a40008ef702161d44000873a9df317a47774ef780f63b6c03b841107e13bd600087929ddf0a0c16f4eed882e1322775c45b01153ba60858df89dcf1afc1fe86aa9dcb0b4c3414ee187fa1ea276fc7fb07fa1eda76ec73d07fa1d2276dcedb0a2e1a0a76dc51b00021e7c73fc001015e1e72718c54b1bc51d463d48df90ea12e762658e7f0a49154600f85511c611e660008798806f00dc5ce4ed999f606b40f5821c8aeb00cc018802f0a3a11ec27e82b68abb069c0fd43c7832a15740be4231811208c207fc0b301fd050601583c6827704ec0a042738aea3822132c27304ca020a76ac2eb1aed3b3e17585389d9b0bb46bb418383061492762c23f1d1533ae6758e4e9d6301f403f84be9d5f0bdc2cd4ead81c61e6e1ea8e6507a51ac60eb82b68d531ac41f283e90d511ac635883eb0f353a961fd84349d2f0bdc422430b82ba0c2a23dc51d08f53a360618afe9cc7398c57e420783da081a744c40507e13a161a08b569a0f07ac08582e099a707fc18a42038406341c60f820519a5013e027801a92a30bec17b89509d030e442084e7d82260fc263ccd6118f139ee0f682dc82a7054c0744e6d9c4e25322ebc5d7052539a67708e10872f0e5c1fa4e658736360a2c7cccb17ee348c644858f1a010a2e145899e9ca7143c7294e6395760bcc5364e4f85ee0c5a32ac7430caa394a088c11107e1159e28185671b7d) (q (ReplayFast.packedGroup 6 0x269c7128d1a83870b4c501825b140227ec4da82bf134e281418085ac8337066c12241a3800a27a41f283e702c7058c5014173934e2814287800513d21c7c39183110b4e05cc1fd83fd0346277c41e82d902ea145c18b85f70be6178c6b8853f001212744fd8485038613f41fb83f11192044c68d41c389fe358413f81c282e7169c50289a7045e19e42fd857b000a36dc4f4415787f628142818058819f36341c8806b0821016602c8a050346033c500825b000a27a441e83bb138605d44e1800513d226d43458edc819f274402c800513d2068c41e83dd074a033c5018d6f0cba198c32d86650c5a182430b8627084e27cc1b0844b01e613c41e440cf93a200144f483a5098a20f41ee83bb140a1c74390839d082201ac09c815102b6055c7588d8d198a320c64d8d5b02e605ac067810f094e12a42ad439d93a200144f483a5107a0f741ce839b072236a44fd84851ab1169617688068b0300145fe405980b215ee0d1883c8aef12746b3430382de1d1a0d1c00513d20fdc06188c880b301640d1825b8a9600144f483f71bc60ba446441a38346016400289e9140a270c0ba825b0606280a12dc17507d2169412d4303940a0b144d385a71649096e0ba83e91b7e022c332849d0c4e13941cf84268347016424181a3090e280a0d1c9d1000a27a41f289fb1b9e19743168ef313e5058e16a883c80b328040b189fb13be2814500800513d227441d2871f0e460fdc46480c3107a0f9c0d18485140615646df86650c4e109c0ba80588397072c4da41a38186146c6ac8df310f602840ce81a303d1058e00289e9140a35141d289d0800b058c501800505ae096c41e4005880a001212dc16314060b144d383031b3a121412d430382c6280c28b830313bd0c962428d9c860727440b18a03000a0fec1928a010a2a28144fd8341060627ca12dc9d113f600144ef825b1bca340a221c2850b250bf628682f71c1e15ec2a0425b82c6280c002815b1bbe0b1c05980e883970c044d34163940a00141fd86591e0a01664e189b506020afc4d340059e1228142a28a030a0615344e1832514021c8478789d113e63c541f5830918c6001432e86630cb6199c126825704a6096c31685630bbe17ec26484a702c6016472d8d990c862f242218d7a80b315145018a050612199c2fd816313f6269c0e8894b13a2151450183eb0a9a270c29a85330e3a1c842c081cb0aee3c440b488c900b2017411281e11839058e2a689c3140a058c17e83169e2b3c3c78a883d064a3c242a28a03140a15344e18a0108261c7439083090cc6196c33385631ae217ec26684c904a6096c25382c3134e08bc200813f1d693c5641e89d105863c242a28a03140a140c1ef85230cce17ec2a689c30b4e0c5c0af8f138aae10ca788ccfd085e3292787c32514023c242a28a03140a15344e183090cce17ec78784c71c1e26d2787c545140628142a689c31e0a1792786c6670bf6393c4da4f0b894a142c2d54f098aae10c2782c2f71369155e1b483ee81a7034c06785568b4b09342d24325864a17fa3c2cdb51c9d0e862a48784864b0ebc2a4849708723c145018a050612280c0af83fb0cb6199c6b885fb07421274273824d064a0c644e14f07887a117a782c4970a921c7c39183af0872121c04a4f038366397a5c1cf03170612ac5c34f03894212945bf44d5970a2e3424f8b8a87270e4c26a4f01888a12ac2304efd881e044277cc44703f50c0e21e858b0606002a2c6c4a10b1a3b22728c54d1ca116ae2d584c88c9b12943264095812a13aa6fac0451be93bde2028e891c6a18ee71c863a990b10c464284349deb0dd422ac43d08a93bae1ea80b31ab9070e0e18d989dcf0b044b546478602259a07ec1b30c5a1754323844c804b009c01280fc9dbf0bdc6df85590cce106476f4ee5884221ba770c2f70a0615442a085590cf2108476fc5fb1c9d15461fd841907e2042c2a84edd93be270c4da8ed985ee37fa135c26b0a960652762cd9f01912bd62a18af48adf0a0c2b7445d8a22185c30a845c9d3f14440d484629d3700cc14447a180da1e8274bc4a119f539a653f817514dd398e1798301159531de0f68c769c67123c74e82dc9c570b9c3284e13858a2942702ca0f143d37ae2048110847308cc11c8caa9bbb055c1fa4ddb892e395a6e8c2f302d2060a6d7c7431b5e173a6e2c1691dad36b629480fb0aca19926d3c271093233861d784ea95633384265411585d20452326c43d0c9921ee0538d8c85b7042c16d83f506c6278a423c49f099116be0488dac8acf0c0414280d507c6159a2b9c1ed0b65027604e85528007000c734447385d209d20dcc84710f60bec1808858832b0ba4197403b832a007c01d81b90b5e15ca237c46f08e613fa26ac4d50769298605d84fe8077023c01d44699c9a3bba232c46908c9087624c82710439137626e8aec8e931d2455882f314c1285652d8aef05e62aaa4aec95d14460c0453a495d85f60bdc50949538e920bec17b8a1492a325444a9895d060225ca4a8c95112b60bcc4b4487b908e377443d4847908e215a6d1cdd71cc533ae6b68a5a99bb28841808a7281cb03947634cd1976a088a423ce97108d330617b82fb1421329e17d8e32952b2a5452382f315b131b60b4857098d7272c7048a7e98bf14346684a7782ea21ba00bc01703822ed453b4c579ada) (ReplayFast.packedGroup 6 0x24f4041843f1d820d8c6ee83ee80730bb449b82eb05da232c4798e0912260bb44948423083210842e986170bb20b9c481817702ea1b6c36f82eb1196000c48e83411b820edc1dc89310c12188470e835f035e06d473b8038870f0bcc2f3880686ef1d547328e468687329c545430585ee040a133c0911be9053629a843108720fec0af874681cb102c0724103862e36d418440d985da14dc04f80d8817710d4081814d017506f60658e22823f06f400d40cb8f36241418088d081771cf40c48434816f057c75240038a6a169c17382ed01760bac001851f016e047c0658267060a0fdc7708b8f119d0c163ea83e507ee230a133c0cb023e0b9c17582ed0176000c28f80b70c4a099c1fb88d084cf15e431d40cb823e0b9c17582ed0176000c28f80b70a3614d413380cb14e6288431d83d106ed099e17382eb05da02ec001851f016e146c4f380af13c9032e6c3826711d6248c46b8305124e032c14a42679b0e33041338a99015e2a5a133ce0910de174c08d8654823f0b9c17582ed0176000c28f80b70a02047c4f78d871b8d047e17382eb05da02ec00185010a3e02dc5f583f711ea24541f28dca816f20f46eb80b713da2a7c5718a4f1b0e1af41fd83f102160e1a05bcb9117960fdc321855111e5000e08f887707e202ec17382ed05d620f400186ff019202cc05b83d5081a099c49588cd11ea204c14183e919da3724178879b0a0a1c7c49c426786860fdc5508e090baa17d418b82f105e6399438f8a5080070b9c17582ed0176047c41e800304ce103648283f715c9099e17582ed04ce24ac46688f511c638243cd82830a1217546e484211ce9099e175826706870fdc4f7426787ee2a845288e0905e6174c2ea8df10bea0b7c08d8316823f21dc1f880bb05ce0bb41758267179a047c20683428c8723cc46586bd11c110361fb88f31dca232a1a1c3fb13da2a7c49486bd149e000c390889e800714d4001411f87ea0bac17680bb07e20fec40782f70a6a0db408f83f711960a0c35e8ced11c2000c408411f93da24a4437811b023e302a133c40d04ce0b9c17683430c4b0fdc4724343881a099c17382ed068615e61f2840f87ee23da1a1c40d04ce0b9c17682eb06860fdc460440d84ce140c17382eb14e626f46e582e705d6099c17688770a6a0dde53983f107f60ddc55f800307d621c21bbc9bd0506288414a83010cde174a133c87707e20fec17382eb04ce10341bb8624881b099c17682eb081a0fdc46183e51dbd10361fb88be84cf21dc1f8840f081a0fec1fa836305da3a542bc83f71dc21b3439188ef11ce0f94045849d094223c424182668af321dc1f883fb0c8621dc1f883fb0af2330432c457990ee0fc41fd82ed07ea0d8c54d87e9153229fc28182eb0a6a000c42f83eb011615e425081ad10162a7243bc2ed02f60bb471c83d2907b250c1fb8b66901f2a7c1fb88f2833333c40cc8d0c900f0bcc16f47d587ee22fc76f88c08f370bdc17988e284cf14d429b8266817714d405d86128f0b05bc72747719ae23a3a05dc4851c76360c05d472391de1fa447640bb8a2e0f5416282d71aba02ec6d0472182d221ba133c26709c51c7e23782b68d571e146df463b8a1e149e18085590a4e0fec32e83f10bd23ba2233c15f10dd0f46176810b060237e42f786791b720fec31d83ee81970bec28785350a6e174c2ea8d710bbe17d4117853f1ca60c541fd849d019609341f784e30d56119c1e8471d890a3642001c0030eaa1dcc34cc27f1b210c9e193821a80073a542d3800309e1016602c8adf124a05a444d4689913a21dc0b7880e8c7718ec1f846438d6a2e9a313c1ad066918964d789bd174e27ba2d6c95d1429169e74484050d11160617b8eee8af70c046dc455b8a12140c52344fd9a3a144c53644f1817a006a213c50b1e01105e2438af4872714343ea40a7814e0e4a1e4c54d0ee10e762a58e2a86c3150c69242d58a0e1f2a044c0891bd109fe1468be084b7363c6c98378848b042405041738a8a10c20abc0bf02c9016602c816b02ea23fa02cc69910e900162bd800500b2055c5028a0313d2270c0ba83e91e1a14a2080c39f0999016602c8543140228144e8825b13f6055c4e1810107f609140b9410180b2150c5008a05000a27a41fb88c913a2055c4e180c3107a05d41d28101084e18946b8822f058a269a12dc00513d20e940ab89c3094a142c78285aa839714bc6af41638932360202cc163039628046f18059026204ac1fa8369000a27a40ab89c3018620f40ba8101198901666f1800513d2055c4e180c3107a05d408084171b4a04c44fd8cc9140a142c02c41cb82c600144f48ecd1296055c4e180c3107a05d44e883a519ed070e179844282c70014608410182c6277c00289e913a20f9c41e81011402055c4e182c702e5040628b8da502021e6a0b1c00513d20f742bd4157800a27a40ab89df03860f6c1ee81628387055c4ef8a05000a27a41fe81c31406156412d81ca848b001412289e884b7096c5008a050386280c00289e902ae277c1fe808b094a27ec2868059048b1c7c39183f7119239f40b28e1e83870b5441e81c30582269a0e1c15713be2814286800513d20ff402c82a101aa0fc47388c86834703546d6415782ae068c4e8415783860b4c501858111921c7c3918a0502ae36fc32e85e9136a39f41f8810b1bf2))) (q (ReplayFast.packedGroup 6 0xb2c3cc891511121c8c1fb865b162e177c2a684430f3b169c585479b96422c7461484a11635060e1f480c70e761be40c186f90f330c243c9c6590cba1dfe1fd85e90e3f1c4c16f418383061b5e32e8722830717a416f89151596046c0c143e9818e1cec518871f059621243c986d707d21dfc5174793946e28ec6df865d0d42394431f849b12aa28d43b1c1ed1d2d1c7e46986f9143a031442481690e3d1cee54380c70e761d8c165885b07d20f8c53f8a7d0eff15342d3476395161be42f2875589422a1239dca0d0a122a045438a8b1b7e1a4c32e863f0e761be42a68ed512be2a143d58d3303fe3a5a39ec54d030a06520d1c4a103451cee22c8a848e471494184850914751c7e51d8a390206287237cc343143a0d0c7318a6e86870d0c1798ca714751bb66388bd901e632da0fcc1a703f10b961728de28dc30b946ed46df85de378a36ec1ed19f51b6e1f18a7c8daf28e41f18a2c8d9b18ac30e8cfa8d7f38244d046bd922620141f489088d770fdc58a46a791ee0fdc55f46a191a61a761fb8a2e8d27239c1fb8a7e8d0707b471e424980da092401e81e8831301bc03f818889a313443418ca101ee3132341c4d117511a061418cf88cf7275441983e3139119be58f888107c62c0232ac1b30add190e506895f0df226b230fc1a70425183630685ea86b70d6c4ea421385da084a1adc1b312f90006000835a8ba300046de411f8002047a278c00109e1055e0008156812b000404a4269800209a20c0c00103010596000816484d7000413545798002387a132c00104c915560008d1a809f000402744df800237ca144c00105110eae00083aa897700047124179800205e2254c0011d1511fe0008e788133000404c413b8002187a041c0010105006e000801a801b05a4006410f862a07ac1268eb6815b0a1440382f31d3204ec18b80ad0236043c2ca83f8882f06b425d43d1858a25521c5c2c514190cce24d8692861b09b431242138936017411141a38ac61dfc26541778932105a04dc09b04f901ee3258cb880f30f440bb40778296048c0c4402d94c203a2000c02d05a60002008c44509bd00060168011000201a60c2854d05d21742019c3e30345004601680111d410006016879900021a0c16882bf05921a9c39d833307d20e12018c1ed042500be5d58c4f01ee32c2016c001005a00c43cf802f090a1e92017c001005a01a403b87930f5200cc0178e110aaa0fec23f40778d021ebc70883fb0fce196417b876280d319ec28380010fe61e72018c06900ee01e4019803108f201ec25f4077805a00043cf4069805a01a400084830f3d01a6016800100d21ea4016864300021a0c353879f00ee0f8c36b879280ef00c40198479093a0004340840d1aea0e2c39d4069800236943cf402d80021ea403c80770d7a1b3401685430a62146418685170c860004340802f0d4e1cec3c982fb01aa31d2016c6bd0d9a0b1434e86550d7a1b3403c845300f61304321807700d200cc018802f095215e40c78d7d0cde00b4633845b191900b603c8077061a00b407b83c117ba1a843dc466f806600bc0168be701ee31fa32ac6bd0d9a01e4229807b098200bc01682c50d3a195433780f917491a7603c8077061a114c03d84c10c861a0435d86bf0d3a129417d8d3c8cab03d407986548d9b39fc34146bd9cfe0004341879d059e0b140f281e106661cec1408e5f03661bb4312864300220322337c02f1911195e1798cd31ad11956018802d1dc62f12321c2c30002190c16b87a48c87190c16683328c870004303873a897312e4639463b849a1896176805d09360892308cca5054a31522ccc5490b3116fe1fd86588b3312647674579806600c47434577897231c223fc033006215dc23f455b86be34f22a9c4a307461322245cd3d1a5e122c686455196b607b454b435b80960d6a032c38100c9138e020804718111356283855a897312e41e283bf1a5112e669583c11a6d12a66678cc308b632a205dc5450a2e101405d83d2891f149432e863f173a07fc24744a787d60f7c448443191622ae457d8a070e422e321dacbd3098e2fc20dec06b00fe0ed2065c1bd019623d2206cd6d1ae6173a1e8c3bb084a2c541ee888686bf2e0c26a4335808a010461042678a920ebc2758379013600e20f9c61106e905de212889316120f9c59e4061877a0efc63740398aa60de2007c2ed126200e417588cb11e60a0c36d86df05ce240c001891d0a6a14dc0fe826704e20ebc27584e71226120c24e89370a2210f41a08f070c6e18b42ea85e90cae0a4c1db83b9035e06d400781770b3216fc7648eef1b2a043c03081f284cf0bb449886db11e60b9c48182eb1196000c48e81fd12820cd40d789430a1a382417b85d30baa35c46f885f50a7e15047338d951c9e383c25484a7027e099a19ac2ed05ce240c17588cb11e6000c48e89431bfa174c6b8850d05ee0cd42a083138216392a01cc2ed00062474173890311e624a401c86791db2250a01cc2ed00720b9c48185fb062e05de47982f7128500e61768929007205dc17682eb119623cc70482eb05da232c49888f305ce240c4a0835f035a17642e985631be2108c266824d06263bbc6ca810b03d60fd41b6821a86bf0a0c759893c82ef0bb449889290dba1b84001891d0a6a14dc241827109c613ac4a1849d096e12e41d9850d07fa) (q (ReplayFast.packedGroup 6 0xc240d18662830f0b2404582bb0a42061c24d8bd101820aec144801b039e155407584d5032e0fac1ef888d0fe6223a0cbc3071912340469c82a50b5a1f74703408b8576022a04ac3af092e3a8c04a408b859a022a0a5c3f70195022e1648349032e14842538187018e135429385230cba18fc2a4848308b2125c13c8ea304ce190c24e84b706c609a42d3808b07f60e840a583f08b4f1ee46a08a6688b3135429385230cce17ec32e863f0bd2152424b827904ce190c24e8363049a11642d38d75100a0c046a08a788b4f22743dc44598632116418a452789aa0fac1ef888f1096225440f885d1bee15ca253c5490b4d0d260638349032e135424184250a4619742f48307031a34e466581b901961bfc0b58169023629cc6fc8a2088b3237c0dc43498a3603047758e9511cd065e16682bb0592065c29083490306129c41e80c71a9e149432e85e9117611645148853143229ac17b8dc488b3353c3ee8d4f1712149c55941978576065a1a6ce950aa9065e16684590a42060c45b87ab0592135429186670bf6065c1a684d50a46199c2fd852714f2201c4b247ab916e0b2426a87b90f561f7453348df82d2032a3d5c5230fba1eaa45bc3df07d6225442e884b103e22344478285060207b4250843f1c651eae57c86670bf6196c2ef8807116d11660628348832f36fc32e863f0a0611642508d330b5a254467d82590f56095c0f68196869b285c46f89568693146c0608eeb06920b24473806700e600f413e829b053e11bc1a681e891cf3a6c2aa48e597f6293246fca2711af095c70748b792e625a441581c31311201e12b83151a7e38a23d7c30108850f2e06a83cb0b251a163d7880705e61a1408d88b708861ffa468c4a10725225e44b83f7101110ce0918432919f228c4398cd711511036250840c9177237c49d88bb1202004c47848cb8a9a382a464c8c707ee2792461c4a116dd22d61fb88a08e93254c3a448918a0a22423dcc7b914b522766a08af891330bac24c821d037e09c40ea822503d20b3404b48918a0e1424520487f880a321243dc3f7149521de5dc84470acd21c629081868fa7295c3e987d703fa15645bc483d96e2295c4c98aa70f5e2baa205c40b1909202e2f48aef100b25bc574857314e91fa647d8921164624ca3f3c3f715b51e9646c83f71491156617d840d0f4a15623eac49d04f11ee65778b75132e2aac3d7c1ed18ad1e962588d6d0cce17ec206838d0cfa34fc3cfc13f0b5d108620a84208f3b02442004793831210ca156c2ad03d11cf62a68d7e863f164439f431b86360c7a334c9af05ee26f220dc51f1d590ece20d816902de22621d6c3f715b905560aa866881070ecc1d680828db709e424b86db04cd1b862a48da68db7127476946d79686260c547878113b51afe762872e8d7b2fe458846bb80d6339a33fc2431df119ee00182228cbf111c27844119bba104204ac5ff012a3b4231dce5d062d09e62a4849704f116fe2a486428b7b0fac585459187f616f22b3c0c1003511ee6fe8e6f1c1d074e0e9847a883f0934178873c87d306b410942e5835a18ea0c1c183030e28e416587af12261aec2a58a89050a2ccc180850f163e0fa41ce85a7110e25f458480d50dc2275474987448597061c59987931226107c54441878f5e060c32f854b0cfe061c16585670d261c7c2e983f705ca31aa2b3c1830f5e197c33f81870b22152c2b3871f07d2169c2e98dab0dc219ea2b3c54b07d2169c36d885a8597060c3d7865f0cfe061c2c8890b11ce159c35e82cb11860e7445a87450e3e174a2b3c3010a9616fc2b34643892e33822c8cdbf0cb61c7c5408693073a1b843214567879220142b38c85120d061e33f81830cbe1ebc48a87b90b22152c3ce83e3030e22222c8c54b0b4e2c2c1f488890d7e03542c887d501f5061e0c38ed08d7f17546d582c913ad1a7620283d28cff060c32f86d70baa28342a582e50d7d197e3d781830df21a7432f879f0cfe1a4c35385090f4a040c0b4816f10fe1f9c1fd85410ce617540628c6a8fcf1c4c6fc85e90dad1e964848103083a196233fcdbf0f4a19fa3cfc69d0a121be42a4879f050a1f9c2ff83fb0a82171c33985a70baa35540628dab13711f9e2a4810302be16fc21a479f94de1f543cf87468cbf2a2c48a865f0f730fdc58b465f95961f5418b83870bea17dc3dc85d50cbe2c2c6b78889018a36ac4eb469d947628344698a1d0d3a1f9c3ea8e4e8fcf17cc6b8879f174d1f560af8ed08f73042c744467f94de239c33f8a7e8f5f1e4c0c187a985d238c23d2c71f0cb5108621087468f3f0fec2ff435b82be0d6a3cdc2ed1c5d0d6e1fd83a08307060c5998a3915120d6c48983f7162a107c2a683e90b4e221c584877f81aa0a14180877f0b25107e51c8ac90e3e174c142841f02d2221c14a80c513a90d6e0c18b1f14722ccc063879313aa2a2438f85d31bfa06b4186835a8e3f0c046b88df10e3e36e23bfc5e10efe171a38fc3fb0e3d1e4e0618723818e0b6220fc74706260e1a1f4c54d0792061c0bd843906d20fd20c1c1830f260fa41428723083d0fa61f48793941a181c4d6472386021e4c39147998e2637e239dc5b51399107e2848dc713ad0fa651d85b51341060e1f480c70e76060c3cd87990602245439183f70cba2c5c31f854d1daa25fc59681ed1c7a03041b1841e8f33) (ReplayFast.packedGroup 6 0x1fcc0dd8b3507ca2c020ddc3df161a2f94590416182c2068e062802482db10fc1d441618a12149432e85d50fe6068a045c0c3004b0094045816110a20fac51a416183e20eec284808b03aa21d429286670bf6196c6b8865d0baa1adc35c8025037620340fa8413115e3ad42e7822f1a7e05840b6838d045a10020fac89b07ca220a0ddc0c7037507c604581d5004a09bc44141d583aa00941f5808b0a1207c429286670bf6243c1318b2c83e3022c56241d58116142406386030009022e04581d5109a1fcc281885683ab00941f5808b14621d4451d41b78fe6115c28189aa834736ac4df408b836e022c28481a30a4a197432d86670c5a35c42fd8ec911521164117835b1d69071628487f2836f022c0db85090fe6225a0dbc0c701161424292865d0baa36ac3f988388347022c28487f310e5022e01283eb10e100ee0b4840a804b00ec01285290cba18b452a8033000a022c7798a5c806714a432e85d50c5a3af2012c1a300663bdc01241a38a5200ec019865d0c5a03ae76487a48077071404581d5007603ac0d185090a46199c2fd81f10cb635c405781b683e324d44558263170106de5b88b6900122dd20d1c0eb03aa00ec28485230cb635c401281b70a9232141fd822f034506de075803b036e075606381c480770714075808b0075071628480eb0a4619742ea81bb9b5600120dbc0590cfa2fb20c8c3a5108d03b633489ee81d73b6c01280c71dee3b6c07680c7015603aa076c025018e02ac47d8ef70fcd03ae196867d12660fdc5b040ab8a121f72049c6d11911019603288f8811b36ac4ed406587ee2b32012c0250067148439140258a420b642538033004a064443d80af0f4900964388033011a129c44885230cba009403282890fcd01960db80af11f50096019808d031a0a4401284a71122148c33385fb0cba18b40ea81f51d920cb46658319062e076c0f381e1194a2ecc65081c5054a007c0dd809318aa16a460680eb01da39c403285bb0b2a02ac0358c9103e232b20fac18d0766332c0ed86cb0759075644887dd0fd106de48c84b712590236290818d004a129c44885230cce17ec02c8ccb091207840f281db03ce13146508cb1194a2ecc046866b195a019462a8d51062e0a9447240db87ee2932032c0eb01da006403e81f48067009425388910a46197431f803300ca036c2a481b7143a288c5128a1f087e1f2c24e83af092e3bec36d41b79122148c03281910cce17ec32e862d036e21c422285491d92213451f83af092e05a430582d4836f213c3a48dc48323236c05788d881b7224429186630c46197431688711d921032032c8dd10a2289c0b48a670d56285a019c025094e00cc03288910a46197406d880a80cb2244291865d00ca17a406d81911042004c43041919ba205a433e8aaa81b722443ee40659122019447b88fb11fa23e421f87cb09562412032c8910a46197403288710a4619742f480db0ffe004c40140db8a46196c30b85df0cba111420985e90d0a23a41a080d505aa0f2c1e684ab095a0be4201819107f101962f488b9002623b2019c025094e00cc01dcaf1015e2ba2019c8910a4600cc33385fb0cba17a401d88ab104a228c3e3865710c900ee6e88aad015e2a92019c65b0bbe23fc406891b038623ba012c52105b20d24138849903fa129c44885230cba18fc14881bf043a0bac0f581d5044a025c12f8599031a0094019887b0a4e32846588ca5176608a40db80db003900ce46a88d9096e234a012c4a71122148c1a4827105d608740ea81bf018203ac148825f0b321264112809709c606340f581fd0cba18fc2938ca1196232945d98c5504520a940128ed704b900961a48599031a06fc17580c101d6129c44885230cba18fc10e81eb04e20a440ea825f0932138c2938c551962226401981fd0cca159476784cf09b613f401d8ccd004a33140688e3f00c9149e2228c930dfd13f60b486111b8900ce24c82eb018203ac26281fd0a46198c27e803310261a34348855889fb23ec48284ab0d4900ce24c8ecf099e13f406a8033191612ac37f44fd922e247c382867c89c7196c6b884e3075b06341d683b30c223b5a271c923127224645f288fc84bf12641128097098a07f4097818d00b232846588ca5176608a40db808d04bd102e4808175124d00ee6508cc503b6079c6528bb300760d541a78cbe8693148416c8871094e224429186630c46102c1a4840d94ae294c52a8011147d0d2643888910a46198c311865d0c5a3b2452e8a63148610f46298a66865b0d24363832d15b5102e43884a71122148c32e862d081a3b242908489018203ac64488910a463544271840b01aa02bc455440d9122148c331862309fa10345738aeb00222b3a206c8910a46196c6b886630c46149c3e9840d00222dba293cb41168a00245a444fd925e228c5748dd11549138e0578b7c8817196c6b88b4b00122d4a1e3c50709f90396072840a81a7010c2714027804e034a0a0c029078d00860108140896f0f7c3fd425d811a0972008c5110021129e0458eda88b3233c45244418882112a1a4c8fb101205d449043298ef60ca446242898c5a3b22137c3eb07be223a045c2cd0115016e24d805b04dd098e0b48eb4830f0894111826303f5022e0c3808b037e0794175849b044a1894133c36d0ee5068e457893f14ce2be46e88ab6832f))))) (q (q (q (ReplayFast.packedGroup 6 0x17f65ea835317ad0d466f28351071e1e4a118c22904620072270c4e11051179e0b489168b7b12945ba40e98cf237fa016c02d1b3e03a22d6cd4510c516ae24185be8b5309fc26f42cb83660b2a0adc0b902b60e5a2d3c6731d5516564bf81b313ad1646144863685770aec5c2443388662e2a2c1c04d009208822b3c07d00fe130a2adc0250553017c15444fd9cce105e1448672855313f424d8d9701b613f4154865d0c5a3b2424d805d000a105c30044fd81b601a427e451b86e21cf227ec4fd05530c2429485250a1229441f28a3a833334b422d8cf081b7009402f80db0552146c28481988a371fcc2ad419983322942154c5b70a36156c15487f28ab7036c2ad849b127e365c5b2455b800a146e06d8c370c0e256a06dc5030fe60c2432d855b0a36036c1fb871f1535146e2db851a8ab70c2432d88ef0e3e237228dc05f061213f632e85d50512001461b8c1289eb38743b8862a89bb10f462943c787760f1a124c23f0491136e02f8670898f33543bb424b84960cba25bce950af1013e02783ee88df1ecc1ef87a288cb1a1c35e444d96a60f7c596444986ee0f5a201c40307c60f7c44444038b7a22521ebc41b0191056e0ad83f0810b021470d433b89c61be41a087488617153429c42eb8d9a3a0a167c19d08910b360b783868107020c27242bb9d0a2cca02fc2bb00bd0806125820085970d04226429f89ba2dea14ec55b16e50a6e00d80b307a50a2e6068c2b172630646018023186108765ba8b6f01ae2d22100c63d06160fc20dfc52104ba19ba073c3af1df609e2068c0251b45017e02f80d10a92125c14e853881a30b2416780251b46017c166829f01a22d9c14d81eb043a0a2a068c29f05920b3c0128da300be0b340738b63153e293c3e28b5f113e1f242878285037e262c10e81eb0b6613d41bd85eb0bde17a425884af0bc619e42fa8593055636e418b80d10f3906fe142850f0ae607b42f585ef09ea0dec2f1867904aa093c2578593055636e4068840081cf0a7c16482cf004a368c02f82cd01ce0b2c0df82eb04e2126410e822503d60174012820102ea0c5c2fa85e90b660fdc47042cb85920b3c16680251b460a7c07380c7004a0fdc49e881111c222f40ba85e70ae5039e14f82c9059e0094166876d10d2286c0ba874707ee0fec1fe88f30ae239f45498efd0a4e039c28d88e707ad0a7e16482cf004a031c5e6429b957622cc53681750bce35a2100c81110aa0cec3c2419987ee238a0b2c4fd19823372060c4b7018205d449440c190f212dc4814081810203e407a8b9a81032eb407b8c5080bf0b3c16484c705920b3c166805f03ce078c0ef81d9012e0a6c14e803d00ce01b46a38e3700b611e401284531b4607dc43b8d8f0331017e063846b05920b3c166846508060b2c04081bf01820a6c06f849b17a221dc0b2856708de096c02f81e88103119416582cd059e0b2420182cf05920a7c14d80c101be080443b81650ace11bc040834a8807100c597891315922ccc51c8b2b094231b2232c2c900490b2e0f081e5059a0b3c164829b05960c1c06080251b46160c43b816508ca11ae1b4877288cb119427f846b09b6123a2c1c04d1bce080226dc4db0aba0f845aa8b5709422d422aec8ad1162128445944ad895a20420ccc48b03310a961528b92898f04340128307098d15667648ef311550806012807300ea15620ccc2010331156e55481ed1329131e6d184c68ab312fc02683070fde1bec3b687fd0fea368c68745279c062aea226c43d08be39ac22644fd95422b941798a5089c72a547028301141e29c226dc4db06a60d645f444db97e60d5c6a444cf97ba34d41aa8d2c898f12242ad44b782d605a457142019a1a344c1008c32895b227c0b78878894f151476a448f9a622f641aa8d2888b320441fb889e88672d8c1fe8b50884b127c4614397872e0fc2206c3f712610a961528c42880b331c1aa8cc286b7143c1ad4349979e347c1aa8d16810302040fb81aa854b0d641aa8c3880f30d2403c418b854a062a1a4c4250691100e438888687f3332c5fb80f319110f2e5df8ce306aa337a1dac3b517860d4c5e043b586ae0d6467943b3978a33d41aa8cfc854b068415243ad87360d2a1d4c3b517fd0d6e25085aa86930d241f383d911250d2644f83e116790c666af8d23098e356217cc50d0f810a962c18b3084c72fbc5b1418b83162cb212fc51f01c21a7212ec3eb07be22320facb2107d622a20f8ce351d12101477b8369086507be28184a1091d07561fc85fd06c907160b2857883771894109823b0ab906de39f85910fb1068e089801a81d73b6455140d78a0e2f1a045c1ef1dfd009601280c50116035c52a8c4b14ce0014184865d0c5a396c6e340d7804a0b3406b802501d6030c77b40eb81d6022c51f85070a4a19742ea86ef134903ae04581b681af0094166808b004a035c06180eb0f4a115c4d140eb87ca030c35040d78a52197431680c301d5023618083748117068c04586070009022e012808d0116031477b80d682c30134024822281af1424292865d0baa36ac3f988c8815b1264026804919a20882046c1a3011902ae17c80d7055502360dd850902c2149432e85d510e202ac1ef81c5011902ae20985090a4a199c2fd865d0bd202ac30380ad136106ee04581610376181c46441bb8c721424292865b1ae2) (q (ReplayFast.packedGroup 6 0x19cc14489e4828f143418886310cee19a429f411f887e2792019ca7f0eba2a5c08f8a9f0ab6051c42f803307be13c45468019051a0d341bb403380be2a5c4d7811f00662a7a0a3c05f152e047c54f8a7f135e0fac019411f952e017c4d782c5028e0b5c169811e82b7000c6bb41479532017c1698aa114e626bc508815b028e2a720adc64300110526779862d0c9618ac6b884a506ea19342c580090292132a0a3c15b05a6017c4d78a1114e62a6c0a3896102ee09c40cd88eb1542165c16b885e828f10fc02f89af0eb21d6c0d981471541056e2ad8a9e823f29cc42f851514221d740ad8da5153a2a840b28c450b2e25844758003017e137c24d805d023e069c111415b90be284454680d502b612140b2830718e916be1f0865689870dac1fa4417971a0bdc57d4017882e2562009c833002620fc00b8837074a210c2618838802f005c0098545064a0b14416883b107e210c169883105f607cc6b28f0a864b14541924013802e001441c80130fc5005e00b88408ac3150c28b8d24802f005c41c44c38b1a0012018c4a10061005e29088431082005c41884b1857e0aa200bc017108112be02f89d4891f00142558a0a88bf017c17740758a1614445ab407380e601d4261442792ce267c17b8970882f180c52c438989361a22198c2770b7d05f650483090cba18b40028ec913e9004e4218013095620ec6d28751108105ce2ab81728027004c40083f7106e0cc40be88311086005c1628840866305f441881f1106a20b4289884305f60cc20bec3891085004e29a82e91d9a20c440a882f0dba191431f85ef0c96004c65c882d107e0b140be43899072001421f82e7102a20bc2b082bf10590cc620b853e861707b424741ef85ee123a0bec843108205f441884971ace0fec0f783a106460c2a0f7c83707ee11cc400417d8c9e210200bc311004a0a84002850306121974331865b0c5a18fc3118d7110723a0c21f8017107612ac2138e8f0fb2117c39f817d07120cc200bc005095e2054184865d0c5a20e4741843f03de20fc012851d06121974002863f095e20e421f8483002e001440083f70db620da257c1fd0612199c2fd865b1ae2140c00288310d361a5c41782f7060a11145d38e0f1cce04fc25784b10b5d193e222882e89ef093424e859a888b0bdc2f243c3888a12ac2b0425585f6166a0a3c7450baa17d428782810ba613dc2ef8daf0fee193c67f8d991d6a08dc12a814707860e3420c84008ac307b414285608d17017c064468980ba1edc1cf858c8c4f0bdc14186268d0b07b4313c4a105ba38cc2f784ed0cf2399a171c4a11dda31a2139ce090ba637c414182ed042618940f5824d05c609cc085815f1c5d15de179810e85b70a0c17b84ab088a3a3c71986730bd20b6c2c0448f887e0dec2778e32833718940cd8eb6863f0bdc08742e5863e1b1201dc03b0d11046e08d8aae821f38242e985d51be217d40878d9482372e14247857715e60a44313824d05ca36240f5811b1d6e26640f68b7e85cb0a4434282e51a862db2172c2e50c4d1a16148811a8c4f15dc57982f70c4e0c5208dc57715e60bdc4fe89371c1221bc2e98df102363bba2fec5fd0c4f3a9c2fa45fd9c9e383c0af824d1c5e1894085862682c7152c0b14577955e2db42bb8b7f057e297c5c2835f0a1e0c0429f86730bd218fc6a083631dd20fd22bbc39d00be27f44cc82bf14be2dfc5578dab0ba637c42b98b848643143c190448f80be27f21dac48f076a17f2030c0610aed19c602f80048caf03541a786d118f518ee4de89eb04ae251a2fbc3eb13ad178e2f185f717620d4c5d945f786aa0d5c66245e3997a2ebc1ac8cbe876b0d641ab8d2687670ed41d940e581ca2c720d2c1a51c1103960728b2f1662140c3f98b2881cb195c0728b1305ae22141698ac70ce22a1a072c0e505a62b1a072c0e5058a28da072c0e512220b5c4428b310b2e195a072c5450d0a2cc454382c5146e0a14072823305a62b1c2e380c31109171e06a85930b8e178c1fd85f70c7503962a28d7d0a2e0b1406180e5190a087c1ea8687890a3992342cb310d0a28dc1808a868d0b2a1c59882f705822b1a33ec28105f633b2338ca77166119ae3458ed88caf017c4e94233846619aa2b0c3011c6508ce5808b0b14fa19c411981b31c862c12119c65716062c2c53e86710ac22c1c11989748ac30bdc77a42338f221e5432b8b031616317c53e867104662c241628177145a127435a85ce84670bdc18285cd186e179432c8561012204fc11984a50e4919c655e866f85a603f615f818280f703f403d466b80be2722332c6430b9d0c862b983010641195e32b8b09160a2c043a88b0a8caf2c1402f89c905a62af45858da5160e0b14516864799ae190e1a386728c7b0ef41e28c8887970f2c3b4835906a62eea31cc9a10366255231bc13105dd11de2ee8e0888172ccc56482f7151110162028bb6874f0ff417e42298c8e256200ec229003905ae5868175158100ee205816b0075029e2508d3c807700ec57040678ab6147400bc0c30ab6005c21d81571d461aa41d340178906074423b80c30af2017c24b80671d46183c00b803d014e07a207ac0f501ee2eda308c4550b15180e0d986028c1706cc70e460785063aca301c05f135112e641481ed10d10e0e1c1863281030204376406180c212e2300c7051115) (ReplayFast.packedGroup 6 0x160a060cac90816275458a80b582ea175a054c01b15fe0322041c0c10959006607b81dd057e147c00a8019053603dc05480ff01060634216815b09b502a6071828f0a3e1ac2041c05f016a020c1b683f48107147c00a80190536057407183d5083603dc14780a90906005400c81c10006126c11084710486020a054c51f002a006414d815d01c60f541cd81c1058a000c6bb849b0442077c23f80a90852153a07bc0ff01c60a3c28f805f07ae074415b82bf01ee086401e40f7851e017c1eb80e30a3e0f5415f801500320a6c0e882b7033e07a40ae823c81eb0fe407a80f681ff006400a84f081f334741e38b5681ef2e9407c8c5881e3131c3a240db8026069410740a3869e037a04ccba117ea0f145f140018002198429a85371b020b9c3d08189031a000c761878d01fe14d429b800304b608440eb81e109d6037c25f848d01ca11e40d08319075203dc64640018a6a14dc6c082e70f4206240c68ecf00023a541f884090952026410d81fb00320322000c0010aea028c19340bd83c20774272407980f2036c05e84030ea2097206dc07904de02f203cc0c300f102f624683e3046501e603c844d017a05341ef8b42817b036c03c846f0a060c2432e862d089610ec2798dc7000a0314078857907c6156203cc0790ea2100c0628457097a1fca03cc079029a0f7c5a440799d2a01e401283090cba196c31f8d7105ca02f413f814d09e2097205ec14d07be2d0203cc0790a9a06fc05e88cb07920da420483f5022a11f2078c0db0fe612dc0578b4a80f30d44290807908ca03c4062832908ae2f6c0a643cf9c1200ca1a8c3e507b608ca16cc05f028d0b066c185e2842f150c24c84870e11085628583a51b35083e02f80130272083c42c82c1108a0a04199881910c233e4432420f82720b141078311004200cc435884503720c1c2108d38841f04e410a885d0a2e083c1fd83cf0e3a0fba107c48d041e219c010803310d604e41d284850b59085609c8215058a211210ac021006621ac1fe805f0026083c4338cff060616740d68803049a095c3128818841f008401981390a86083c29885170a32217410a81b9060e34e41ec848c842b0b4c09c420f890e04e2010c05f002621842be8021027104f602f82d88273218443588690a061fcc432402180420b4c06cc2c5060d008625a82d304aa132c2a2849b091a0b1429c8021037203645ee80851866083c10a82171a1a344c66d86050ad616ec7398325069e04342678369091503662a282c505a6132c0dc848d00423b34242835108d60ed2010c49b0a8a0b4c1628539091a025c0ef81e30e1a07640f3825b0372336c6968d13186631d46788021027204f406c8cba8997126c001862e896b0954004c827096a207c6be82d3058a121440d881710463bcc3158d71001220aa25ac48d04aa209c1928823096a18ac77944b58c2a13744154255890e12cc6be881f105614342df8279049a127416982c51036095440b44b3890e1b82246c883091a0b4c444805f0026123443684b301ca191c162884889672224436805f002612cc24682c502ee212424e866489670534444805f002620740d984b310da390c42d44b385a61236443888906121974144814c88ab382400944318f7e182a073c49701cd074e22381d280eb141403a437582fa281a0b7c4311281039e2a480e68157144c055416b962a2ccc5448913159205bc335414d95021234590814d0b6a2c7a0a6cb210cde2b0417b829102d605341628a310a1e11541ba84870a86125c3f183af09650dd61628a3106ea2c32259ce4509ee13aa22ac16b0a861b7a0a6c16b0a862c843378ac105ee126422a890b07ee003458688810a720ebc163814d14611156590866f063e2b020b5c16b15820b244e68b2108aa2c7c2da8a8088ab1154518816b05822b0222ac16b158211541fd82c9139a2c841f88a8102160c042344455854205ac56082c9139a2c84540857b0ce60f0e2ea86ee86eb017c4e68b21018619f4440416b95020f0c540818308aa0dd41888b21018e030c4e6888102d621ba1baca8103061154518828516420bdc1ba85451afa08cc06185c7110111564858455163214541fb8b0d06ea3672246c05f13990f0e58d8b2101ca128422283c288ab2c840728d790cf2017c23b89cc87870b1458f437596420dd458f805f0e750dd65908b1b00be12144e682db1631051e182814713d90ca608f82d1106d0c16169811e832f0c0427e411f93ca26f44f7811f13460bec28780ed13d613f4002411f93de001407689eb09420dd424d89bd13ca047c0018197078503b622a89ed004a03b44f389bd0e2e12344f7803304fe0c142788328891b019c4f2445581da36944f340ed86ea1234229845513da320433385fb0cb635c44f789bd03fa1c4438a80ed0bca373425984b50066393c3cf8e0e891b114c22a89ed1902196c6b889ef099626f222ac9ef091a27ac4de82c51346002422a89e4899735e4019448d858a121c2a18613139627641a089a308a616bc16b883687870b144f64375828e27b41ba82c513450dd64f7800506ea27ac0a389ed05a618ec2c289bc86eb0dd44f381471b4a27b21bac033000a051c4f68947058a268c1e189ee828f27940a389ee869b0c04342419b8ec600120a3c5030fe6001208fc9d913de143408f8147091a0d8c1f783fb0a7a))) (q (ReplayFast.packedGroup 6 0x35438583e1090e024a05dcdbb1c1d026e01f809b007e08d4010c0bb00421dba05dc03f00421b8c01080ff07ee1f340ae84a70e6102e602f87308137017c364404780be03b2010c1fd01fe056c010809b008e1d943c187eb05ee0fdc3e18599000a003416b8254808f008404d815b008e02e406983f70175034e02180450ece39643c340bb8086011405d8e590ef2166438340bb8e06166401940b9808e008404d80ff05461d9c1fb84b30065011e010809b008e01142f686311c7e12543e780ff0a2a1f5c1fb84811b3a1ef204dc03f0db202e42f686311c7e1b52010c03f008e011401083f70db2047c05c40218042026a05cc03f02b6010c02286cf1cb21b4a010c047008a392432285ef007e010c05c8e5900421b3a05cc0ff02b61d343bc82a3094e1c1a010c047008a392431886770c8a17bc2d080ff0086010472c8cd700661cd4163802102d2048204dc15b01fe00fc02180450eca1e0c3e18e5905ee02ec2f787b10cf214342a083fb02e500fe01f876b007e017c0ae872a807f056c06982c5017200fc02180470082011418380d901de1ba43b7873505f6325c6848c2f025a1f8c3b382571a2208ec04d40ef8172036402180ef0e960bcc16f85ed0c621f8471f87f081df02e406c83070086011c02082f7192e04a461740d980861d343c78739060237e42f786791b720fec1f740b9808602e41fd80d9058a03bc3a687391bf238342bd40ef80be0b1406c80b907f6010c02280ef0e0604ac38040ef807e02e41fd80d9058a03bc08080330e6a1d1c0ba82d70d45040602180451c2a15b428781b30e8103be0218045026a1ba206cc03f01720fb43e682c50ede1bf43c7804300820114183874b05e60b7c60385ed06de172410487f90a860154647817505ae1b0205cc045017203bc1f880410252309205cc03f0086011405c87cf01b2040408986f30dd61ba41fe8e590de217b431881250dee150c2408612824b011c0228e490de9044e05c87cf01b204040238041008a044c3a68da50ece08242e18d710c3a316c3b2411381b2010c02282e10bda18c408987c31c7e1ef2089c0b90f9e036408083fd0086011417085e90bea17b43188113008e011420c83170f0e39243c14113808e01142a184810226124c248843b093a11d43098d8e8227184c3d84101808601143e6878f0ede0b842f485f517bd036607783f10202036205cc3f102520fc407780b901b2145c02080450202307c18382c702860f4a080c113058a0402089c2fb06021d32080c73905ee1cd206cc041008a04a408080d9183e0b140d041018ede1e3c0208045184e055460f82f3058a1d2a05cc45301de0fc401f8041008a0e5405c818702261eec0808335077a308a080c045024a04040bf8201083232ba0bfc045195610746854113808601141fe850b0eae37bc3ba4101808601143c786fd0ede0bcc3a582bd0e6215b40d987e0817303bc1f88453072a04a40208045066a116c60a80b9048e307a05cc041008a05fc0d083c5058e02e460040ef87e200fc020814504c219b40fb807d022607e428b85190a2a03bc1ca87cf025204040cf81a1182e116c61641a18a761e3c3b782f30e95067e61a8c3f180a0f142714161808201140b041878086011c02287790f9a00cc3e18e591d3a124201fc5a500ba0bb401f849b0152054406181130036012412680c7030e067c019874d0ece083c3a9817519dd067e0ae81470e0e0e9c38741878ede0574398417f8eea1eec17b875682a304dc1f88151072d03a62f780e881a7151476680d28203306c624845b1875034e0ad805f044e034c317849701a6011408086eb0dd21bdc37a86270df90406317815d0e9a05fc2e585c90ca617e408084970ecd04062a2825700ae057c080843882ff010402282410ebd04d6373812b8a1e3852069c5450c6e04d4095843906d2034a0b0c2091a0a015a0aece4d0545056e16980fe823f3a7472440ff80be1cac3f6876b054617b43188e3f0fb502be02f89ba80cf047c2ad80ff00ce0ae42ad8c370e6602bc2d489fe80cf03fc0618c3701fe047c02f81470026271c2fb81750a52199c2fd80571412019c05789fe81ff047c07f8c3700be233208fc4b102b6057462083090cba198c32d863f0ac635c402f811f000a0b8c172817d00ce27020aec05f0a06149433385fb0cb635c433185630cba18fc620815b028e34540be8067022a26cc0db800482b703fc62083090cb635c402f88c1028e22fc08acedf082a2e9a07fcc3707ee0b6207bc4971c01038e1fb86c881c30f3c0a3404b9dee000e06180a9002a04f4025800302fe1e6a001c003009602fc74a801b1c76130c02e8265009102a60618517017e0b4c063800302b615145cc80a90ba2187a025c04b017e04a4070851702b6006c2e8853301fd03860618015027a09b475b80c3002a04f4094826d0246012c0018dfb065e14cc26f80499c32089200ac01501c2012428f82ce8033005402f8448802b012407180150031038e0018d770936012416185550c1e160c26c8c7d085e3a4434540e181c6038424d80f681c7126c07180f780060584024851f07aa3b1c73280199d9607140ab801881c7000c0b0851f01c6006c0d3821300be03da07fc1a70cf503de00c80c880930a3414780f70092006a07bc1f1051a0a1c14780030936006c0c38c7d176a) (q (ReplayFast.packedGroup 6 0x12340ba82fb003a0c5c2f98d710e8e02d40728cd707f62a143898386816b36940604041811a28bc2468175008228bc3508003046619ac5064041808203944aa825700be05344d0863908f62832046c2d701810106020805f134101060208955146a05340d98e431419010651780c1023a0fdc46982ed1cc100760058b2714662c3c0a6866f158601041fb890d000608cc5f286730baa36ac00e404185f6002c4bc83f7121a017c4e780c3050206cc05a848c80530b5c246401d80be273a005c00b003a047406080290a8a18bc176877306d210e416b80008053114c08e80c1162e0fdc48a8d810b4a000c0618233091a0f74086818b039500760058a8b001625fc02f89d705063c0c0a6400b803a002c02f812113410076005801d00be26b200ec301050a002c092850b01820534014801d0466017c16b8945091a05dc06a849d05563754747401d829a0074014c301024a039406e8029008100762b080c080170304005801d011a150c24382d7091a04b43098232825b0c0422183470bc10236005801d01ca1ad4046401d824a257c0058125003a03943a7804102990076060848705ae0b4c0bb848d14de12742b886e11cd1002e060838b024a002c072801d01820b1416981770df2127408fc6b51d1d00761e880c080170494060801d12aa3b9c092801d12be0bdc005814c803b047400e8d81023a04b40908a0d023e365c50e412d8d260304199812c803b03042a28547003a1a4c096c11f0d4d007606085470a6a05341c48ac50bfa2a12005c43d094a3a3c0f98ab11e1619d433b8091003a108c31485b9001617c41be412b84ae3aba092c1250182017c16289a102560a0c506412b81820b1402f81fd029a18e44d0812b05250496092814d00be030467482d3137104ae2ec86210c15049602f814d087a3464092812989560012092c14d087a346402f82fb0a16173c2cd84f50ce607fc2f485b31359047624d814d0cde047402f89b9135a25144eb82f7024a039412b83150bea18fc0cd411d829a126c08e897f0cde2b2c0908a3b024a039437c8c44824b14dc3f180c0823b126c337811d12d62b1467c828314dd04760608537023a1f8c072411d893604744bd81210c8e2552090c2c50181047e35a8d78823b01ec0d9825708f61d52060c14d018203f62ad80670cba1754316805f05123af400240c1895e2a245998283023a244c06080fd1592039417b810f12fa1a14595411d818203945448b3301fa2b2423b86791af2046c205800d007e1e9c32f84b7030504060018232818312bc080897d029a06cc08e82911512060c141811f0f520304161803e823f04044be814d03662a246fe85d31be20a0c599811d023e2b247218b2a823f04044be87a7030a37ac2038b2b04d60bc473d411d92260a4408080fd07ee2c54089c5490dbd0406138810104662ccc0c1811d02262a2402f89d5165616fc241811b057e0b6c564411d80be2754544849905da17f413a8ac882270e740b54101802a060a07fc963154e095c53a40ef8756060421b839900aa0de2076caa9036626da074c23f0495038e03080d3033234f2069cb4101a6038c08d80670cba175402f89dd1c122a42071c2c501a72d3c52080e315a2017c4ee80d3166e156c08d8545152211dc33c822f07f6119c21a40d39482156c08d80e315a2017c4ee80d30c862d2c66b8b4d07ee169448c40d3969e2d04074805f13ba26140d982c51482038c56887450baa17d42e98d7119fe3ad420c80d281d32d044c2811b00be30dc4ee40e385a6046c2588b4081a71eb45a7822f05f63ad42e7838d062a024409f822d01a5007628584a5087a18843118e1d003a118206ccd3b083a32ea033c06700f214a2033c0150a4a13bc276830900ce265c22586330bba017c00a8295129d019e03385290612017c12f80d9186e07d206cc5f70025019e00a830901b20054294830907ca0534033897e81b32d84033898c804300842d140278042009a069c021080102e6010814081370084274409380421622017c737005d01160748d9480871444165403f807e21e402187a90089010e0218459114e157445888b3115a017c1c484e109720baa022c4590087017c009803f10f2010c022830d105222b42708299041e12e42ec85d3050617246f88207083e0b72022c139102222b402f8013008a20a425c80930bb2174c2e48df10f02047412088a68127017c22a4045807e16dc43c40438272017c00981ad115a181c45340418042052201fc8b30272017c009803f1052138472188ac807f017c009831f007e09c402f8013102222b41fb889f05b616ac08d403f85ee22c401f88a708b2012c449850d09fa22b201fc2f700be043c0094021804200fc29280210a0602e40ae80210a061dba01fc65d00be18fc2f4803f1c7e00141518764807f0a9c38c4021807e056c02f80210dd61c1c022804104161df201fc021007e010c02f86e4808700fc04d802101fe010c02080930d2a05a4090859f04f636ac16286e681270b5c07f403f81fe0b5c049809b007e0fdc357403f8126017c01f80d301c6051a049c0ff0126036407680ef05ae1aca077c041008a3252076c2c505ae1a7a06cc09301a7026c07f8043008201140b4820b0242167c13d8dab058a1d02049c0ff058a017c04d80ff0e020b5c009816902c21c9c2438d7d0e1e) (ReplayFast.packedGroup 6 0x2a8a016c01d004200b40098067009e3a5425d84ff0876197431f85e903da124c1b183f50216390408a404f826e03f4016805f15b6051c2a880330b9a2d82016c0fd00be00b40a386c31de200ca016c01300ce19742ea813700be03f4016804f1c1226fa027c02d003e0fec07e801300ce196c6b88ba7132e04dc001812c805b04dc07e896305da3a34010801300ce198c2b1800b01fa00b455381910b522a8a016c05d09360bb400182710092068c0a8402181fa002c02f800516b60f947788aa4803f007c00e801300ce19742f4805f01fa0fc4027810b033a06ec36b83ef06c600b4010801300ce197431f80fd00a62a9439f8aaa80a70fbc74a8013005a0ddc00e84bb09fe10ec027819d03760d8c1f8810b004203f4033865b1ae2197431f8053026e03f400980670cce17ec32e85e90baa017c574800516b626444518dfd1c8207fc64e4053836e124c0f68996806f021c104401f803e00b60168447009d00b625b8012803f004c033865b1ae204dc07e801f01d5008600980fd0fa212ec5b4805f13e20074033865d0bd20fc41678aa3021606ec3c0898e803f0eec1a7800b0682007c00583df1a95007e00980670cc6182400583df1ac60e7c29083bb069e0d046a68489092e183c25d835d011e00d4283801d0c460a841bf8e7d09fe044400d843b03260b542318237038e0b0c6ec802d013600da00ec01300ce196c00580fd0a02147c28e81c900f200840298073003e007424e813f01ae0d045ad8b7507fa117200fc01300ce196c6b8813701fa0fec6d880eb0026019c32d86170cc6188c30482a10016358c1a08dc1073e3a7c1ae83cd01620edc01a81e107960ed400f80b880e704dc07e8acf01a62d245a184ab0281007602980130a3e01e428e80670cb635c43318609001604dc07e801d073e358c075401d803a0084009851f00f20724009800b056a079c04c8d4b06aa355a00ec0530042007424b80130a3e01e40e484f909f60fcc73e83ef0222006c1b4836d06ce073413484e70a6a0124039806d0026002c08b813705860ac415a81e103ce063c14583cb0bc60d2411583b480e7004c0e681f7017a06aa029c01d01ce007424b8e5701fa004c28e851f0016127402983fb1ace0872029c3a1024e0fc2010c01d092e004c28f807903921474010849d00a601cc2b381430a920ebc09d87b501dd050e009851f001604dc07e813f1a9a0d045678b4902831114547413f8026147428f80fd01a62dbc6308b588043007409b80fd0026072428e851f00ce196c6b882790042034c075cae716de03ac5ac40218026147c03c801305663a1a00ec0130a3e01e428e80fd0a4212240868d5f003a008208ac01300ce196c6b8813700be03f44df89f9022a26c209cc05f01fa00142da8aa4826f0afc00941358a9203da096c01300ce196c6b8865d0baa017c07e8e0913f226fc76c89da823b094c17a410385ee040c1d8865881cb03945548e090ba604745768b7b0e3e0afc52c411d86222dec554829f023a2d1c286805f024227da08ec311053e2aa408e8b5f1d12042c23480e4823b103402f89f7023a2bb45bd8aa9053e043c08e8aed00be27dc17b829d0349047602f812d059202d408e8aa913ee0a0c5bd8b5f16ee0a542e980031ae22d1c4688b72823b045c2a5811c825b2aa415f87a914b22ddc4fb8283132a2dec1a68b72824b079c665412188d2382408585d30ad20fc208ec00f0ca102ee05d858081cb017c4fb400980122082027ce7d009d02be0d9843080cb02bc0808ad5159e039408e81b312da16942598064823b04745674101959e017c4dd810112da06cc08eca7105063acc569410182022b3c56683f711f22b641c48ad2820303941628101064a034a080cacf15b2138c77a40e580be26ec56b8ad90b6a29c206ec469006503060198a490af62d8205bca0b05062aea012cabb14162dec4cf86811715004e01282a905a2004c05b86ad018219742ea8e09070a284a060cdbf19d502de15480130a9a21fc05b83c30cb902de154800b05a2097426a8522816b1534766401385920aa44d285090016004c291865b13f21c7c4d8401387d60b4400940ab826e341c11040a989420012046c3e70015011e150802480830fdc0238b5c80532aec55c84a11569007600e84ab093e2de2010cb69084a2daa00ec5bd16e1002e02f80c105a6002c01080c08017002c56180410052030400e854500160234280851914660bec6d585d30baa35c42fa8541016e0c5a046c0410052002c0468a8305ee02a40558978815302a40a640ab8016043c54140a98082030401481b308f60d8412b80e4811b030416b86be8083030400e832500162c9a014c0c10016273c010c325003b048406082d3003a2afc207814d003a017c4dc8a1d159629bc38f80c30ba612343a2877f020225aa00ec05f003a275c51d8b1707ee245401087430baa17d4061848d068636da010c01d162e275c1fb8915029a28ec2ca8577151500760608041011a0074484805f060a165c014401d811a010417d80c1003a017c1828021015236944bb80e5188a0532010c0410182023402f8305050202d408b87970466037417d85e10bea19cc6cc859301560c5411785cf046e02441ff802081bb0304046805f060a17541e740b5811a010417d80c1062e17d42ea805f1b560c12046c041011a)))) (q (q (ReplayFast.packedGroup 6 0x53c05a80ad011e017c0aa8019057e0534041886e816b053c05682c3011d02b602f81550032143c18081208157143c0cb408f8156023a008c0050b220042055c3f7003d028e69c83c118e9018e31e8c7f077e3532029c0f1011d012e051800a808b0a0c1408052805b03740a3400f801e04ba00cc07307ee00e2006c05d05da02b40b18003000a000424c800d003200b406880850066047402280ea8033017400182ed000a00b40428033023a0a24339839300320522022cdff0cea19e42fd8315067e161a016c05d00060bb400e804f028e045417b83a70cd63b64126815f0ce617a4055401d850609cc0d68eb2801b058c001808901de0444089806507fa00340a08ea70ce61f6408d805d00060bb400cc15104fe068a006c2831bfe011433a81eb07d20a5a002c02d00320034176801d01be017c00285fd00c5003607280d70002007406f802d017203f403182f71dea046c02580cd00be09fc00284f1001a00fa025c01d01fa00b4031801901be0bdc1fb80bd009602d4286877f007e0314090800481cb00b400e80df00c6039407e805f000a11dc33c817d075e1524233843882fb006400e80df005a02f40be8ed9019a005405a40e5805a007406f806305ee039400c417d817a00b400e80df06060fec1f8806302160b32072c10f0ce1000600080e4804b000401240b7800202da014c001005103b600080ec82ef000443e403f800200fa07cc00101f105d60008416802f000400b40838002020a0b9c001091d05be000842682d70004114411b8002046a0b0c001057505760008e6c82b70004690415580022e5a0a7c001101d05360008bcc829300042934145800205ba007c001001d050e000835e828300046eb413f8002081209dc0011c4d04e6000872c826f00043c5412d80021ff2093c00116a904960008a44823b0004549411580022782089c00114f504460008ae28207000457d40ff8002250207ec001127903be00089c481d700044db40e7800226a206fc00115ed035e0008b86819b000453240bd80022d8a05cc0010fdd02d60008b508163000451540a98002267204fc001131502760008970813700044cf409980021bea047c001149d02260008afc810f00045c6408580022aea03cc00116ad01ce0008b6680cf0004536406380022ad202dc00112cd015e0008ab880a7000450d405180021db2027c001141501360008a68808f00044814041800223ca01cc001128500de0008986806b00044a6402d80022e2a010c0011239007e00088e0803b000455a801d0002006405a800308662d445b1839d170e2e2c3f780c3007e002c26f877f042a299413f811a803b000413185b7003300044cd8ab500be001432a80e48027000450580a906e9000600982c3003a04dc010818d01fa0cb4356800b00020da400c8d91003e079c2f1401f803a04dc0c68cca8033007409b818d003e0062000c01d026e00840c680fd065a1ab400c8001003f120c6654001803a04dc010818d01fa0cb4000802d006a02740508c0f003a007c0098ca30032125c2628001026e017c177853909b2134c0f482ad1966333c0a28239011100d600e800b0032125c000837900720abc0378d83080900b600e81370042063407e832d0016006424b800100be079c17784d7007201bc160401f803e008602f80010032007409b8112803f007409b80fd008e1e940d680670cba175409b80fd0032131400e805f053201044634019802604dc07e80670cce17ec000805f00323aa44df894902fa235c4fc4019826e03f40008aa7155603fc63281388003007c005801d0026006407e802104ba0a8402f81d703ba07840ef80010e52163a000c013003e002c00e801901fa008412e81df03c22fdc24d813703120d2c06680011c59007e016849b006e004c00e8019006a014412d804d0586007a026c0130542002c06f83cb03b607941d982310691007e01b801f003a04dc07e803d013e10e41968124806b00dc00980670cc61824005803506ba0cdc02682a503ce311a01ac49b006e00740098019006a0134005825b0549013600e8266806f0074235402d803a004c00c8078803f004c00f81d10a3a2e5425d801d0a6a016c00c800b026e017c07e802d00420974394872f0f120bc40a78037026e03f412681e500c603d4439403783a21e2433f8dd2805b004c29a805b0059007e29a805b0026007c016c2c30079007e00982c3093600740098019069e002c0fe813701fa148412e801f0912135c097832d031a178a00fc00b003a04dc02f80a317ee0dcc7168c47010a1ca407a401d803e0bb424d805d003a3adc0ee8222803b00740d3804d09bd00861618012803f004c016801f00ce19742ea80211c120ebc09b805f01fa26fc08189f88043004c01680670cba175402f8037004238240be4037805a004c033865d0baa017c07e8e0912910086027802d0026019c32e863f026e03f401b8ae918ee008457340378026019c33385fb0cc6158c32e85e90baa171402f80fd023a095c65c8d6b00ae383c1c08b7513f21f7c0f68781036200da027c02d0026019c32e85d500be03f4704871a805b03f43b080fd155603f4552801f0026019c33186230016008455182f903e22a3a010c013097600740ab84fe803f007400980670cb635c407e801f07f6008474a84bb09fe00b455586c502ae) (q (ReplayFast.packedGroup 6 0x337c0f080948037000400d80850266014a00dc00f00020a0c13981ad0165003e08b8001000e022400d8035001e014406640358002001c08986550139006e003811305060224001806500160004088863507fa006c04e81b3052617642e986210c2e06a4227401b8522001c766800d0a9d002e00880350186012402680070112000c03c803f001638242e985df0386019c05f812d05da0cdc24d805d02c2011400d4049809a004401a82ed00160cdc00380031d4e126c02e80c3063e178401f813700ca1ebc01380b10092046a026c069009a000c08e8027023501a600880c3000e04f2029c05700a30e24002404d8022014401a82ed066e126c02e804989be01160e981e5009100d60008035001606cc5d180048083390c0024035800e002c001816f00b600dc04d850d024100ae17e83130175002e005805f003e00d2005c05f000207f4005804f00060454075800701de0bdc05e802702360014185801589061f52005c04f01d6001c07782f700060454000802b028e19ac1d38dff0122059c12786730116002c049863f0b620d9400a4019800e017c02780ef05ee03aa00bcec908ee18ca003c0690022017c02982bf002e000400280bd000e021c02b80a9009a056c05b4007808a000c000843f022e03e4225816d0c5637c406283b7000e023c0208083036601cc0ea8eb8800f000c07c804502da10fc225862b1be203141dc862d0c9618742c684cd0992026c033808504b209442518e7b00321a0c17f800680a7005c00882e7093631f402e84df04da012200bc49708e6004200ac6830009004e02f801e800701ac03e806b013201ac008806b002a005c02f800300d606b400084510c66177414c80bc800701ac03e806b0006004c00a805f00e201a4000808f00fe014c07880410099023e0548041013d01fe0a3804106e901c60358099014d004e035809900d6029c2a58003073e005413b849702b213ac009848300220ba40ca856701d20c3a009c54b0646378a001c05f00d60044009806b002a000c061801700e20dc428d80a1037a01fc1958d7e80ff00fc10f84d1063602b40404071802a030c03f4017892e11cc09e401380e201ac008806b00be000c05382e9002a00fc000801719ca079c7188bbd015e33640478013008a02ce7598004815f0c7464f8e1701e6317200bc0ad002e0ba400080051c62056c1ad8024815b005c000808f036603b4180804e814f005403fc06b0279014e0a38053013d01f6001801080e3030c008806b802a145c16b8eeb00be0d8416980a707a602cc10f80c900e201f4035807f0006137c13e803d1b06136c0e7848503d1029e00a851705ae3bac1b0839b1cca3a5424280a70006137c0ab84db039e31e412484be814f145c056801505ae3bac73283fb00be0d84169872f087611b418380af0296063465d803b0dfe029c02c40af81c217642e986211ae2112c06040ad802a145c16b8eeb0a8a36743438c848133030c008401580be0b1428f80150002004405f80ad000a10fc04c84bb1d9218cc2ee81790236034405780b8813302645cf813881a3001401a80eb01de04ec027817303dd02b6008801501a202b475f84df0d320fba056c01500220ba406880bf0002147c1fd801b1c6212ec13f84ff004a046c21d8611015903460008051027e15bc09c40cd80ae05d402f8103021e0dd2056c0a9173e0dd2034c06901590316092803700f215cc08e40bd802600d205cce0900b502de3068572816b331c6618047176d02b6169801081570da4208408f82d6026a005c3390015022e19e800a81070e8c005407586a6002a023c3550015010e1ab800a80830e94005403986b2002a018c3e10015009e1a0800a80430f64005401f80420dd40fe801f00210086002804f00020e2400840138026013c00280eb0642039c0758005009e0dd401082bf01dd008609582f709de1a1200fc0350266003200cc1b30abe1e02008c027003e03fc24b80110032017c0218e56803f000401380410062008400280390a1a02ac27e801f05ee0afc02340278002017c00c8027092e395c008804389060cc42df827105dd009e03a803f0062009c02b8127010e1dfc026805f057e0512013c01900ea00fc0058031008601e402f83e1010a001405b804f1c123acc01285d90ba6176c2ea81b5035e16dc31085631be215942fa80890882154c0b4808b02e2009c07d4043800a020c28680428107020c02f8075007e00c408e81150e420afc08040438942010a041c005094200c407c804280eb002c018801100323a54203877309e209fc1a58369119604240414043887e112c75d862b06c635c472a83ee80633bdc00c401180323bdc00580110236006403a80010062125c1d784071cae02b404d8079011e1274021805f009d02b675185490bfe0fec20480ad093a09a407b40ad8a7a19cc1448004811f056422f4031811e002c08d800100220d3c00280b50682058401b80310239023e005811b024e0d041a780b48023002c08d80191dee01d4047811d068202b402b80110001023e08d80191dee01d41a7808f02c202b405ac143021a12246a940ad800a126c08d857f000212742c88f06811f001400c811b011e00042ff83fb05121f92047c0050032126c6cb8ef70016046c3b983630e7e278c320817505ee18a417c810081070c1c06883b48033) (ReplayFast.packedGroup 5 0x80c10d8000805b000c014cd2d0da2028a00fc0031b25006e024842b1bc23614030401380b6013416c804d00320a44009804d07e2042c00d401387f60a44009850d0a8219cc2ea80e08037054c0164017803e004400d80970006005a00fc01b00220764001800f0d9600dc01a801f007a01b403786bb097e013c004401b800a000c031801f006a14cc63e800f00d200443658047006e00a405a8cb509be014400d805d0076143407a805900a613f2031c01f006a000c0314069800600dc01a801f0096018e0de8e810aad009e013803117c5007600e805f0251007600e83831de50076255801d00c612ac321822f154a0fec3cc40638bd609ec6d5405b80be016c08381230d1d016e0018049020a016c02580370056017c08383f506d614e409886be80b7041c052836900b60fd2024c0070091013e0128db28093009401f8047802200d4001800b8092362c00583f08037006c034804f0bcd002600c80088073018c023803900ea2f52031cbd71a4e010c698404797b2011c694400981c6015403280630b8100060048000801b003419d406b842e0002034c00d0c01019e006816480cb00342714059801a016202ec00d0659016e00680768077003401d4057801a032a02ac00d0e91014e00681b880a3003437f404f801a1c12026c20d000101260068dc2808b0d8400040419b4a000201fc531000100de2978000806b1514000402b8a5a0002014c52b0001009628a8000803f150c000401d801a2ba200dc00d00c9006600683068017003400540178a66096a002c003075a0012009c05f028e004c5b0800d15ca005c0d681b3131a09cc01940178ade00ca009c92b0022004a00ac003069d004e006800100061bfc00988b507ee2cfc07085db0aca03ec06a8e128027004c44a80211141004e018808d167d004616b8000801f0b14000400d85a60002005c1230319001e2428000800b363c1f7400180220004006801280030014005800d00320004003800300be013c08a80d102ba02f4286811b002a0dea005c00d001e017c00580070006013c077811501d6051c0ae8ed907fa008433986750bd2186c1a28dec801f031c00f400d801e001c00d82910002001400b800d0712033200bc001087e0a440058003002e047402d80ed006605dc0108eb3089e18641a2400f801e00040428005003a1a0404d401b803600a41488024805300a400d800f0002000c17b8035006e1434015824d000a00fc27e80a8807f04d414485a6806b00040d980408053006c02d8035001e000402b802900f500d624b80351da2152402a40358a92125c00d80c30522016c076803f00060474018800b04b6))) (q (ReplayFast.packedGroup 3 0x4e000806700b6013400182450da23c4c00f8017007e00940068cc301ea014c061837300ae05ec61e81191931000602d80190052004c00d801f0001004e02080290006004c00c80d3071e0074000c24500022f7469c80431a59007602f8033147a2cfc0a3801d023d00a6001805f0026013451e81470036010459a80d3087a346403589808037000c0098b3f147a192402f81471676190c7338b388027004c00c801b005100ae1c880aa8053005c001803f004a0054014401b8056000c00d80191b2600443658045019e018200dc0190036007c01680018006017c00c86d1048a02041d7801103ca078406d81eb06e6) (q (ReplayFast.packedGroup 2 0x13040044007802e001401f8025002a00042098019000600ac0038065001a00846a6400781b234e2002c0070002104c00c8003000a079c01c802b0aad001e00180050da2079c003400180060004033805b009a007c36882450026001e0328011000e07940ed805300aa0034018802f004e32fc63d802319e9) (ReplayFast.packedGroup 1 0x780030002104c0028011001500160008413002e000c002803f004a00543688007009604240f181d9007a01b403786bb1c42))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22560 : (runProg 6 (evenMask 217) (s22560,get4 s22560 0) p22560).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4373 := (m.poolC true [28, 35] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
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
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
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
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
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
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h64 h84 h92 h93 h102 h106 h108 h109 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u45 := (R u109 Z2295 109)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have u98 := (R (R (R (R u106 (R Z2183 u105 105) 106) u108 108) u110 110) u122 122)
  have u74 := (R (R (R (R u106 (R Z2185 u105 105) 106) u108 108) u110 110) u122 122)
  have u66 := (R u98 (R u74 (R u65 Z70 65) 74) 98)
  have u10 := (R u74 Z440 74)
  have u34 := (R u98 Z1712 98)
  have u97 := (R u106 (R u102 (R u98 Z1743 98) 102) 106)
  have u100 := (R u106 (R u102 (R u98 Z1749 98) 102) 106)
  have u114 := (R u106 (R u102 (R u98 Z1755 98) 102) 106)
  have good : Claims4 f s22560 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4735,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1079,(R Z5412 u117 117),Z1079,Z1079⟩,⟨(R Z2423 u45 45),Z6905,(R Z2423 u45 45),(R Z2423 u45 45)⟩,Z3644⟩,⟨⟨(R u71 Z332 71),(R (R Z4843 u100 100) u114 114),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 Z1239 57),(R (R (R Z5526 u93 93) u100 100) u114 114),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2697,(R Z7279 u108 108),Z2697,Z2697⟩,Z3939⟩,⟨⟨(R u92 (R u74 Z575 74) 92),Z4988,(R u92 (R u74 Z575 74) 92),(R u92 (R u74 Z575 74) 92)⟩,⟨Z1566,(R (R Z5674 u100 100) u114 114),Z1566,Z1566⟩,⟨Z3018,(R (R Z7628 u52 52) u108 108),Z3018,Z3018⟩,Z4255⟩,⟨⟨Z788,Z5278,Z788,Z788⟩,⟨(R u7 Z1987 7),(R (R Z5865 u117 117) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3384,(R Z4454 u117 117)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4778 u114 114),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1126,Z5436,Z1126,Z1126⟩,⟨(R u46 Z2467 46),Z6975,(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3754⟩,⟨⟨(R u71 Z367 71),(R Z4888 u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1341,(R (R Z5571 u93 93) u127 127),Z1341,Z1341⟩,⟨Z2827,(R Z7407 u108 108),Z2827,Z2827⟩,(R Z3994 u93 93)⟩,⟨⟨(R (R Z673 u10 10) u30 30),(R Z5036 u114 114),(R (R Z673 u10 10) u30 30),(R (R Z673 u10 10) u30 30)⟩,⟨(R u92 Z1643 92),(R (R (R Z5697 u100 100) u114 114) u127 127),(R u92 Z1643 92),(R u92 Z1643 92)⟩,⟨Z3071,(R Z7727 u108 108),Z3071,Z3071⟩,(R Z4299 u117 117)⟩,⟨⟨(R u65 Z849 65),(R Z5315 u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2035,(R Z6760 u108 108),Z2035,Z2035⟩,Z3458,(R (R Z4498 u100 100) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4797,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1167 71),Z5476,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2515 57),(R Z7023 u108 108),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3805⟩,⟨⟨(R u106 (R u74 Z476 74) 106),Z4939,(R u106 (R u74 Z476 74) 106),(R u106 (R u74 Z476 74) 106)⟩,⟨(R u92 Z1427 92),(R (R Z5592 u100 100) u114 114),(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨(R Z2876 u127 127),Z7471,(R Z2876 u127 127),(R Z2876 u127 127)⟩,(R Z4047 u127 127)⟩,⟨⟨(R u7 Z716 7),Z5054,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1773,(R Z5802 u114 114),Z1773,Z1773⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7821 u52 52),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,(R Z4347 u114 114)⟩,⟨⟨(R (R Z915 u66 66) u114 114),Z5347,(R (R Z915 u66 66) u114 114),(R (R Z915 u66 66) u114 114)⟩,⟨Z2198,Z6811,Z2198,Z2198⟩,Z3524,(R Z4658 u117 117)⟩⟩,⟨⟨⟨(R u7 Z314 7),(R (R Z4820 u93 93) u114 114),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1207 u20 20),(R Z5502 u127 127),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R Z2635 u52 52),Z7220,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3861⟩,⟨⟨Z529,Z4964,Z529,Z529⟩,⟨(R (R Z1471 u30 30) u61 61),Z5635,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2925,(R Z7550 u52 52),Z2925,Z2925⟩,Z4116⟩,⟨⟨Z761,(R Z5228 u93 93),Z761,Z761⟩,⟨(R (R Z1844 u34 34) u52 52),(R (R Z5842 u114 114) u127 127),(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,⟨Z3333,(R Z7852 u52 52),Z3333,Z3333⟩,(R (R Z4400 u93 93) u114 114)⟩,⟨⟨(R u92 (R u84 Z1011 84) 92),Z5388,(R u92 (R u84 Z1011 84) 92),(R u92 (R u84 Z1011 84) 92)⟩,⟨Z2251,Z6864,Z2251,Z2251⟩,Z3574,(R (R Z4691 u114 114) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4745 u114 114),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5416 u127 127),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u109 Z2431 109),Z6926,(R u109 Z2431 109),(R u109 Z2431 109)⟩,Z3656⟩,⟨⟨(R u7 Z337 7),(R (R Z4848 u100 100) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1270 121),(R (R Z5530 u93 93) u100 100),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2713 u100 100) u114 114),(R (R Z7288 u52 52) u108 108),(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩,Z3967⟩,⟨⟨(R u92 (R u74 Z586 74) 92),(R Z4995 u100 100),(R u92 (R u74 Z586 74) 92),(R u92 (R u74 Z586 74) 92)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5678 u100 100),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u57 Z3022 57),Z7654,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4266 u100 100)⟩,⟨⟨Z805,(R Z5284 u127 127),Z805,Z805⟩,⟨(R u7 Z1995 7),(R (R Z5870 u117 117) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3390,Z4462⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4782,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1135 7),Z5440,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2488,Z6983,Z2488,Z2488⟩,Z3763⟩,⟨⟨Z386,(R (R Z4893 u114 114) u127 127),Z386,Z386⟩,⟨(R Z1363 u28 28),(R (R Z5575 u93 93) u114 114),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2834,(R Z7421 u52 52),Z2834,Z2834⟩,(R Z4004 u100 100)⟩,⟨⟨(R u74 Z683 74),Z5040,(R u74 Z683 74),(R u74 Z683 74)⟩,⟨(R u92 Z1650 92),(R (R Z5702 u100 100) u117 117),(R u92 Z1650 92),(R u92 Z1650 92)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z7778 u108 108),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,Z4306⟩,⟨⟨(R u65 Z856 65),Z5325,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z2052 u38 38),Z6779,(R Z2052 u38 38),(R Z2052 u38 38)⟩,Z3488,(R (R Z4510 u100 100) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4801 u100 100),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1174 71),(R Z5488 u114 114),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R (R Z2556 u97 97) u114 114) u117 117),Z7035,(R (R (R Z2556 u97 97) u114 114) u117 117),(R (R (R Z2556 u97 97) u114 114) u117 117)⟩,Z3826⟩,⟨⟨(R u74 (R Z487 u66 66) 74),(R Z4948 u117 117),(R u74 (R Z487 u66 66) 74),(R u74 (R Z487 u66 66) 74)⟩,⟨(R u92 (R u84 Z1431 84) 92),(R Z5596 u100 100),(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z7483 u108 108),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,Z4059⟩,⟨⟨(R u7 Z725 7),(R Z5202 u114 114),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1808,(R (R Z5806 u114 114) u127 127),Z1808,Z1808⟩,⟨(R u126 Z3304 126),Z7826,(R u126 Z3304 126),(R u126 Z3304 126)⟩,(R Z4366 u127 127)⟩,⟨⟨(R Z940 u20 20),(R Z5354 u100 100),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2212,Z6824,Z2212,Z2212⟩,Z3531,Z4667⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z4824 u93 93),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z1215 84),Z5506,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2644,(R Z7234 u108 108),Z2644,Z2644⟩,Z3866⟩,⟨⟨Z541,(R Z4970 u93 93),Z541,Z541⟩,⟨(R u126 Z1542 126),(R (R Z5639 u114 114) u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2929,(R (R Z7562 u52 52) u108 108),Z2929,Z2929⟩,(R Z4199 u93 93)⟩,⟨⟨Z770,(R (R Z5234 u93 93) u127 127),Z770,Z770⟩,⟨(R u102 (R u98 Z1951 98) 102),(R (R Z5853 u114 114) u117 117),(R u102 (R u98 Z1951 98) 102),(R u102 (R u98 Z1951 98) 102)⟩,Z3341,(R Z4414 u93 93)⟩,⟨⟨(R u84 Z1019 84),(R Z5399 u117 117),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z2261,Z6868,Z2261,Z2261⟩,Z3591,(R Z4710 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4749,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1113,(R Z5424 u93 93),Z1113,Z1113⟩,⟨(R Z2452 u127 127),Z6950,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3666⟩,⟨⟨(R u7 Z342 7),Z4873,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1288,(R Z5554 u93 93),Z1288,Z1288⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7303 u108 108),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3975⟩,⟨⟨(R u109 Z629 109),(R Z4999 u100 100),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨Z1606,(R (R Z5689 u100 100) u117 117),Z1606,Z1606⟩,⟨(R u57 Z3032 57),Z7699,(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4285⟩,⟨⟨Z810,(R (R Z5299 u114 114) u117 117),Z810,Z810⟩,⟨(R u71 Z2012 71),Z6726,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3433,(R Z4477 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4786,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1143 7),(R (R Z5448 u100 100) u114 114),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2501 u108 108) u110 110),(R Z7005 u108 108),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,Z3780⟩,⟨⟨(R u1 Z402 1),Z4901,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u92 Z1374 92),(R (R Z5580 u93 93) u127 127),(R u92 Z1374 92),(R u92 Z1374 92)⟩,⟨Z2840,(R Z7440 u108 108),Z2840,Z2840⟩,Z4024⟩,⟨⟨(R u74 Z690 74),(R Z5045 u114 114),(R u74 Z690 74),(R u74 Z690 74)⟩,⟨(R u1 Z1672 1),(R (R Z5706 u100 100) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z3118 u108 108) u122 122),(R Z7787 u108 108),(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩,(R Z4311 u127 127)⟩,⟨⟨Z881,(R (R Z5334 u93 93) u114 114),Z881,Z881⟩,⟨(R u102 Z2071 102),Z6788,(R u102 Z2071 102),(R u102 Z2071 102)⟩,Z3498,(R Z4607 u117 117)⟩⟩,⟨⟨⟨Z247,(R Z4809 u117 117),Z247,Z247⟩,⟨Z1186,(R Z5493 u127 127),Z1186,Z1186⟩,⟨(R (R (R (R Z2586 u34 34) u52 52) u54 54) u58 58),Z7193,(R (R (R (R Z2586 u34 34) u52 52) u54 54) u58 58),(R (R (R (R Z2586 u34 34) u52 52) u54 54) u58 58)⟩,Z3830⟩,⟨⟨Z499,Z4953,Z499,Z499⟩,⟨(R u92 (R u84 Z1437 84) 92),Z5620,(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨Z2910,(R Z7497 u108 108),Z2910,Z2910⟩,Z4070⟩,⟨⟨(R u71 Z740 71),(R Z5208 u93 93),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1817 u97 97),(R Z5812 u117 117),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z3317,(R Z7830 u52 52),Z3317,Z3317⟩,(R (R Z4374 u93 93) u100 100)⟩,⟨⟨(R u84 Z952 84),(R (R Z5359 u100 100) u117 117),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R Z2237 u105 105) u108 108),Z6836,(R (R Z2237 u105 105) u108 108),(R (R Z2237 u105 105) u108 108)⟩,Z3547,(R Z4676 u114 114)⟩⟩,⟨⟨⟨(R u71 Z324 71),Z4831,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u84 Z1221 84),(R Z5512 u93 93),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2656,(R Z7261 u108 108),Z2656,Z2656⟩,Z3881⟩,⟨⟨Z546,(R Z4976 u93 93),Z546,Z546⟩,⟨Z1553,(R Z5643 u117 117),Z1553,Z1553⟩,⟨(R u57 Z2945 57),(R Z7603 u52 52),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4219⟩,⟨⟨Z775,Z5245,Z775,Z775⟩,⟨(R u102 (R u98 Z1962 98) 102),(R (R Z5857 u114 114) u117 117),(R u102 (R u98 Z1962 98) 102),(R u102 (R u98 Z1962 98) 102)⟩,Z3355,(R Z4422 u100 100)⟩,⟨⟨Z1044,(R Z5403 u114 114),Z1044,Z1044⟩,⟨(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),(R Z6876 u52 52),(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125)⟩,Z3613,(R (R Z4719 u117 117) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4770 u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1121,(R Z5428 u93 93),Z1121,Z1121⟩,⟨(R u46 Z2458 46),(R Z6967 u108 108),(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3718⟩,⟨⟨(R u71 Z362 71),Z4884,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58),(R Z5567 u93 93),(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58),(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58)⟩,⟨(R u126 Z2813 126),(R Z7381 u52 52),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3986⟩,⟨⟨Z654,Z5024,Z654,Z654⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5693 u100 100) u114 114),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z3048 121),Z7715,(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4291 u114 114)⟩,⟨⟨(R u1 Z823 1),Z5305,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u71 Z2019 71),Z6753,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3445,(R Z4486 u100 100)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4793 u114 114),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u7 Z1149 7),(R Z5452 u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2506 u108 108) u110 110),(R Z7018 u108 108),(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,Z3787⟩,⟨⟨(R u65 Z424 65),Z4932,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u92 Z1421 92),(R Z5584 u93 93),(R u92 Z1421 92),(R u92 Z1421 92)⟩,⟨Z2858,Z7458,Z2858,Z2858⟩,(R Z4035 u117 117)⟩,⟨⟨Z705,(R Z5050 u127 127),Z705,Z705⟩,⟨Z1767,(R Z5798 u117 117),Z1767,Z1767⟩,⟨(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R (R Z7792 u52 52) u108 108),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩,Z4319⟩,⟨⟨(R Z887 u20 20),(R Z5340 u100 100),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u57 Z2099 57),Z6794,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3506,(R Z4618 u127 127)⟩⟩,⟨⟨⟨(R Z271 u38 38),(R Z4813 u93 93),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1198,(R Z5497 u114 114),Z1198,Z1198⟩,⟨Z2630,(R Z7200 u52 52),Z2630,Z2630⟩,Z3854⟩,⟨⟨Z514,(R Z4960 u114 114),Z514,Z514⟩,⟨(R u92 Z1443 92),(R Z5624 u127 127),(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨Z2920,Z7534,Z2920,Z2920⟩,(R Z4107 u117 117)⟩,⟨⟨(R u71 Z748 71),Z5220,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1836,(R Z5838 u114 114),Z1836,Z1836⟩,⟨Z3321,(R (R Z7844 u52 52) u108 108),Z3321,Z3321⟩,(R Z4393 u93 93)⟩,⟨⟨(R u92 (R u84 Z1004 84) 92),Z5383,(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨Z2247,(R Z6852 u108 108),Z2247,Z2247⟩,Z3568,(R Z4686 u114 114)⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4836,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z1227 84),(R (R Z5517 u93 93) u117 117),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2662,Z7273,Z2662,Z2662⟩,Z3886⟩,⟨⟨Z564,Z4982,Z564,Z564⟩,⟨Z1559,(R (R Z5649 u117 117) u127 127),Z1559,Z1559⟩,⟨(R u121 Z2955 121),(R Z7616 u52 52),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4246⟩,⟨⟨Z779,(R Z5253 u100 100),Z779,Z779⟩,⟨(R (R u102 Z1974 102) u110 110),(R (R Z5861 u114 114) u127 127),(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,Z3375,Z4443⟩,⟨⟨(R (R Z1074 u93 93) u117 117),(R (R Z5407 u114 114) u127 127),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u46 (R (R (R Z2370 u38 38) u42 42) u45 45) 46),(R Z6880 u108 108),(R u46 (R (R (R Z2370 u38 38) u42 42) u45 45) 46),(R u46 (R (R (R Z2370 u38 38) u42 42) u45 45) 46)⟩,Z3617,(R Z4727 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4737 u93 93),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1082,(R Z5413 u117 117),Z1082,Z1082⟩,⟨(R Z2425 u45 45),(R Z6913 u108 108),(R Z2425 u45 45),(R Z2425 u45 45)⟩,Z3645⟩,⟨⟨(R u71 Z333 71),(R (R Z4845 u100 100) u117 117),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u57 Z1242 57),(R (R Z5527 u93 93) u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u84 Z2699 84),(R Z7283 u108 108),(R u84 Z2699 84),(R u84 Z2699 84)⟩,Z3947⟩,⟨⟨(R u92 Z578 92),Z4989,(R u92 Z578 92),(R u92 Z578 92)⟩,⟨Z1571,(R Z5675 u100 100),Z1571,Z1571⟩,⟨(R u57 Z3019 57),(R Z7629 u108 108),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4259 u93 93)⟩,⟨⟨Z799,(R Z5279 u114 114),Z799,Z799⟩,⟨(R u7 Z1990 7),Z5866,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3385,(R Z4455 u117 117)⟩⟩,⟨⟨⟨Z88,Z4779,Z88,Z88⟩,⟨Z1127,(R Z5437 u114 114),Z1127,Z1127⟩,⟨(R u46 Z2469 46),(R Z6978 u108 108),(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3756⟩,⟨⟨(R u71 Z368 71),(R (R Z4890 u114 114) u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1355,(R (R Z5572 u93 93) u114 114),Z1355,Z1355⟩,⟨Z2828,(R Z7409 u52 52),Z2828,Z2828⟩,(R Z3995 u93 93)⟩,⟨⟨(R u74 Z679 74),Z5037,(R u74 Z679 74),(R u74 Z679 74)⟩,⟨(R u92 Z1644 92),(R (R Z5698 u100 100) u117 117),(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R Z7728 u52 52) u108 108),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,(R Z4300 u117 117)⟩,⟨⟨(R u65 Z851 65),Z5320,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2036,Z6761,Z2036,Z2036⟩,Z3469,(R (R Z4500 u100 100) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4798 u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1169 71),(R Z5477 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2516 57),(R Z7027 u108 108),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3806⟩,⟨⟨(R u106 (R u74 Z479 74) 106),(R Z4940 u100 100),(R u106 (R u74 Z479 74) 106),(R u106 (R u74 Z479 74) 106)⟩,⟨(R u92 (R u84 Z1428 84) 92),(R Z5593 u100 100),(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z7472 u52 52),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,Z4054⟩,⟨⟨(R u7 Z719 7),(R Z5056 u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1779,(R (R Z5803 u114 114) u117 117),Z1779,Z1779⟩,⟨(R u126 Z3301 126),(R Z7823 u108 108),(R u126 Z3301 126),(R u126 Z3301 126)⟩,Z4350⟩,⟨⟨Z917,(R Z5348 u117 117),Z917,Z917⟩,⟨Z2202,Z6813,Z2202,Z2202⟩,Z3527,(R Z4659 u117 117)⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z4821 u93 93),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u84 Z1209 84),(R Z5503 u117 117),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2637 u52 52),(R Z7223 u108 108),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3862⟩,⟨⟨Z535,(R Z4965 u127 127),Z535,Z535⟩,⟨(R (R Z1472 u30 30) u61 61),Z5636,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2926,(R Z7557 u108 108),Z2926,Z2926⟩,(R Z4119 u127 127)⟩,⟨⟨Z764,(R (R Z5229 u93 93) u114 114),Z764,Z764⟩,⟨Z1871,(R Z5848 u117 117),Z1871,Z1871⟩,Z3335,(R Z4402 u93 93)⟩,⟨⟨(R u92 (R u84 Z1013 84) 92),(R Z5389 u127 127),(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,⟨Z2252,(R Z6865 u108 108),Z2252,Z2252⟩,Z3575,(R Z4695 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4746,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5417 u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2434,(R Z6928 u108 108),Z2434,Z2434⟩,Z3658⟩,⟨⟨(R u7 Z339 7),Z4869,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1271 121),(R (R (R Z5531 u93 93) u100 100) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2735,(R Z7289 u108 108),Z2735,Z2735⟩,(R Z3971 u127 127)⟩,⟨⟨Z599,(R (R Z4996 u100 100) u114 114),Z599,Z599⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z5679 u100 100) u127 127),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u57 Z3029 57),(R Z7656 u108 108),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4267 u100 100)⟩,⟨⟨Z806,Z5296,Z806,Z806⟩,⟨(R u7 Z1996 7),(R (R Z5871 u117 117) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3422,Z4464⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4783 u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1137 7),Z5441,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2489,(R Z6988 u108 108),Z2489,Z2489⟩,Z3775⟩,⟨⟨Z387,(R Z4894 u117 117),Z387,Z387⟩,⟨(R Z1364 u28 28),(R (R (R Z5576 u93 93) u114 114) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2836,Z7425,Z2836,Z2836⟩,Z4014⟩,⟨⟨(R u74 Z684 74),(R Z5041 u127 127),(R u74 Z684 74),(R u74 Z684 74)⟩,⟨(R u92 Z1651 92),(R (R Z5703 u100 100) u117 117),(R u92 Z1651 92),(R u92 Z1651 92)⟩,⟨(R u92 Z3104 92),Z7779,(R u92 Z3104 92),(R u92 Z3104 92)⟩,Z4307⟩,⟨⟨Z859,(R Z5326 u127 127),Z859,Z859⟩,⟨(R u102 Z2058 102),Z6782,(R u102 Z2058 102),(R u102 Z2058 102)⟩,Z3489,Z4594⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4804,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1175 71),Z5489,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R (R (R Z2581 u34 34) u52 52) u54 54) u58 58),(R Z7184 u108 108),(R (R (R (R Z2581 u34 34) u52 52) u54 54) u58 58),(R (R (R (R Z2581 u34 34) u52 52) u54 54) u58 58)⟩,Z3827⟩,⟨⟨Z493,Z4950,Z493,Z493⟩,⟨(R u92 Z1432 92),(R (R Z5597 u100 100) u127 127),(R u92 Z1432 92),(R u92 Z1432 92)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z7484 u52 52) u108 108),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,Z4062⟩,⟨⟨(R u71 Z733 71),(R Z5204 u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1813 u97 97) u100 100),(R Z5807 u117 117),(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,⟨(R u126 Z3305 126),(R Z7827 u108 108),(R u126 Z3305 126),(R u126 Z3305 126)⟩,(R Z4367 u127 127)⟩,⟨⟨(R Z942 u20 20),(R Z5356 u100 100),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z2213,Z6832,Z2213,Z2213⟩,Z3534,(R Z4670 u127 127)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z4825 u93 93) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1217,(R Z5507 u127 127),Z1217,Z1217⟩,⟨Z2647,Z7241,Z2647,Z2647⟩,Z3868⟩,⟨⟨Z543,(R Z4972 u93 93),Z543,Z543⟩,⟨(R u126 Z1544 126),(R Z5640 u114 114),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2930,(R Z7584 u108 108),Z2930,Z2930⟩,Z4203⟩,⟨⟨Z771,(R Z5235 u100 100),Z771,Z771⟩,⟨(R u102 (R u98 Z1956 98) 102),(R Z5854 u114 114),(R u102 (R u98 Z1956 98) 102),(R u102 (R u98 Z1956 98) 102)⟩,Z3351,(R Z4415 u93 93)⟩,⟨⟨Z1023,Z5400,Z1023,Z1023⟩,⟨Z2262,(R Z6870 u108 108),Z2262,Z2262⟩,Z3593,(R Z4711 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4750 u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1114,(R (R Z5425 u93 93) u114 114),Z1114,Z1114⟩,⟨Z2454,(R Z6955 u108 108),Z2454,Z2454⟩,Z3670⟩,⟨⟨(R u7 Z343 7),Z4874,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5557 u93 93),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7328 u108 108),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3982⟩,⟨⟨(R u109 Z632 109),(R Z5000 u100 100),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1614,(R Z5690 u100 100),Z1614,Z1614⟩,⟨(R u57 Z3034 57),(R Z7703 u52 52),(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4286⟩,⟨⟨Z811,(R Z5300 u114 114),Z811,Z811⟩,⟨(R u71 Z2013 71),(R Z6727 u108 108),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3437,(R Z4478 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4787 u100 100),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1145 7),(R Z5449 u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2502 u108 108) u110 110),(R Z7007 u52 52),(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,Z3783⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R Z4903 u127 127),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R u92 Z1376 92),(R (R Z5581 u93 93) u117 117),(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨Z2842,(R Z7442 u52 52),Z2842,Z2842⟩,(R Z4027 u114 114)⟩,⟨⟨Z692,(R (R Z5046 u114 114) u127 127),Z692,Z692⟩,⟨(R u1 Z1674 1),(R (R Z5707 u100 100) u127 127),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u126 Z3201 126),Z7788,(R u126 Z3201 126),(R u126 Z3201 126)⟩,(R Z4312 u127 127)⟩,⟨⟨Z882,(R Z5335 u93 93),Z882,Z882⟩,⟨(R u102 Z2072 102),(R Z6789 u108 108),(R u102 Z2072 102),(R u102 Z2072 102)⟩,Z3500,(R Z4608 u117 117)⟩⟩,⟨⟨⟨Z268,Z4810,Z268,Z268⟩,⟨Z1191,(R Z5494 u114 114),Z1191,Z1191⟩,⟨Z2613,Z7195,Z2613,Z2613⟩,Z3832⟩,⟨⟨Z500,(R Z4954 u100 100),Z500,Z500⟩,⟨(R u92 (R u84 Z1438 84) 92),(R Z5621 u117 117),(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨Z2912,Z7503,Z2912,Z2912⟩,Z4071⟩,⟨⟨(R u71 Z742 71),Z5209,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1823,(R (R Z5813 u117 117) u127 127),Z1823,Z1823⟩,⟨Z3318,(R Z7832 u52 52),Z3318,Z3318⟩,(R (R Z4375 u93 93) u100 100)⟩,⟨⟨Z958,(R Z5360 u100 100),Z958,Z958⟩,⟨(R (R Z2238 u105 105) u108 108),(R Z6837 u52 52),(R (R Z2238 u105 105) u108 108),(R (R Z2238 u105 105) u108 108)⟩,Z3563,(R Z4681 u114 114)⟩⟩,⟨⟨⟨(R u71 Z325 71),(R Z4832 u114 114),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1222,(R Z5514 u93 93),Z1222,Z1222⟩,⟨Z2659,Z7262,Z2659,Z2659⟩,Z3882⟩,⟨⟨Z551,(R Z4977 u93 93),Z551,Z551⟩,⟨Z1554,Z5645,Z1554,Z1554⟩,⟨(R u57 Z2946 57),Z7613,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4227⟩,⟨⟨Z776,(R Z5246 u127 127),Z776,Z776⟩,⟨(R u102 (R u98 Z1963 98) 102),(R (R Z5858 u114 114) u117 117),(R u102 (R u98 Z1963 98) 102),(R u102 (R u98 Z1963 98) 102)⟩,Z3357,Z4434⟩,⟨⟨Z1046,(R (R Z5404 u114 114) u117 117),Z1046,Z1046⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),Z6877,(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,Z3614,Z4722⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4771,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z1123,(R Z5429 u93 93),Z1123,Z1123⟩,⟨Z2459,Z6968,Z2459,Z2459⟩,Z3719⟩,⟨⟨(R u71 Z363 71),(R Z4885 u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u92 (R u74 Z1317 74) 92),(R (R Z5568 u93 93) u117 117),(R u92 (R u74 Z1317 74) 92),(R u92 (R u74 Z1317 74) 92)⟩,⟨(R u126 (R u102 Z2818 102) 126),(R Z7388 u108 108),(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩,Z3987⟩,⟨⟨(R u46 Z656 46),(R Z5025 u117 117),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R u92 Z1633 92),(R (R (R Z5694 u100 100) u114 114) u117 117),(R u92 Z1633 92),(R u92 Z1633 92)⟩,⟨(R u121 Z3058 121),(R Z7716 u52 52),(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R Z4292 u114 114)⟩,⟨⟨(R u65 Z843 65),(R Z5308 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u71 Z2021 71),Z6755,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3446,(R Z4488 u100 100)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4794,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u71 Z1158 71),(R (R Z5453 u100 100) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2507,Z7019,Z2507,Z2507⟩,Z3789⟩,⟨⟨(R u65 Z427 65),Z4934,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u92 (R u84 Z1422 84) 92),(R (R Z5586 u93 93) u127 127),(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z7459 u52 52),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,Z4038⟩,⟨⟨(R u7 Z707 7),(R Z5051 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1768,Z5799,Z1768,Z1768⟩,⟨Z3231,(R Z7794 u52 52),Z3231,Z3231⟩,(R Z4322 u100 100)⟩,⟨⟨(R Z888 u20 20),Z5343,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z2189,Z6799,Z2189,Z2189⟩,Z3517,(R Z4619 u127 127)⟩⟩,⟨⟨⟨(R u102 Z289 102),(R (R Z4814 u93 93) u100 100),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1202,(R (R Z5498 u114 114) u127 127),Z1202,Z1202⟩,⟨Z2632,Z7208,Z2632,Z2632⟩,Z3858⟩,⟨⟨Z515,Z4961,Z515,Z515⟩,⟨Z1461,(R Z5632 u114 114),Z1461,Z1461⟩,⟨Z2921,(R Z7537 u52 52),Z2921,Z2921⟩,Z4113⟩,⟨⟨(R u71 Z749 71),(R Z5221 u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1839 u34 34) u52 52),(R (R Z5839 u114 114) u117 117),(R (R Z1839 u34 34) u52 52),(R (R Z1839 u34 34) u52 52)⟩,⟨Z3324,(R Z7845 u108 108),Z3324,Z3324⟩,(R Z4395 u93 93)⟩,⟨⟨(R u92 (R u84 Z1005 84) 92),(R Z5384 u114 114),(R u92 (R u84 Z1005 84) 92),(R u92 (R u84 Z1005 84) 92)⟩,⟨Z2248,Z6853,Z2248,Z2248⟩,Z3569,(R Z4687 u114 114)⟩⟩,⟨⟨⟨(R u71 Z329 71),(R Z4837 u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1228,(R Z5519 u93 93),Z1228,Z1228⟩,⟨Z2663,(R Z7274 u108 108),Z2663,Z2663⟩,Z3907⟩,⟨⟨(R (R Z569 u10 10) u28 28),(R Z4985 u114 114),(R (R Z569 u10 10) u28 28),(R (R Z569 u10 10) u28 28)⟩,⟨Z1560,Z5650,Z1560,Z1560⟩,⟨(R u121 Z2957 121),(R Z7619 u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4248⟩,⟨⟨Z780,(R (R Z5254 u100 100) u117 117),Z780,Z780⟩,⟨(R u7 Z1981 7),(R (R Z5862 u114 114) u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3376,(R Z4446 u114 114)⟩,⟨⟨(R (R Z1075 u93 93) u117 117),(R Z5408 u117 117),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2401,(R Z6881 u52 52),Z2401,Z2401⟩,Z3619,(R Z4730 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4739 u100 100),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1088,(R (R Z5414 u117 117) u127 127),Z1088,Z1088⟩,⟨(R u109 Z2428 109),Z6916,(R u109 Z2428 109),(R u109 Z2428 109)⟩,Z3649⟩,⟨⟨(R u7 Z335 7),(R Z4846 u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1248 57),(R (R (R Z5528 u93 93) u100 100) u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u84 Z2701 84),Z7284,(R u84 Z2701 84),(R u84 Z2701 84)⟩,Z3955⟩,⟨⟨(R u74 Z583 74),(R Z4990 u127 127),(R u74 Z583 74),(R u74 Z583 74)⟩,⟨(R Z1600 u93 93),(R (R Z5676 u100 100) u117 117),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u57 Z3020 57),(R Z7630 u52 52),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4262⟩,⟨⟨Z800,Z5280,Z800,Z800⟩,⟨(R u7 Z1992 7),(R Z5868 u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3386,Z4458⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4780 u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1128,Z5438,Z1128,Z1128⟩,⟨Z2472,Z6979,Z2472,Z2472⟩,Z3758⟩,⟨⟨(R u71 Z369 71),(R Z4891 u114 114),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1358,(R (R (R Z5573 u93 93) u114 114) u117 117),Z1358,Z1358⟩,⟨Z2830,(R Z7419 u108 108),Z2830,Z2830⟩,Z3998⟩,⟨⟨Z680,(R Z5038 u117 117),Z680,Z680⟩,⟨Z1646,(R Z5699 u100 100),Z1646,Z1646⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7729 u108 108),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,Z4302⟩,⟨⟨(R u65 Z853 65),(R Z5321 u114 114),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2047,(R Z6762 u52 52),Z2047,Z2047⟩,Z3471,(R Z4506 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4799 u93 93),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1171 71),Z5479,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2518 57),(R Z7031 u108 108),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3809⟩,⟨⟨(R u106 (R u74 Z482 74) 106),Z4945,(R u106 (R u74 Z482 74) 106),(R u106 (R u74 Z482 74) 106)⟩,⟨(R u92 (R u84 Z1429 84) 92),(R (R Z5594 u100 100) u117 117),(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨Z2878,(R Z7479 u108 108),Z2878,Z2878⟩,Z4055⟩,⟨⟨(R u7 Z722 7),(R Z5196 u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1788,(R Z5804 u114 114),Z1788,Z1788⟩,⟨(R u126 Z3302 126),Z7824,(R u126 Z3302 126),(R u126 Z3302 126)⟩,Z4358⟩,⟨⟨Z932,Z5350,Z932,Z932⟩,⟨Z2207,(R Z6814 u108 108),Z2207,Z2207⟩,Z3528,Z4665⟩⟩,⟨⟨⟨(R u7 Z317 7),(R (R Z4822 u93 93) u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1210,(R Z5504 u117 117),Z1210,Z1210⟩,⟨Z2640,Z7224,Z2640,Z2640⟩,Z3863⟩,⟨⟨Z538,(R Z4966 u93 93),Z538,Z538⟩,⟨(R u126 Z1539 126),(R Z5637 u127 127),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2927,(R Z7559 u52 52),Z2927,Z2927⟩,Z4191⟩,⟨⟨Z765,(R (R Z5231 u93 93) u117 117),Z765,Z765⟩,⟨(R (R Z1893 u38 38) u45 45),(R (R Z5849 u117 117) u127 127),(R (R Z1893 u38 38) u45 45),(R (R Z1893 u38 38) u45 45)⟩,Z3337,(R (R Z4407 u93 93) u117 117)⟩,⟨⟨(R u92 (R u84 Z1014 84) 92),(R Z5397 u114 114),(R u92 (R u84 Z1014 84) 92),(R u92 (R u84 Z1014 84) 92)⟩,⟨Z2259,Z6866,Z2259,Z2259⟩,Z3579,Z4702⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4747 u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1105,(R (R Z5419 u93 93) u100 100),Z1105,Z1105⟩,⟨(R u109 Z2438 109),(R Z6942 u108 108),(R u109 Z2438 109),(R u109 Z2438 109)⟩,Z3661⟩,⟨⟨(R u7 Z340 7),(R Z4870 u114 114),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1276 121),(R Z5552 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7292 u52 52),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3973⟩,⟨⟨Z620,(R Z4997 u100 100),Z620,Z620⟩,⟨(R Z1604 u127 127),(R (R Z5687 u100 100) u114 114),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u57 Z3030 57),(R Z7658 u52 52),(R u57 Z3030 57),(R u57 Z3030 57)⟩,Z4278⟩,⟨⟨Z807,(R Z5297 u127 127),Z807,Z807⟩,⟨(R u7 Z1997 7),(R Z5872 u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3425,(R Z4466 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4784,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1139 7),(R Z5445 u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2490,Z7002,Z2490,Z2490⟩,Z3776⟩,⟨⟨(R u1 Z398 1),(R Z4899 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u92 Z1372 92),(R (R Z5577 u93 93) u117 117),(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨Z2837,(R Z7430 u108 108),Z2837,Z2837⟩,Z4022⟩,⟨⟨Z686,(R Z5042 u114 114),Z686,Z686⟩,⟨Z1652,(R (R (R Z5704 u100 100) u117 117) u127 127),Z1652,Z1652⟩,⟨(R u92 Z3106 92),(R Z7780 u52 52),(R u92 Z3106 92),(R u92 Z3106 92)⟩,Z4308⟩,⟨⟨Z864,(R (R Z5328 u93 93) u100 100),Z864,Z864⟩,⟨(R u102 Z2059 102),Z6784,(R u102 Z2059 102),(R u102 Z2059 102)⟩,Z3491,Z4601⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4807 u114 114),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1182,(R Z5490 u117 117),Z1182,Z1182⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7188,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3828⟩,⟨⟨Z496,(R Z4951 u127 127),Z496,Z496⟩,⟨(R u92 (R u84 Z1434 84) 92),Z5618,(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z7485 u108 108),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,(R Z4066 u93 93)⟩,⟨⟨(R u71 Z736 71),Z5206,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1814 u97 97) u100 100),Z5808,(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨(R u126 Z3306 126),(R (R Z7828 u52 52) u108 108),(R u126 Z3306 126),(R u126 Z3306 126)⟩,(R Z4371 u93 93)⟩,⟨⟨(R u84 Z945 84),(R (R Z5357 u100 100) u114 114),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z2214,Z6834,Z2214,Z2214⟩,Z3545,(R Z4671 u127 127)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z4826 u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1219 84),(R Z5508 u127 127),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2651,(R Z7244 u108 108),Z2651,Z2651⟩,Z3875⟩,⟨⟨Z544,(R Z4974 u93 93),Z544,Z544⟩,⟨(R u126 Z1546 126),(R Z5641 u114 114),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u57 Z2939 57),(R Z7601 u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4206 u100 100)⟩,⟨⟨Z772,Z5238,Z772,Z772⟩,⟨(R u102 (R u98 Z1957 98) 102),(R Z5855 u114 114),(R u102 (R u98 Z1957 98) 102),(R u102 (R u98 Z1957 98) 102)⟩,Z3352,(R Z4416 u93 93)⟩,⟨⟨Z1032,Z5401,Z1032,Z1032⟩,⟨(R u109 Z2336 109),(R Z6874 u108 108),(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3594,(R Z4715 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4768,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1116,(R Z5426 u93 93),Z1116,Z1116⟩,⟨(R u46 Z2455 46),Z6959,(R u46 Z2455 46),(R u46 Z2455 46)⟩,Z3696⟩,⟨⟨(R u7 Z344 7),(R Z4875 u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),(R (R Z5558 u93 93) u127 127),(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58)⟩,⟨(R Z2745 u61 61),(R Z7349 u108 108),(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3983⟩,⟨⟨(R Z646 u93 93),(R (R Z5001 u100 100) u127 127),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5691 u100 100),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z3046 121),Z7713,(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4287⟩,⟨⟨(R u1 Z814 1),(R Z5301 u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u71 Z2016 71),Z6750,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3441,(R Z4479 u100 100)⟩⟩,⟨⟨⟨Z141,Z4790,Z141,Z141⟩,⟨(R u7 Z1146 7),(R (R Z5450 u100 100) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2503 u108 108) u110 110),Z7008,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,Z3784⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R Z4925 u100 100),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R u92 Z1377 92),(R (R Z5582 u93 93) u117 117),(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨Z2843,Z7456,Z2843,Z2843⟩,Z4030⟩,⟨⟨(R u74 Z695 74),(R Z5047 u117 117),(R u74 Z695 74),(R u74 Z695 74)⟩,⟨(R u1 Z1675 1),(R Z5796 u114 114),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u126 Z3203 126),(R Z7789 u52 52),(R u126 Z3203 126),(R u126 Z3203 126)⟩,(R Z4315 u93 93)⟩,⟨⟨Z884,(R (R Z5336 u93 93) u117 117),Z884,Z884⟩,⟨(R Z2081 u100 100),Z6790,(R Z2081 u100 100),(R Z2081 u100 100)⟩,Z3501,Z4610⟩⟩,⟨⟨⟨(R Z269 u38 38),Z4811,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1196,(R (R Z5495 u114 114) u117 117),Z1196,Z1196⟩,⟨Z2625,(R Z7198 u108 108),Z2625,Z2625⟩,Z3833⟩,⟨⟨Z503,Z4957,Z503,Z503⟩,⟨(R u92 Z1439 92),Z5622,(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨Z2914,Z7513,Z2914,Z2914⟩,(R Z4099 u114 114)⟩,⟨⟨(R u71 Z745 71),(R Z5210 u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1825,Z5814,Z1825,Z1825⟩,⟨Z3319,(R (R Z7838 u52 52) u108 108),Z3319,Z3319⟩,(R Z4386 u93 93)⟩,⟨⟨Z969,(R Z5361 u100 100),Z969,Z969⟩,⟨(R (R Z2239 u105 105) u108 108),Z6849,(R (R Z2239 u105 105) u108 108),(R (R Z2239 u105 105) u108 108)⟩,Z3564,(R Z4682 u114 114)⟩⟩,⟨⟨⟨(R u71 Z326 71),(R Z4834 u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1224,(R (R Z5515 u93 93) u114 114),Z1224,Z1224⟩,⟨Z2660,(R Z7263 u52 52),Z2660,Z2660⟩,Z3883⟩,⟨⟨Z553,(R (R Z4978 u93 93) u127 127),Z553,Z553⟩,⟨Z1555,(R Z5646 u127 127),Z1555,Z1555⟩,⟨(R u57 Z2947 57),(R Z7614 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4239 u117 117)⟩,⟨⟨Z777,(R Z5249 u100 100),Z777,Z777⟩,⟨(R u102 Z1966 102),(R (R (R Z5859 u114 114) u117 117) u127 127),(R u102 Z1966 102),(R u102 Z1966 102)⟩,Z3372,Z4435⟩,⟨⟨(R Z1072 u117 117),(R Z5405 u114 114),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),(R Z6878 u108 108),(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125)⟩,Z3615,Z4724⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4772 u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1124,(R Z5431 u100 100),Z1124,Z1124⟩,⟨Z2461,(R Z6969 u52 52),Z2461,Z2461⟩,Z3742⟩,⟨⟨(R u71 Z364 71),Z4886,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u92 (R u74 Z1326 74) 92),(R Z5569 u93 93),(R u92 (R u74 Z1326 74) 92),(R u92 (R u74 Z1326 74) 92)⟩,⟨Z2825,(R (R Z7393 u52 52) u108 108),Z2825,Z2825⟩,Z3990⟩,⟨⟨(R u46 Z661 46),Z5027,(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R u92 Z1638 92),(R (R Z5695 u100 100) u114 114),(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨(R u121 Z3059 121),(R Z7719 u108 108),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4297 u117 117)⟩,⟨⟨(R u65 Z845 65),Z5310,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u71 Z2023 71),Z6757,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3447,(R (R Z4490 u100 100) u114 114)⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),(R Z4795 u117 117),(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,⟨(R u71 Z1163 71),Z5474,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2509 57),(R Z7020 u52 52),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3801⟩,⟨⟨(R u106 (R u74 Z470 74) 106),Z4935,(R u106 (R u74 Z470 74) 106),(R u106 (R u74 Z470 74) 106)⟩,⟨(R u92 Z1424 92),(R Z5589 u100 100),(R u92 Z1424 92),(R u92 Z1424 92)⟩,⟨(R (R Z2873 u117 117) u127 127),Z7469,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,Z4042⟩,⟨⟨(R u7 Z710 7),(R Z5052 u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1770,Z5800,Z1770,Z1770⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7796 u52 52),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,Z4334⟩,⟨⟨(R u84 Z891 84),Z5345,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z2194,Z6801,Z2194,Z2194⟩,Z3519,(R Z4651 u114 114)⟩⟩,⟨⟨⟨(R u102 Z293 102),(R Z4817 u93 93),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R Z1203 u20 20),(R Z5499 u117 117),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2633,Z7210,Z2633,Z2633⟩,Z3859⟩,⟨⟨Z518,(R Z4962 u117 117),Z518,Z518⟩,⟨(R (R Z1469 u30 30) u61 61),Z5633,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2923,Z7547,Z2923,Z2923⟩,Z4114⟩,⟨⟨(R u71 Z751 71),(R Z5222 u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1842 u34 34) u52 52),(R Z5840 u114 114),(R (R Z1842 u34 34) u52 52),(R (R Z1842 u34 34) u52 52)⟩,⟨Z3325,(R (R Z7849 u52 52) u108 108),Z3325,Z3325⟩,(R Z4396 u93 93)⟩,⟨⟨(R u92 (R u84 Z1007 84) 92),Z5385,(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,⟨Z2249,(R Z6854 u52 52),Z2249,Z2249⟩,Z3570,(R Z4688 u114 114)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z4840 u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1232,(R (R Z5523 u93 93) u100 100),Z1232,Z1232⟩,⟨Z2664,Z7275,Z2664,Z2664⟩,Z3915⟩,⟨⟨(R Z571 u28 28),Z4986,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1563,(R Z5652 u127 127),Z1563,Z1563⟩,⟨(R u121 Z2962 121),(R Z7623 u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4251 u127 127)⟩,⟨⟨Z783,(R Z5256 u100 100),Z783,Z783⟩,⟨(R u7 Z1984 7),(R Z5863 u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3378,(R Z4447 u114 114)⟩,⟨⟨Z1076,Z5410,Z1076,Z1076⟩,⟨Z2407,Z6882,Z2407,Z2407⟩,Z3620,(R Z4732 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4742,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5415,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u109 Z2429 109),Z6923,(R u109 Z2429 109),(R u109 Z2429 109)⟩,Z3653⟩,⟨⟨(R u7 Z336 7),(R Z4847 u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1265 121),(R (R Z5529 u93 93) u100 100),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u84 Z2710 84),(R Z7287 u108 108),(R u84 Z2710 84),(R u84 Z2710 84)⟩,Z3963⟩,⟨⟨(R u92 (R u74 Z584 74) 92),(R Z4993 u100 100),(R u92 (R u74 Z584 74) 92),(R u92 (R u74 Z584 74) 92)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5677 u100 100),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u57 Z3021 57),Z7634,(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4263⟩,⟨⟨Z803,Z5283,Z803,Z803⟩,⟨(R u7 Z1993 7),(R Z5869 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3388,Z4459⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4781,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5439 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2479 u64 64),Z6981,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3762⟩,⟨⟨(R u71 Z370 71),(R Z4892 u114 114),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1361,(R (R Z5574 u93 93) u114 114),Z1361,Z1361⟩,⟨Z2833,Z7420,Z2833,Z2833⟩,(R Z4002 u100 100)⟩,⟨⟨Z681,Z5039,Z681,Z681⟩,⟨(R u92 Z1649 92),(R (R Z5701 u100 100) u127 127),(R u92 Z1649 92),(R u92 Z1649 92)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7777,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,Z4303⟩,⟨⟨(R u65 Z854 65),(R Z5323 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2048,(R Z6775 u108 108),Z2048,Z2048⟩,Z3472,(R Z4508 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4800,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1172 71),(R Z5480 u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2548 121),(R (R Z7032 u52 52) u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3823⟩,⟨⟨(R u106 (R u74 Z485 74) 106),(R Z4946 u114 114),(R u106 (R u74 Z485 74) 106),(R u106 (R u74 Z485 74) 106)⟩,⟨(R u92 Z1430 92),(R Z5595 u100 100),(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨Z2888,(R Z7481 u52 52),Z2888,Z2888⟩,Z4058⟩,⟨⟨(R u7 Z723 7),Z5201,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1791,(R Z5805 u114 114),Z1791,Z1791⟩,⟨(R u126 Z3303 126),(R Z7825 u52 52),(R u126 Z3303 126),(R u126 Z3303 126)⟩,Z4362⟩,⟨⟨(R Z938 u20 20),(R Z5351 u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2210,Z6815,Z2210,Z2210⟩,Z3530,Z4666⟩⟩,⟨⟨⟨(R u71 Z318 71),(R Z4823 u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1212,(R (R Z5505 u117 117) u127 127),Z1212,Z1212⟩,⟨Z2642,(R Z7225 u52 52),Z2642,Z2642⟩,Z3864⟩,⟨⟨Z540,(R (R Z4967 u93 93) u100 100),Z540,Z540⟩,⟨(R u126 Z1541 126),(R Z5638 u114 114),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2928,(R Z7561 u108 108),Z2928,Z2928⟩,Z4195⟩,⟨⟨Z768,(R Z5233 u93 93),Z768,Z768⟩,⟨(R u109 (R u102 Z1899 102) 109),(R Z5852 u127 127),(R u109 (R u102 Z1899 102) 109),(R u109 (R u102 Z1899 102) 109)⟩,Z3339,(R Z4411 u93 93)⟩,⟨⟨(R u92 (R u84 Z1016 84) 92),Z5398,(R u92 (R u84 Z1016 84) 92),(R u92 (R u84 Z1016 84) 92)⟩,⟨Z2260,(R Z6867 u52 52),Z2260,Z2260⟩,Z3589,(R Z4706 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4748,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1110,(R Z5422 u93 93),Z1110,Z1110⟩,⟨(R u109 Z2440 109),(R Z6944 u52 52),(R u109 Z2440 109),(R u109 Z2440 109)⟩,Z3663⟩,⟨⟨(R u7 Z341 7),(R Z4872 u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1277 121),(R (R Z5553 u93 93) u114 114),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7298,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3974⟩,⟨⟨(R Z621 u45 45),(R (R Z4998 u100 100) u117 117),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5688 u100 100),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u57 Z3031 57),Z7659,(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4279⟩,⟨⟨Z809,(R Z5298 u114 114),Z809,Z809⟩,⟨(R u71 Z2010 71),Z6724,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3428,(R Z4467 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4785 u93 93),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1141 7),(R Z5447 u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2500,Z7003,Z2500,Z2500⟩,Z3778⟩,⟨⟨(R u1 Z401 1),(R (R Z4900 u117 117) u127 127),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u92 Z1373 92),(R Z5579 u93 93),(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨Z2839,Z7433,Z2839,Z2839⟩,Z4023⟩,⟨⟨(R u74 Z689 74),(R (R Z5043 u114 114) u117 117),(R u74 Z689 74),(R u74 Z689 74)⟩,⟨Z1656,(R Z5705 u100 100),Z1656,Z1656⟩,⟨(R u92 Z3115 92),(R Z7785 u52 52),(R u92 Z3115 92),(R u92 Z3115 92)⟩,(R Z4310 u127 127)⟩,⟨⟨Z873,(R Z5333 u93 93),Z873,Z873⟩,⟨(R u102 Z2070 102),Z6786,(R u102 Z2070 102),(R u102 Z2070 102)⟩,Z3495,Z4602⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4808,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1184,Z5492,Z1184,Z1184⟩,⟨(R (R (R Z2585 u34 34) u54 54) u58 58),Z7191,(R (R (R Z2585 u34 34) u54 54) u58 58),(R (R (R Z2585 u34 34) u54 54) u58 58)⟩,Z3829⟩,⟨⟨Z497,(R Z4952 u93 93),Z497,Z497⟩,⟨(R u92 (R u84 Z1435 84) 92),(R Z5619 u114 114),(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨Z2909,(R Z7488 u52 52),Z2909,Z2909⟩,(R Z4067 u93 93)⟩,⟨⟨(R u71 Z739 71),(R Z5207 u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1815 u97 97) u100 100),(R Z5810 u127 127),(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨(R Z3315 u127 127),(R Z7829 u108 108),(R Z3315 u127 127),(R Z3315 u127 127)⟩,(R (R Z4373 u93 93) u100 100)⟩,⟨⟨(R u84 Z947 84),(R Z5358 u100 100),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R Z2236 u105 105) u108 108),(R Z6835 u108 108),(R (R Z2236 u105 105) u108 108),(R (R Z2236 u105 105) u108 108)⟩,Z3546,(R Z4675 u114 114)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4829,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1220 84),(R (R Z5509 u93 93) u100 100),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2655,Z7258,Z2655,Z2655⟩,Z3880⟩,⟨⟨Z545,(R (R Z4975 u93 93) u117 117),Z545,Z545⟩,⟨(R Z1547 u93 93),(R (R Z5642 u114 114) u127 127),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R u57 Z2941 57),Z7602,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4218⟩,⟨⟨Z774,(R Z5241 u114 114),Z774,Z774⟩,⟨(R u102 Z1960 102),(R (R Z5856 u114 114) u127 127),(R u102 Z1960 102),(R u102 Z1960 102)⟩,Z3353,(R (R Z4419 u93 93) u127 127)⟩,⟨⟨Z1038,(R Z5402 u127 127),Z1038,Z1038⟩,⟨(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),Z6875,(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125)⟩,Z3596,(R Z4716 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4769,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1119,(R (R Z5427 u93 93) u117 117),Z1119,Z1119⟩,⟨(R u46 Z2456 46),Z6962,(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3716⟩,⟨⟨(R u71 Z361 71),(R Z4883 u114 114),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R Z1312 u10 10) u28 28) u58 58),(R (R Z5566 u93 93) u114 114),(R (R (R Z1312 u10 10) u28 28) u58 58),(R (R (R Z1312 u10 10) u28 28) u58 58)⟩,⟨(R u126 (R u102 Z2812 102) 126),Z7364,(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩,Z3985⟩,⟨⟨Z652,Z5022,Z652,Z652⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5692 u100 100) u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z3047 121),(R Z7714 u108 108),(R u121 Z3047 121),(R u121 Z3047 121)⟩,Z4288⟩,⟨⟨(R u1 Z817 1),(R (R Z5302 u114 114) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u71 Z2018 71),Z6751,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3443,(R Z4485 u100 100)⟩⟩,⟨⟨⟨Z156,Z4792,Z156,Z156⟩,⟨(R u7 Z1148 7),(R Z5451 u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2504 u110 110),Z7017,(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3786⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z4928,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨Z1393,(R (R (R Z5583 u93 93) u117 117) u127 127),Z1393,Z1393⟩,⟨Z2857,(R Z7457 u108 108),Z2857,Z2857⟩,(R Z4033 u117 117)⟩,⟨⟨(R Z702 u110 110),Z5049,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1765,Z5797,Z1765,Z1765⟩,⟨(R u126 Z3208 126),(R Z7791 u108 108),(R u126 Z3208 126),(R u126 Z3208 126)⟩,Z4318⟩,⟨⟨(R Z885 u20 20),(R Z5338 u93 93),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u57 Z2097 57),(R Z6791 u52 52),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3505,Z4614⟩⟩,⟨⟨⟨(R Z270 u38 38),(R Z4812 u127 127),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1197,(R Z5496 u114 114),Z1197,Z1197⟩,⟨Z2629,Z7199,Z2629,Z2629⟩,Z3835⟩,⟨⟨Z512,Z4959,Z512,Z512⟩,⟨(R u92 (R u84 Z1440 84) 92),Z5623,(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨Z2916,(R Z7518 u108 108),Z2916,Z2916⟩,Z4102⟩,⟨⟨(R u71 Z746 71),(R Z5218 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1827,(R Z5816 u127 127),Z1827,Z1827⟩,⟨Z3320,(R Z7843 u108 108),Z3320,Z3320⟩,(R Z4387 u93 93)⟩,⟨⟨(R u92 (R u84 Z998 84) 92),(R (R Z5362 u100 100) u127 127),(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨(R Z2241 u105 105),Z6851,(R Z2241 u105 105),(R Z2241 u105 105)⟩,Z3566,(R Z4683 u114 114)⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4835,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u84 Z1226 84),(R Z5516 u93 93),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2661,Z7272,Z2661,Z2661⟩,Z3884⟩,⟨⟨Z555,(R Z4979 u100 100),Z555,Z555⟩,⟨Z1557,(R Z5648 u117 117),Z1557,Z1557⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7615,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4243⟩,⟨⟨Z778,(R Z5251 u100 100),Z778,Z778⟩,⟨(R u102 (R u98 Z1969 98) 102),(R Z5860 u114 114),(R u102 (R u98 Z1969 98) 102),(R u102 (R u98 Z1969 98) 102)⟩,Z3373,Z4442⟩,⟨⟨(R (R Z1073 u93 93) u117 117),(R Z5406 u114 114),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R (R Z6879 u52 52) u108 108),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3616,(R Z4726 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4775,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1125,Z5434,Z1125,Z1125⟩,⟨Z2463,Z6973,Z2463,Z2463⟩,Z3750⟩,⟨⟨(R u71 Z365 71),Z4887,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u92 (R u74 Z1328 74) 92),(R Z5570 u93 93),(R u92 (R u74 Z1328 74) 92),(R u92 (R u74 Z1328 74) 92)⟩,⟨Z2826,Z7406,Z2826,Z2826⟩,Z3991⟩,⟨⟨(R u46 Z667 46),(R Z5028 u127 127),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R u92 Z1639 92),(R (R Z5696 u100 100) u114 114),(R u92 Z1639 92),(R u92 Z1639 92)⟩,⟨(R u121 Z3060 121),(R Z7723 u108 108),(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R Z4298 u117 117)⟩,⟨⟨(R u65 Z847 65),(R Z5312 u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2030,Z6759,Z2030,Z2030⟩,Z3454,(R Z4494 u100 100)⟩⟩,⟨⟨⟨Z194,Z4796,Z194,Z194⟩,⟨(R u71 Z1165 71),(R Z5475 u114 114),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2512 57),Z7021,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3803⟩,⟨⟨(R u106 (R u74 Z473 74) 106),(R Z4938 u93 93),(R u106 (R u74 Z473 74) 106),(R u106 (R u74 Z473 74) 106)⟩,⟨(R u92 (R u84 Z1425 84) 92),(R Z5591 u100 100),(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z7470 u108 108),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,(R Z4046 u127 127)⟩,⟨⟨(R u7 Z714 7),(R (R Z5053 u117 117) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1771,(R Z5801 u127 127),Z1771,Z1771⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7819 u108 108),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,Z4342⟩,⟨⟨(R u84 Z901 84),(R Z5346 u114 114),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z2196,(R Z6802 u108 108),Z2196,Z2196⟩,Z3521,Z4654⟩⟩,⟨⟨⟨(R Z294 u66 66),(R Z4819 u93 93),(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R Z1205 u20 20),Z5501,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2634 u52 52),(R Z7211 u108 108),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3860⟩,⟨⟨Z519,Z4963,Z519,Z519⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5634 u117 117),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2924,(R Z7548 u108 108),Z2924,Z2924⟩,Z4115⟩,⟨⟨Z758,(R (R Z5223 u93 93) u100 100),Z758,Z758⟩,⟨(R Z1843 u52 52),(R Z5841 u114 114),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨Z3326,(R (R Z7851 u52 52) u108 108),Z3326,Z3326⟩,(R (R Z4399 u93 93) u114 114)⟩,⟨⟨(R u92 (R u84 Z1010 84) 92),(R Z5386 u117 117),(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨Z2250,Z6863,Z2250,Z2250⟩,Z3572,(R (R Z4689 u114 114) u127 127)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z4842 u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1235,(R (R Z5525 u93 93) u100 100),Z1235,Z1235⟩,⟨Z2665,(R Z7276 u52 52),Z2665,Z2665⟩,Z3923⟩,⟨⟨(R u74 Z573 74),(R Z4987 u117 117),(R u74 Z573 74),(R u74 Z573 74)⟩,⟨Z1565,(R Z5673 u100 100),Z1565,Z1565⟩,⟨(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125),(R Z7627 u108 108),(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125)⟩,Z4254⟩,⟨⟨Z787,(R (R Z5257 u100 100) u127 127),Z787,Z787⟩,⟨(R u7 Z1986 7),(R Z5864 u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3382,Z4450⟩,⟨⟨Z1077,(R Z5411 u127 127),Z1077,Z1077⟩,⟨Z2418,(R Z6883 u52 52),Z2418,Z2418⟩,Z3642,Z4734⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22560 ok22560)
