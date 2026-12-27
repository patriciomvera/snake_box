import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s37636 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 83572212072472) (lf 107762877497376) (lf 155653)) (node (lf 1008894837821472912) (lf 136347495497756) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 58829979623499) (lf 8412670166292385923136) (lf 58829979623499) (lf 58829979623499)) (node (lf 62129856929871) (lf 137999849750566) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 9740205143287027277830) (lf 7114014727) (lf 8191327254005001420868) (lf 9740205143287027277830)) (node (lf 58827831861283) (lf 1116987273641410604) (lf 58827831861283) (lf 58827831861283)) (node (lf 117112149942421) (lf 8265096220299510841420) (lf 117112149942421) (lf 117112149942421)) (node (lf 2089207) (lf 1130512370872401982) (lf 2089207) (lf 2089207))) (node (node (lf 12013756563) (lf 774702703623634968) (lf 12013756563) (lf 12013756563)) (node (lf 134152566751396) (lf 981883680853655604) (lf 134152566751396) (lf 134152566751396)) (node (lf 9224371956933029675162) (lf 1130525561388253192) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3260687) (lf 118756383326216) (lf 3260687) (lf 3260687))) (node (node (lf 972865490711117960) (lf 954857684640038940) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 12953567392) (lf 9371927874227233570870) (lf 12953567392) (lf 12953567392)) (node (lf 1892455) (lf 1103509462121775126) (lf 1892455) (lf 1892455)) (node (lf 3375445) (lf 7231871355800711905300) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1597573) (lf 98959536390155) (lf 127554355527716) (lf 1597573)) (node (lf 12013887651) (lf 1117009263874179100) (lf 12013887651) (lf 12013887651)) (node (lf 182524098199564) (lf 8855473088855513284672) (lf 182524098199564) (lf 182524098199564)) (node (lf 131957436235950) (lf 1130534359494672422) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 80999653353768227677749252) (lf 123154362794056) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3288703013) (lf 1116987273641525292) (lf 3288703013) (lf 3288703013)) (node (lf 16577667223) (lf 9372062998708729348180) (lf 16577667223) (lf 16577667223)) (node (lf 2089211) (lf 1130531062973005892) (lf 2089211) (lf 2089211))) (node (node (lf 117110136316053) (lf 9371765728147973521432) (lf 117110136316053) (lf 117110136316053)) (node (lf 1107989974220161190) (lf 8412670159695316156468) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 105785658228184424664121374) (lf 137998104920076) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3244315) (lf 81373255860236) (lf 3244315) (lf 3244315))) (node (node (lf 18143888236557) (lf 1008905279020367900) (lf 18143888236557) (lf 18143888236557)) (node (lf 14161633475) (lf 105560230330426) (lf 14161633475) (lf 14161633475)) (node (lf 135805324288199) (lf 1103492969715548186) (lf 135805324288199) (lf 135805324288199)) (node (lf 3490145) (lf 8191237155624174780436) (lf 3490145) (lf 3490145)))) (node (node (node (lf 4630585349) (lf 136348770959388) (lf 11408900138) (lf 4630585349)) (node (lf 15369281669) (lf 1117018059967332380) (lf 15369281669) (lf 15369281669)) (node (lf 6375989319) (lf 1035944469373550664) (lf 6375989319) (lf 6375989319)) (node (lf 2023669) (lf 2007088) (lf 2023669) (lf 2023669))) (node (node (lf 1187975) (lf 1144034161448697946) (lf 1187975) (lf 1187975)) (node (lf 4228243499) (lf 1080958476085968940) (lf 4228243499) (lf 4228243499)) (node (lf 53332287332377) (lf 1117018059967381604) (lf 53332287332377) (lf 53332287332377)) (node (lf 1148555360443678910) (lf 1130525565817438282) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 100615985504407) (lf 1008889885857742872) (lf 100615985504407) (lf 100615985504407)) (node (lf 532509) (lf 9371981916323250487348) (lf 532509) (lf 532509)) (node (lf 15101321437) (lf 1130491477332590612) (lf 15101321437) (lf 15101321437)) (node (lf 3309867) (lf 9395634188) (lf 3309867) (lf 3309867))) (node (node (lf 10805829783) (lf 1144014369366392860) (lf 10805829783) (lf 10805829783)) (node (lf 125908377182403) (lf 112157300195386) (lf 125908377182403) (lf 125908377182403)) (node (lf 66527500755045) (lf 1130507970812559392) (lf 66527500755045) (lf 66527500755045)) (node (lf 3285391) (lf 8781370837496880168982) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221798021) (lf 1116991672695062580) (lf 130855037943876) (lf 13221798021)) (node (lf 127005875298467) (lf 8486313016404165951532) (lf 127005875298467) (lf 127005875298467)) (node (lf 1745107) (lf 1144037459110920264) (lf 1745107) (lf 1745107)) (node (lf 2040053) (lf 138004682096688) (lf 2040053) (lf 2040053))) (node (node (lf 9731940489) (lf 810731499300290584) (lf 9731940489) (lf 9731940489)) (node (lf 11216124826914795126800) (lf 1026919677798334516) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 16711884953) (lf 1103475376321282056) (lf 16711884953) (lf 16711884953)) (node (lf 3547567) (lf 7305577260705321746440) (lf 3547567) (lf 3547567))) (node (node (lf 48930482233353) (lf 9371927857734559154200) (lf 48930482233353) (lf 48930482233353)) (node (lf 140200686117047) (lf 8486367065097252634678) (lf 140200686117047) (lf 140200686117047)) (node (lf 15504007331) (lf 1130491477466808342) (lf 15504007331) (lf 15504007331)) (node (lf 3227973) (lf 84672327663636) (lf 3227973) (lf 3227973))) (node (node (lf 35736342732825) (lf 981890277923356700) (lf 35736342732825) (lf 35736342732825)) (node (lf 15503777987) (lf 139646433312826) (lf 15503777987) (lf 15503777987)) (node (lf 16712016101) (lf 134701180649508) (lf 16712016101) (lf 16712016101)) (node (lf 3473785) (lf 7010483408616565243930) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 286727) (lf 954846693215076376) (lf 122056528871456) (lf 286727)) (node (lf 1008911880453030032) (lf 1008918473160097820) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 99740291179273090748661770) (lf 8412697187890150195264) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 69826438324327) (lf 1103489671985922086) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 684626317392527492) (lf 105562176553024) (lf 8560289158177139441734) (lf 684626317392527492)) (node (lf 90068884532267569981440010) (lf 864785693569187884) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 121510330671253) (lf 9150611993433217990732) (lf 121510330671253) (lf 121510330671253)) (node (lf 2023607) (lf 1103509464806129726) (lf 2023607) (lf 2023607))) (node (node (lf 29139004497941) (lf 7084360455804573614104) (lf 29139004497941) (lf 29139004497941)) (node (lf 1499191) (lf 98963160629300) (lf 1499191) (lf 1499191)) (node (lf 15101305051) (lf 1130534357481406472) (lf 15101305051) (lf 15101305051)) (node (lf 3195157) (lf 7305793433487435923464) (lf 3195157) (lf 3195157))) (node (node (lf 50031738724379) (lf 1035922479140667420) (lf 50031738724379) (lf 50031738724379)) (node (lf 1581216) (lf 9371972910223507357750) (lf 1581216) (lf 1581216)) (node (lf 57731273252903) (lf 1130493676758532122) (lf 57731273252903) (lf 57731273252903)) (node (lf 3342681) (lf 9932505108) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1597575) (lf 3892543499) (lf 104464745218086) (lf 1597575)) (node (lf 55528894341157) (lf 1035947767908483100) (lf 55528894341157) (lf 55528894341157)) (node (lf 13758980237) (lf 9372026958916594040896) (lf 13758980237) (lf 13758980237)) (node (lf 1974385) (lf 16845717546) (lf 1974385) (lf 1974385))) (node (node (lf 112711552835717) (lf 131950724382792) (lf 112711552835717) (lf 112711552835717)) (node (lf 130303739076749) (lf 9150539918246993887276) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966907031) (lf 8855473103149164445786) (lf 14966907031) (lf 14966907031)) (node (lf 2007277) (lf 1130514570432561222) (lf 2007277) (lf 2007277))) (node (node (lf 954862087250813074) (lf 1143997876692008984) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 9076653868811560468630) (lf 9150539922645040398388) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 140202833862875) (lf 1103489670241091596) (lf 140202833862875) (lf 140202833862875)) (node (lf 3277089) (lf 82472767504396) (lf 3277089) (lf 3277089))) (node (node (lf 1946329101) (lf 1080962874132037660) (lf 1946329101) (lf 1946329101)) (node (lf 55530505150531) (lf 112155286896698) (lf 55530505150531) (lf 55530505150531)) (node (lf 127008828350631) (lf 1103509462390210586) (lf 127008828350631) (lf 127008828350631)) (node (lf 3424613) (lf 8191246162823429537812) (lf 3424613) (lf 3424613)))) (node (node (node (lf 2483200005) (lf 94567328710700) (lf 127554758180906) (lf 2483200005)) (node (lf 8412526040113556504708) (lf 1144040757645852700) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15101173905) (lf 1144030862041055304) (lf 15101173905) (lf 15101173905)) (node (lf 2007219) (lf 138001863180336) (lf 2007219) (lf 2007219))) (node (node (lf 1433739) (lf 1080987064931844192) (lf 1433739) (lf 1433739)) (node (lf 7449600047) (lf 7084369478396991160372) (lf 7449600047) (lf 7449600047)) (node (lf 66526963769417) (lf 9150666050922397696102) (lf 66526963769417) (lf 66526963769417)) (node (lf 3195139) (lf 1130534361910591562) (lf 3195139) (lf 3195139))) (node (node (lf 12282224791) (lf 1143997876692123672) (lf 12282224791) (lf 12282224791)) (node (lf 1564735) (lf 100060390441014) (lf 1564735) (lf 1564735)) (node (lf 15101305049) (lf 1130494775867523092) (lf 15101305049) (lf 15101305049)) (node (lf 3244337) (lf 111060070252556) (lf 3244337) (lf 3244337))) (node (node (lf 12819095707) (lf 116553870163996) (lf 12819095707) (lf 12819095707)) (node (lf 125908377182341) (lf 1035947767908483130) (lf 125908377182341) (lf 125908377182341)) (node (lf 66527500755017) (lf 1130512368859136032) (lf 66527500755017) (lf 66527500755017)) (node (lf 3441009) (lf 104463671476246) (lf 3441009) (lf 3441009)))) (node (node (node (lf 319495) (lf 864791193341919286) (lf 127556637229126) (lf 319495)) (node (lf 15637733513) (lf 9371756731943835041836) (lf 15637733513) (lf 15637733513)) (node (lf 1794259) (lf 1117018059967332424) (lf 1794259) (lf 1794259)) (node (lf 2023543) (lf 16443293766) (lf 2023543) (lf 2023543))) (node (node (lf 1187977) (lf 83567715778584) (lf 1187977) (lf 1187977)) (node (lf 3691421747) (lf 1144013269854797876) (lf 3691421747) (lf 3691421747)) (node (lf 1117015867454554264) (lf 16442785800) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3227913) (lf 7231844327605877866504) (lf 3227913) (lf 3227913))) (node (node (lf 88520954929289) (lf 9150593950447406153752) (lf 88520954929289) (lf 88520954929289)) (node (lf 140200551833759) (lf 9371810780636921724982) (lf 140200551833759) (lf 140200551833759)) (node (lf 1603338648727339044) (lf 137998776008726) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3211591) (lf 7969687075554907602964) (lf 3211591) (lf 3211591))) (node (node (lf 53330676293657) (lf 105560230330396) (lf 53330676293657) (lf 53330676293657)) (node (lf 40136939708425) (lf 954868679756546112) (lf 40136939708425) (lf 40136939708425)) (node (lf 1630363545429098570) (lf 1130507971080994852) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3219847) (lf 91269800181786) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 286739) (lf 1026904287253135384) (lf 7969876233336327274528) (lf 286739)) (node (lf 2886000675) (lf 1117004865827602460) (lf 2886000675) (lf 2886000675)) (node (lf 981896882577490058) (lf 8486511185782886891584) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 110620845065368920025317422) (lf 1130514568285077542) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 352267) (lf 1080969471201902599) (lf 352267) (lf 352267)) (node (lf 94569476931722) (lf 918828887084433452) (lf 94569476931722) (lf 94569476931722)) (node (lf 9003002017000365523092) (lf 9371927890719907987540) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 206716307161176) (lf 1130512371275055172) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 83417800140907063963435012) (lf 8412526029114077249560) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11437512784544503578646) (lf 7822338320538517733428) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101305037) (lf 1130491476795719692) (lf 15101305037) (lf 15101305037)) (node (lf 3162391) (lf 7969885227341442498568) (lf 3162391) (lf 3162391))) (node (node (lf 85232590831888008332066826) (lf 1144008871808172060) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 5033746499) (lf 9372062982216054931510) (lf 5033746499) (lf 5033746499)) (node (lf 61029808136231) (lf 137999044444186) (lf 61029808136231) (lf 61029808136231)) (node (lf 3473755) (lf 108861583835156) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1335443) (lf 9328721948) (lf 118758396592166) (lf 1335443)) (node (lf 15369281699) (lf 1035951066443415580) (lf 15369281699) (lf 15369281699)) (node (lf 13758931085) (lf 1026932871938015304) (lf 13758931085) (lf 13758931085)) (node (lf 202317723664432) (lf 1130514568553513002) (lf 202317723664432) (lf 202317723664432))) (node (node (lf 918828891648401546) (lf 981901276328181844) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1062944631225090188) (lf 8486511174787770613804) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 999917878626533526) (lf 1144034160576118874) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 2089087) (lf 1130525565549002822) (lf 2089087) (lf 2089087))) (node (node (lf 1237015) (lf 8412580072309605793816) (lf 1237015) (lf 1237015)) (node (lf 34638576050203) (lf 9150593965840568942644) (lf 34638576050203) (lf 34638576050203)) (node (lf 17114587355) (lf 1103500665357533196) (lf 17114587355) (lf 17114587355)) (node (lf 3227943) (lf 7305604284502109274124) (lf 3227943) (lf 3227943))) (node (node (lf 4228128799) (lf 864791188308672540) (lf 4228128799) (lf 4228128799)) (node (lf 55531042086981) (lf 125351037042746) (lf 55531042086981) (lf 55531042086981)) (node (lf 9076870068535266394310) (lf 1130493677161185312) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3424615) (lf 8560262109091584475156) (lf 3424615) (lf 3424615)))) (node (node (node (lf 10000343173) (lf 1144008872681259052) (lf 14496235568) (lf 10000343173)) (node (lf 10847144907794593103878) (lf 1144046255204073500) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15034056848) (lf 119853881704520) (lf 15034056848) (lf 15034056848)) (node (lf 2023603) (lf 138002265882672) (lf 2023603) (lf 2023603))) (node (node (lf 783713206245867654) (lf 1080989264223535204) (lf 783713206245867654) (lf 783713206245867654)) (node (lf 12819226791) (lf 8855256909476329340980) (lf 12819226791) (lf 12819226791)) (node (lf 12691792317210304249880) (lf 1130484879457419272) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3260675) (lf 1130534362850115672) (lf 3260675) (lf 3260675))) (node (node (lf 13745439023113) (lf 8265096191712208519192) (lf 13745439023113) (lf 13745439023113)) (node (lf 69823350956087) (lf 1035927976698921014) (lf 69823350956087) (lf 69823350956087)) (node (lf 1859683) (lf 16442884116) (lf 1859683) (lf 1859683)) (node (lf 3424567) (lf 130851279847436) (lf 3424567) (lf 3424567))) (node (node (lf 14966841503) (lf 126450682773532) (lf 14966841503) (lf 14966841503)) (node (lf 1026937276495052932) (lf 1117018059967332410) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 66528037642313) (lf 1130525562998865952) (lf 66528037642313) (lf 66528037642313)) (node (lf 3391859) (lf 122055857782806) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1368199) (lf 105557411708939) (lf 127557845188696) (lf 1368199)) (node (lf 127554490237064) (lf 864785690750566444) (lf 127554490237064) (lf 127554490237064)) (node (lf 1744981) (lf 1117019159478976584) (lf 1744981) (lf 1744981)) (node (lf 8523800679) (lf 16443441240) (lf 8523800679) (lf 8523800679))) (node (node (lf 1812111379) (lf 1026904284635299864) (lf 1812111379) (lf 1812111379)) (node (lf 12148170915) (lf 8265006135112823734324) (lf 12148170915) (lf 12148170915)) (node (lf 1558297154224275530) (lf 1130511267736879112) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3178765) (lf 91268592222216) (lf 3178765) (lf 3178765))) (node (node (lf 119307817394325) (lf 9371981900930087698456) (lf 119307817394325) (lf 119307817394325)) (node (lf 1144019871287591070) (lf 1008906378532159542) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 130307766132933) (lf 1103489670912180246) (lf 130307766132933) (lf 130307766132933)) (node (lf 3342663) (lf 7305631310497920057364) (lf 3342663) (lf 3342663))) (node (node (lf 87046201075363972919787536) (lf 112155286896668) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 57730333745221) (lf 1035933474257174592) (lf 57730333745221) (lf 57730333745221)) (node (lf 16175177933) (lf 1130512369127571492) (lf 16175177933) (lf 16175177933)) (node (lf 3408255) (lf 118757591285786) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1106053) (lf 1143997877296545816) (lf 93469494558756) (lf 1106053)) (node (lf 15235063971) (lf 1026937269984591900) (lf 15235063971) (lf 15235063971)) (node (lf 119860392116362) (lf 8486529200181396406336) (lf 119860392116362) (lf 119860392116362)) (node (lf 140203907735727) (lf 1130525563401519142) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1400971) (lf 116557292929096) (lf 1400971) (lf 1400971)) (node (lf 3288703019) (lf 1026915279751938092) (lf 3288703019) (lf 3288703019)) (node (lf 14967054535) (lf 8855464092651374805076) (lf 14967054535) (lf 14967054535)) (node (lf 136905708437736) (lf 1130522266879852612) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 117108257235091) (lf 9150395792063801491480) (lf 117108257235091) (lf 117108257235091)) (node (lf 105015642742935) (lf 9150503893848021368884) (lf 105015642742935) (lf 105015642742935)) (node (lf 69825498701915) (lf 1130494775330652172) (lf 69825498701915) (lf 69825498701915)) (node (lf 3293463) (lf 8191327221019652587528) (lf 3293463) (lf 3293463))) (node (node (lf 119857371897994) (lf 98960878764060) (lf 119857371897994) (lf 119857371897994)) (node (lf 15235326147) (lf 981890277923356730) (lf 15235326147) (lf 15235326147)) (node (lf 128108608643271) (lf 1103489671180615706) (lf 128108608643271) (lf 128108608643271)) (node (lf 3318163) (lf 127553281785876) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1089541) (lf 123154362794012) (lf 7305793449980110340134) (lf 1089541)) (node (lf 11611185285) (lf 1144037459110920220) (lf 11611185285) (lf 11611185285)) (node (lf 8707854107422429315212) (lf 1117004865827602504) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 974947) (lf 1130525563669954602) (lf 974947) (lf 974947))) (node (node (lf 647199) (lf 1117009265149542484) (lf 647199) (lf 647199)) (node (lf 3288719399) (lf 9150611975841031946284) (lf 3288719399) (lf 3288719399)) (node (lf 1108007568218308758) (lf 8855473108646722584676) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 1720444884563509310) (lf 1130534361642156102) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 10256632915856673923078) (lf 9150449835259330035736) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 483373) (lf 9150611980239078457396) (lf 483373) (lf 483373)) (node (lf 53332690018337) (lf 1130531059214909452) (lf 53332690018337) (lf 53332690018337)) (node (lf 3162411) (lf 90169349013516) (lf 3162411) (lf 3162411))) (node (node (lf 6375596059) (lf 1026920777309929500) (lf 6375596059) (lf 6375596059)) (node (lf 97926681115941660810297348) (lf 136347495497786) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9076870068535266164902) (lf 1130496975696117792) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3441003) (lf 7305604289999667413014) (lf 3441003) (lf 3441003)))) (node (node (node (lf 11074117765) (lf 98965106786356) (lf 111063828348996) (lf 11074117765)) (node (lf 15503515811) (lf 7527082324569524437036) (lf 15503515811) (lf 15503515811)) (node (lf 1728595) (lf 1026943867054456904) (lf 1728595) (lf 1728595)) (node (lf 1859795) (lf 138003608223792) (lf 1859795) (lf 1859795))) (node (node (lf 3288473613) (lf 1117019160485757030) (lf 3288473613) (lf 3288473613)) (node (lf 62126769446957) (lf 918833285130829876) (lf 62126769446957) (lf 62126769446957)) (node (lf 16711885013) (lf 1103472077786349576) (lf 16711885013) (lf 16711885013)) (node (lf 3350935) (lf 1130534363252768862) (lf 3350935) (lf 3350935))) (node (node (lf 48929945346057) (lf 8855392002071987912728) (lf 48929945346057) (lf 48929945346057)) (node (lf 96114251527134608588390430) (lf 1144014369366425654) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 15504023779) (lf 1103509461987557396) (lf 15504023779) (lf 15504023779)) (node (lf 3309887) (lf 7231799298206673846292) (lf 3309887) (lf 3309887))) (node (node (lf 35736342749213) (lf 139646432919580) (lf 35736342749213) (lf 35736342749213)) (node (lf 98531217785703672605851654) (lf 1117019159478976570) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16175145191) (lf 1130534359092019232) (lf 16175145191) (lf 16175145191)) (node (lf 3375481) (lf 8191246163922941165590) (lf 3375481) (lf 3375481)))) (node (node (node (lf 9739988966106397196292) (lf 116557561364538) (lf 8560172060188781084734) (lf 9739988966106397196292)) (node (lf 1400875) (lf 1026915279751823404) (lf 1400875) (lf 1400875)) (node (lf 12544182333624451366932) (lf 139646433312840) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16712130791) (lf 16846225512) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013707411) (lf 1116976278524887064) (lf 12013707411) (lf 12013707411)) (node (lf 1482805) (lf 9150449850652492824628) (lf 1482805) (lf 1482805)) (node (lf 122610379350171) (lf 1130514566271811592) (lf 122610379350171) (lf 122610379350171)) (node (lf 3293453) (lf 104462731952136) (lf 3293453) (lf 3293453))) (node (node (lf 7969714099905612644488) (lf 94561892663324) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 4362592305) (lf 8265096208204882935862) (lf 4362592305) (lf 4362592305)) (node (lf 9003074085041039229092) (lf 1103492969447112726) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3244363) (lf 738671705970737172) (lf 3244363) (lf 3244363))) (node (node (lf 106113677861009) (lf 125351037042716) (lf 106113677861009) (lf 106113677861009)) (node (lf 12101532535098123534404) (lf 1144019866924679232) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 15906480301) (lf 1130525563267301412) (lf 15906480301) (lf 15906480301)) (node (lf 83571943604235) (lf 90170691190816) (lf 83571943604235) (lf 83571943604235)))))) (node (node (node (node (node (lf 286725) (lf 810731505138958360) (lf 108862389141536) (lf 286725)) (node (lf 1008911880453079192) (lf 139646433034268) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 58829979639883) (lf 8486457142587358347328) (lf 58829979639883) (lf 58829979639883)) (node (lf 62129856929839) (lf 16443031590) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 9731907717) (lf 131950724382778) (lf 8560262135479863541828) (lf 9731907717)) (node (lf 90067113590792198824411146) (lf 1144008871808286764) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 121510599237829) (lf 9150539935839179931724) (lf 121510599237829) (lf 121510599237829)) (node (lf 17114783927) (lf 1130514569895690302) (lf 17114783927) (lf 17114783927))) (node (node (lf 14161240211) (lf 7822194189957278826520) (lf 14161240211) (lf 14161240211)) (node (lf 134152566751380) (lf 1008905279020531764) (lf 134152566751380) (lf 134152566751380)) (node (lf 9224371956933029609626) (lf 1103509461182251016) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3293455) (lf 122054918258696) (lf 3293455) (lf 3293455))) (node (node (lf 1269787) (lf 981879282806915100) (lf 1269787) (lf 1269787)) (node (lf 1581246) (lf 9150593966940080570422) (lf 1581246) (lf 1581246)) (node (lf 65428391796839) (lf 1130531059885998102) (lf 65428391796839) (lf 65428391796839)) (node (lf 3391829) (lf 8191102047635353419796) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1138823) (lf 98965375057948) (lf 93469628776486) (lf 1138823)) (node (lf 15235113123) (lf 1144030862041055260) (lf 15235113123) (lf 15235113123)) (node (lf 13758980293) (lf 9371981922920320254016) (lf 13758980293) (lf 13758980293)) (node (lf 139654084812974) (lf 134701583302698) (lf 139654084812974) (lf 139654084812974))) (node (node (lf 81000833945388945089052676) (lf 125353654517832) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 26941055082509) (lf 1144008871808401452) (lf 26941055082509) (lf 26941055082509)) (node (lf 14967005383) (lf 1026940568922259546) (lf 14967005383) (lf 14967005383)) (node (lf 2056411) (lf 1103512763743715396) (lf 2056411) (lf 2056411))) (node (node (lf 117110136283269) (lf 864774695634288664) (lf 117110136283269) (lf 117110136283269)) (node (lf 1107989974220161174) (lf 8486457135990288580660) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 12913288357932668928030) (lf 16442818572) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3178785) (lf 7010429357724455305228) (lf 3178785) (lf 3178785))) (node (node (lf 15944730714125) (lf 1026919677798285340) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235375299) (lf 1080969471201902650) (lf 15235375299) (lf 15235375299)) (node (lf 128108608413863) (lf 1130514567479771162) (lf 128108608413863) (lf 128108608413863)) (node (lf 3514795) (lf 8560172037099036901396) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1409392645) (lf 139647305891868) (lf 107763548586026) (lf 1409392645)) (node (lf 99517413499013) (lf 1144039658134208540) (lf 99517413499013) (lf 99517413499013)) (node (lf 7449731143) (lf 116555346772040) (lf 7449731143) (lf 7449731143)) (node (lf 2056437) (lf 2056240) (lf 2056437) (lf 2056437))) (node (node (lf 1302673) (lf 1026943869403299936) (lf 1302673) (lf 1302673)) (node (lf 7449468971) (lf 1144008871808679980) (lf 7449468971) (lf 7449468971)) (node (lf 66526426865737) (lf 1144039658134257764) (lf 66526426865737) (lf 66526426865737)) (node (lf 1148555360443547838) (lf 1103509465611436106) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 10671562903) (lf 1026904284635660312) (lf 10671562903) (lf 10671562903)) (node (lf 434221) (lf 1116991671688314932) (lf 434221) (lf 434221)) (node (lf 15101321433) (lf 1103472078591655956) (lf 15101321433) (lf 15101321433)) (node (lf 3326251) (lf 104463000387596) (lf 3326251) (lf 3326251))) (node (node (lf 12819112095) (lf 105557411708956) (lf 12819112095) (lf 12819112095)) (node (lf 125908377247941) (lf 1144026463994478650) (lf 125908377247941) (lf 125908377247941)) (node (lf 57731273498697) (lf 1103489671583268896) (lf 57731273498697) (lf 57731273498697)) (node (lf 3309935) (lf 90170020102166) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1105927) (lf 1116991672963498036) (lf 111063962566726) (lf 1105927)) (node (lf 8486322024707295297670) (lf 810742498040643628) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14698586323) (lf 1035953265466703944) (lf 14698586323) (lf 14698586323)) (node (lf 2007269) (lf 16443228222) (lf 2007269) (lf 2007269))) (node (node (lf 10805715085) (lf 819738698689249304) (lf 10805715085) (lf 10805715085)) (node (lf 91882494649641645491191824) (lf 98963160514612) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 123709622493337) (lf 1130496974085505032) (lf 123709622493337) (lf 123709622493337)) (node (lf 3383707) (lf 82472499068936) (lf 3383707) (lf 3383707))) (node (node (lf 88520954929301) (lf 8412724187497681911832) (lf 88520954929301) (lf 88520954929301)) (node (lf 140200686117039) (lf 864791191127326774) (lf 140200686117039) (lf 140200686117039)) (node (lf 1035953273856082082) (lf 1130493676490096662) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3260741) (lf 7010456383720266088468) (lf 3260741) (lf 3260741))) (node (node (lf 53328528777241) (lf 1008911876090232860) (lf 53328528777241) (lf 53328528777241)) (node (lf 126457193447558) (lf 1144046255204073530) (lf 126457193447558) (lf 126457193447558)) (node (lf 16712081641) (lf 137999715532836) (lf 16712081641) (lf 16712081641)) (node (lf 3506553) (lf 7305631313796454940698) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 155659) (lf 981868290979348504) (lf 127554087092256) (lf 155659)) (node (lf 1335331) (lf 1026932871938015260) (lf 1335331) (lf 1335331)) (node (lf 99740291233317385855918090) (lf 8855419045659984740416) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 61030076833871) (lf 1130511269750145062) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1138699) (lf 1026926274868150279) (lf 1138699) (lf 1138699)) (node (lf 783720904639398026) (lf 8855301941074556616748) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 9003002018649834406084) (lf 9372062994310682837068) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2039929) (lf 1130531062570352702) (lf 2039929) (lf 2039929))) (node (node (lf 46731190542357) (lf 810731500642664472) (lf 46731190542357) (lf 46731190542357)) (node (lf 34638307680279) (lf 1080962874132201524) (lf 34638307680279) (lf 34638307680279)) (node (lf 14832853205) (lf 1130484879725854732) (lf 14832853205) (lf 14832853205)) (node (lf 3227925) (lf 7969876220142187741192) (lf 3227925) (lf 3227925))) (node (node (lf 50031738740763) (lf 94565113888796) (lf 50031738740763) (lf 50031738740763)) (node (lf 1597507) (lf 9371981917422762115126) (lf 1597507) (lf 1597507)) (node (lf 61029808365639) (lf 1103473178505953306) (lf 61029808365639) (lf 61029808365639)) (node (lf 3359067) (lf 882786895388868628) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1204363) (lf 9328607260) (lf 107763280150566) (lf 1204363)) (node (lf 10773132750418740527108) (lf 1117012562409111580) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 112713566560397) (lf 9372062987713613070400) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856913457) (lf 1130507971483648042) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 774698310208405636) (lf 136348502523976) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 95119165653132) (lf 8486484153190006341676) (lf 95119165653132) (lf 95119165653132)) (node (lf 16577716375) (lf 9371981937213971415130) (lf 16577716375) (lf 16577716375)) (node (lf 2007261) (lf 1103500669249847366) (lf 2007261) (lf 2007261))) (node (node (lf 7822230218758660702340) (lf 864774696171208728) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4228341787) (lf 9371900851529957670964) (lf 4228341787) (lf 4228341787)) (node (lf 17114603743) (lf 1103490769752735756) (lf 17114603743) (lf 17114603743)) (node (lf 3195173) (lf 7305586270103599759372) (lf 3195173) (lf 3195173))) (node (node (lf 1302559) (lf 1116991671687872540) (lf 1302559) (lf 1302559)) (node (lf 46734412161093) (lf 116553870278714) (lf 46734412161093) (lf 46734412161093)) (node (lf 135805726941383) (lf 1130531060154433562) (lf 135805726941383) (lf 135805726941383)) (node (lf 3457381) (lf 8560181044298291658772) (lf 3457381) (lf 3457381)))) (node (node (node (lf 4630683653) (lf 1035922481624170540) (lf 7453367404769078444074) (lf 4630683653)) (node (lf 1368103) (lf 136347495776284) (lf 1368103) (lf 1368103)) (node (lf 16174915729) (lf 1008926169741606984) (lf 16174915729) (lf 16174915729)) (node (lf 2056439) (lf 134703462531120) (lf 2056439) (lf 2056439))) (node (node (lf 1302663) (lf 1117015861950873696) (lf 1302663) (lf 1302663)) (node (lf 11745452199) (lf 819754093060210740) (lf 11745452199) (lf 11745452199)) (node (lf 53332287234073) (lf 1117024657037197418) (lf 53332287234073) (lf 53332287234073)) (node (lf 3219847) (lf 1103509466550960216) (lf 3219847) (lf 3219847))) (node (node (lf 6715326495144419672198) (lf 7822338305145354944536) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 35738356244535) (lf 981884780365168694) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101304993) (lf 1130496974890811412) (lf 15101304993) (lf 15101304993)) (node (lf 3260721) (lf 118756651761676) (lf 3260721) (lf 3260721))) (node (node (lf 14966579355) (lf 119852807700508) (lf 14966579355) (lf 14966579355)) (node (lf 1026937276964839618) (lf 119853881704506) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 66528037642341) (lf 1103492970118201376) (lf 66528037642341) (lf 66528037642341)) (node (lf 3457393) (lf 107762206408726) (lf 3457393) (lf 3457393)))) (node (node (node (lf 581639) (lf 1144014369366392843) (lf 130855172161606) (lf 581639)) (node (lf 15637717129) (lf 819749694074175532) (lf 15637717129) (lf 15637717129)) (node (lf 1728707) (lf 1144039658134208584) (lf 1728707) (lf 1728707)) (node (lf 8523817079) (lf 16845946950) (lf 8523817079) (lf 8523817079))) (node (node (lf 1319057) (lf 954846689523630104) (lf 1319057) (lf 1319057)) (node (lf 3959857203) (lf 864790089333997620) (lf 3959857203) (lf 3959857203)) (node (lf 1794139) (lf 16845438984) (lf 1794139) (lf 1794139)) (node (lf 3260681) (lf 7305631303900850290696) (lf 3260681) (lf 3260681))) (node (node (lf 119307817394327) (lf 9371954879332323426328) (lf 119307817394327) (lf 119307817394327)) (node (lf 864796144030826654) (lf 918834384642572342) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1603338648727093284) (lf 16442900502) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3227975) (lf 8191048004439824875540) (lf 3227975) (lf 3227975))) (node (node (lf 87045020344130017658339344) (lf 1080969471201902620) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 57730333745223) (lf 981890277923422272) (lf 57730333745223) (lf 57730333745223)) (node (lf 1630363545429098538) (lf 1103489671851704356) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3416479) (lf 104463939911706) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 548883) (lf 1035911486239457304) (lf 8560172043696106668064) (lf 548883)) (node (lf 11208532131) (lf 1144026463994478620) (lf 11208532131) (lf 11208532131)) (node (lf 112163810721930) (lf 8855446067257749012544) (lf 112163810721930) (lf 112163810721930)) (node (lf 110621361578709332299202606) (lf 1103500667102363686) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 614411) (lf 1144019866924613643) (lf 614411) (lf 614411)) (node (lf 95668988559498) (lf 954857684640268332) (lf 95668988559498) (lf 95668988559498)) (node (lf 9003002018649834291348) (lf 8412724220483030745172) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 206716307046488) (lf 1103492972534120516) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 83418980732527781374738436) (lf 8486313005409049673752) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 105015642841255) (lf 8043699249423435006004) (lf 105015642841255) (lf 105015642841255)) (node (lf 14832804045) (lf 1103472078054785036) (lf 14832804045) (lf 14832804045)) (node (lf 3211543) (lf 8191246156226359771144) (lf 3211543) (lf 3211543))) (node (node (lf 85232590957989897410068490) (lf 819754091852234780) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 13356277955) (lf 105557948629050) (lf 13356277955) (lf 13356277955)) (node (lf 65427854647335) (lf 16442933274) (lf 65427854647335) (lf 65427854647335)) (node (lf 3211615) (lf 111060607123476) (lf 3211615) (lf 3211615)))) (node (node (node (lf 1597587) (lf 116557292929052) (lf 122056931524646) (lf 1597587)) (node (lf 99517413499043) (lf 123152416636956) (lf 99517413499043) (lf 99517413499043)) (node (lf 14832738445) (lf 1035940071326974024) (lf 14832738445) (lf 14832738445)) (node (lf 16175194345) (lf 1103500667370799146) (lf 16175194345) (lf 16175194345))) (node (node (lf 918828891447050372) (lf 1008922873824018516) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 129753983254668) (lf 9150593961442522431532) (lf 129753983254668) (lf 129753983254668)) (node (lf 1108007568621060246) (lf 9372026973210245202010) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 69826438225983) (lf 1103509465343000646) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 84022336846697872777953286) (lf 8486367048604578218008) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 32439015923739) (lf 9371954894725486215220) (lf 32439015923739) (lf 32439015923739)) (node (lf 17114587295) (lf 1103503963892465676) (lf 17114587295) (lf 17114587295)) (node (lf 3260711) (lf 87970325725196) (lf 3260711) (lf 3260711))) (node (node (lf 6375612447) (lf 100060390408220) (lf 6375612447) (lf 6375612447)) (node (lf 55530505150469) (lf 126450682888250) (lf 55530505150469) (lf 55530505150469)) (node (lf 9076870068535266394278) (lf 1103473178908606496) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3457383) (lf 8560289130689348747284) (lf 3457383) (lf 3457383)))) (node (node (node (lf 11074084997) (lf 819754097556504628) (lf 1071975465952673840) (lf 11074084997)) (node (lf 10847144912193109417990) (lf 810742494819418156) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 16107798672) (lf 1080983764853276744) (lf 16107798672) (lf 16107798672)) (node (lf 2056419) (lf 134704670638128) (lf 2056419) (lf 2056419))) (node (node (lf 1187857) (lf 1117018060974129252) (lf 1187857) (lf 1187857)) (node (lf 16040452263) (lf 9371765743541136310324) (lf 16040452263) (lf 16040452263)) (node (lf 12691900403601361141784) (lf 1130485978969063432) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3293443) (lf 1103509466953613406) (lf 3293443) (lf 3293443))) (node (node (lf 48929945346069) (lf 8412670144302153367576) (lf 48929945346069) (lf 48929945346069)) (node (lf 69823216705591) (lf 100062672142390) (lf 69823216705591) (lf 69823216705591)) (node (lf 6913040483) (lf 16845537300) (lf 6913040483) (lf 6913040483)) (node (lf 3522871) (lf 7305793435686459179020) (lf 3522871) (lf 3522871))) (node (node (lf 8191210140627843104918) (lf 7114014748) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1026937276964839556) (lf 1144039658134208570) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 132506789404901) (lf 1103509462792863776) (lf 132506789404901) (lf 132506789404901)) (node (lf 3424627) (lf 127553416003606) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1630343) (lf 105562444922938) (lf 130856380121176) (lf 1630343)) (node (lf 127554490237064) (lf 94562832302124) (lf 127554490237064) (lf 127554490237064)) (node (lf 48933972254741) (lf 1144040757645852744) (lf 48933972254741) (lf 48933972254741)) (node (lf 8523800631) (lf 16443490398) (lf 8523800631) (lf 8523800631))) (node (node (lf 1812127763) (lf 1035911484024258584) (lf 1812127763) (lf 1812127763)) (node (lf 12148170899) (lf 8412580087702768582708) (lf 12148170899) (lf 12148170899)) (node (lf 1558297154224275482) (lf 1103490769484300296) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3195149) (lf 7969741112153366380552) (lf 3195149) (lf 3195149))) (node (node (lf 119307280490633) (lf 9150666008041444212760) (lf 119307280490633) (lf 119307280490633)) (node (lf 9371810785588483047582) (lf 1026920777310076982) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 128108474179749) (lf 1130511268676403222) (lf 128108474179749) (lf 128108474179749)) (node (lf 3457353) (lf 7969714097152671875092) (lf 3457353) (lf 3457353))) (node (node (lf 106113677910169) (lf 116553870278684) (lf 106113677910169) (lf 106113677910169)) (node (lf 48933166948361) (lf 105560230395968) (lf 48933166948361) (lf 48933166948361)) (node (lf 16175177901) (lf 1130514568150859812) (lf 16175177901) (lf 16175177901)) (node (lf 3441023) (lf 122056126218266) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1138821) (lf 1143997877564981272) (lf 107763145932836) (lf 1138821)) (node (lf 11476983971) (lf 1035944469373550620) (lf 11476983971) (lf 11476983971)) (node (lf 1679437) (lf 8855464081656258527296) (lf 1679437) (lf 1679437)) (node (lf 140203773452463) (lf 1103509463195516966) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1663115) (lf 116553870278667) (lf 1663115) (lf 1663115)) (node (lf 26941055131661) (lf 1035922479140896812) (lf 26941055131661) (lf 26941055131661)) (node (lf 14967054487) (lf 9150611997831264501844) (lf 14967054487) (lf 14967054487)) (node (lf 136905708437720) (lf 1103503967650562116) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 117110136283283) (lf 9371756720948718764056) (lf 117110136283283) (lf 117110136283283)) (node (lf 135802505322663) (lf 9371864822732938641460) (lf 135802505322663) (lf 135802505322663)) (node (lf 69825498701903) (lf 1103475376589717516) (lf 69825498701903) (lf 69825498701903)) (node (lf 3326231) (lf 8560262102494514708488) (lf 3326231) (lf 3326231))) (node (node (lf 119857170497674) (lf 918833285130780700) (lf 119857170497674) (lf 119857170497674)) (node (lf 13624729795) (lf 1008911876090232890) (lf 13624729795) (lf 13624729795)) (node (lf 128108608643239) (lf 1130511268944838682) (lf 128108608643239) (lf 128108608643239)) (node (lf 3342687) (lf 7305793440084505690132) (lf 3342687) (lf 3342687)))) (node (node (node (lf 872488965) (lf 123154631229468) (lf 8560181054193896308774) (lf 872488965)) (node (lf 15369347237) (lf 1035953265466703900) (lf 15369347237) (lf 15369347237)) (node (lf 5302214727) (lf 981901273039798344) (lf 5302214727) (lf 5302214727)) (node (lf 974931) (lf 1103509463463952426) (lf 974931) (lf 974931))) (node (node (lf 647215) (lf 1008926172627337306) (lf 647215) (lf 647215)) (node (lf 4228259887) (lf 1035922479409578028) (lf 4228259887) (lf 4228259887)) (node (lf 1777753) (lf 9150621013826612281444) (lf 1777753) (lf 1777753)) (node (lf 140204310257855) (lf 1103500669518282826) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 10256632915856606773254) (lf 9371810764144247308312) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 483357) (lf 9371972909123995729972) (lf 483357) (lf 483357)) (node (lf 193520556818520) (lf 1103512759985618956) (lf 193520556818520) (lf 193520556818520)) (node (lf 3195179) (lf 91268860657676) (lf 3195179) (lf 3195179))) (node (node (lf 4228112407) (lf 1035927976698888220) (lf 4228112407) (lf 4228112407)) (node (lf 97926681115943859833552900) (lf 139646433034298) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 9076870067985174806694) (lf 137999447097376) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3457387) (lf 8781343815899115896854) (lf 3457387) (lf 3457387)))) (node (node (node (lf 13221601413) (lf 954862086377865268) (lf 118760409858116) (lf 13221601413)) (node (lf 12282355879) (lf 7822230229749414133804) (lf 12282355879) (lf 12282355879)) (node (lf 6107603027) (lf 123152416637000) (lf 6107603027) (lf 6107603027)) (node (lf 1859763) (lf 134705744511024) (lf 1859763) (lf 1859763))) (node (node (lf 2214731785) (lf 131948912394247) (lf 2214731785) (lf 2214731785)) (node (lf 62125695672337) (lf 954862082686664756) (lf 62125695672337) (lf 62125695672337)) (node (lf 14564368537) (lf 1130493675550572552) (lf 14564368537) (lf 14564368537)) (node (lf 3449251) (lf 1103512766159634536) (lf 3449251) (lf 3449251))) (node (node (lf 18143619751945) (lf 9150539907251877609496) (lf 18143619751945) (lf 18143619751945)) (node (lf 96114251522628260181950494) (lf 864791188845625398) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15369789635) (lf 1130531059751780372) (lf 15369789635) (lf 15369789635)) (node (lf 3350935) (lf 7305586274501646270484) (lf 3350935) (lf 3350935))) (node (node (lf 53328528793629) (lf 105557948629020) (lf 53328528793629) (lf 53328528793629)) (node (lf 12027736542807803314182) (lf 1144040757645852730) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16712016103) (lf 1130494776941264932) (lf 16712016103) (lf 16712016103)) (node (lf 3408249) (lf 8560181045397803286550) (lf 3408249) (lf 3408249)))) (node (node (node (lf 79791760533807327459983364) (lf 119855827861562) (lf 7969885260326791331908) (lf 79791760533807327459983364)) (node (lf 32438747504683) (lf 1035922479140782124) (lf 32438747504683) (lf 32438747504683)) (node (lf 1531270608053633044) (lf 1117024657037197384) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2040055) (lf 16443621486) (lf 2040055) (lf 2040055))) (node (node (lf 14161191059) (lf 1143997876691763224) (lf 14161191059) (lf 14161191059)) (node (lf 3557187621) (lf 9371810779537410097204) (lf 3557187621) (lf 3557187621)) (node (lf 122610245066907) (lf 1103500665089097736) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162383) (lf 107761266884616) (lf 3162383) (lf 3162383))) (node (node (lf 972865490711134356) (lf 864785690750451740) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 4362592289) (lf 8486457137089800208438) (lf 4362592289) (lf 4362592289)) (node (lf 9003056068993060733092) (lf 1130514567211335702) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3293515) (lf 90169885884436) (lf 3293515) (lf 3293515))) (node (node (lf 123708011454617) (lf 126450682888220) (lf 123708011454617) (lf 123708011454617)) (node (lf 1663051) (lf 8412634137495366893632) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 1103509463061299236) (lf 1957999) (lf 1957999)) (node (lf 9328607239) (lf 91270202834976) (lf 9328607239) (lf 9328607239)))))) (node (node (node (node (node (lf 548869) (lf 83572212318232) (lf 111061412429856) (lf 548869)) (node (lf 1008911880453079184) (lf 954875276826345500) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 58829979607107) (lf 8855392024062220468288) (lf 58829979607107) (lf 58829979607107)) (node (lf 69826572574823) (lf 16845684774) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10268778629) (lf 136348770959418) (lf 8191327255104513048646) (lf 10268778629)) (node (lf 90068884478223274941366282) (lf 864785691287486508) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 121510599237781) (lf 8412697194487219961932) (lf 121510599237781) (lf 121510599237781)) (node (lf 2023655) (lf 1130522266477199422) (lf 2023655) (lf 2023655))) (node (node (lf 7748434236364146507923) (lf 9150359763266782461976) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1098977826827436180) (lf 1026919677798449204) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9224362949183415074970) (lf 1130531058946473992) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3326223) (lf 127552476479496) (lf 3326223) (lf 3326223))) (node (node (lf 32437673631771) (lf 1008900880973791260) (lf 32437673631771) (lf 32437673631771)) (node (lf 12953567392) (lf 8486529194683838267446) (lf 12953567392) (lf 12953567392)) (node (lf 61029942616135) (lf 1130534358420930582) (lf 61029942616135) (lf 61029942616135)) (node (lf 3490133) (lf 765693303735009300) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1204359) (lf 100064886702108) (lf 11140464678) (lf 1204359)) (node (lf 1351717) (lf 1008926169741606940) (lf 1351717) (lf 1351717)) (node (lf 14832738507) (lf 1080969471202246720) (lf 14832738507) (lf 14832738507)) (node (lf 1144046262788341934) (lf 138000118186026) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 81000834017446539126980612) (lf 126452897726536) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3288702989) (lf 9150503889449974857772) (lf 3288702989) (lf 3288702989)) (node (lf 14967005335) (lf 9371972930014716657754) (lf 14967005335) (lf 14967005335)) (node (lf 2056429) (lf 1130534361507938372) (lf 2056429) (lf 2056429))) (node (node (lf 810731505810817156) (lf 83567716024344) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1107986125593821334) (lf 954862084163272756) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 12913288357382577569822) (lf 16845471756) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3211553) (lf 7305577262904345001996) (lf 3211553) (lf 3211553))) (node (node (lf 18143888187405) (lf 1035926877187244060) (lf 18143888187405) (lf 18143888187405)) (node (lf 8338874188302428700867) (lf 1116998268757737530) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407143526599) (lf 1130522264061280282) (lf 131407143526599) (lf 131407143526599)) (node (lf 3375461) (lf 8781532965983954173972) (lf 3375461) (lf 3375461)))) (node (node (node (lf 2483134469) (lf 94561892663303) (lf 108863060230186) (lf 2483134469)) (node (lf 125906229502117) (lf 126450951569436) (lf 125906229502117) (lf 125906229502117)) (node (lf 7449862223) (lf 1080980466318344264) (lf 7449862223) (lf 7449862223)) (node (lf 2007267) (lf 138001460478000) (lf 2007267) (lf 2007267))) (node (node (lf 1433745) (lf 1035951068658057312) (lf 1433745) (lf 1433745)) (node (lf 4228243495) (lf 9372026947921477763116) (lf 4228243495) (lf 4228243495)) (node (lf 48933972287513) (lf 9150666049822886068324) (lf 48933972287513) (lf 48933972287513)) (node (lf 1148555359906676926) (lf 1130531063375659082) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 12282175639) (lf 1080947480969412632) (lf 12282175639) (lf 12282175639)) (node (lf 434205) (lf 9150666023434607001652) (lf 434205) (lf 434205)) (node (lf 123710025179297) (lf 1130493676355878932) (lf 123710025179297) (lf 123710025179297)) (node (lf 3178801) (lf 107761535320076) (lf 3178801) (lf 3178801))) (node (node (lf 14966595743) (lf 4832313372) (lf 14966595743) (lf 14966595743)) (node (lf 117111747289221) (lf 1008922871206674490) (lf 117111747289221) (lf 117111747289221)) (node (lf 66528037642343) (lf 1130511269347491872) (lf 66528037642343) (lf 66528037642343)) (node (lf 3375473) (lf 91269531746326) (lf 3375473) (lf 3375473)))) (node (node (node (lf 73735) (lf 100064886734902) (lf 118760544075846) (lf 73735)) (node (lf 11208532105) (lf 8855247897879028072492) (lf 11208532105) (lf 11208532105)) (node (lf 14295916739) (lf 125351439925320) (lf 14295916739) (lf 14295916739)) (node (lf 2007253) (lf 16845881406) (lf 2007253) (lf 2007253))) (node (node (lf 1187981) (lf 83566776254488) (lf 1187981) (lf 1187981)) (node (lf 11216124835161333678096) (lf 1080962874132086836) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 136903762026649) (lf 134699301601288) (lf 136903762026649) (lf 136903762026649)) (node (lf 3178761) (lf 84671522357256) (lf 3178761) (lf 3178761))) (node (node (lf 84122774184073) (lf 8486511163792654336024) (lf 84122774184073) (lf 84122774184073)) (node (lf 140200686117023) (lf 8855301946572114755638) (lf 140200686117023) (lf 140200686117023)) (node (lf 1876069) (lf 1130494776001740822) (lf 1876069) (lf 1876069)) (node (lf 3293509) (lf 7231817312605183361044) (lf 3293509) (lf 3293509))) (node (node (lf 53330676293661) (lf 1026926274868150300) (lf 53330676293661) (lf 53330676293661)) (node (lf 48933166964805) (lf 1144050653250650170) (lf 48933166964805) (lf 48933166964805)) (node (lf 1117024664621465828) (lf 16443015204) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3539321) (lf 8781370839695903424538) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 286731) (lf 1008889888475185176) (lf 130852622024736) (lf 286731)) (node (lf 2617548835) (lf 1035940071326973980) (lf 2617548835) (lf 2617548835)) (node (lf 99740291233317385788735498) (lf 9371927879724791709760) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 61030076833839) (lf 1103490771497566246) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 106507) (lf 1026926274868150283) (lf 106507) (lf 106507)) (node (lf 783720904639398026) (lf 9150449846254446313516) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 9003002018649834406036) (lf 981901274113589332) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1693419988264484952) (lf 1130534361105285182) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 46732801155093) (lf 7822230218754297856024) (lf 46732801155093) (lf 46732801155093)) (node (lf 34638307581975) (lf 1116991671688036404) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832853197) (lf 1130485979237498892) (lf 14832853197) (lf 14832853197)) (node (lf 3277077) (lf 8191237149027105013768) (lf 3277077) (lf 3277077))) (node (node (lf 50031738707987) (lf 1080958476085461020) (lf 50031738707987) (lf 50031738707987)) (node (lf 4765294659) (lf 1144014369366818870) (lf 4765294659) (lf 4765294659)) (node (lf 61029808365607) (lf 1130494776270176282) (lf 61029808365607) (lf 61029808365607)) (node (lf 3391835) (lf 104463537258516) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1335435) (lf 105557411463175) (lf 108862791794726) (lf 1335435)) (node (lf 11611185315) (lf 1144034160575987740) (lf 11611185315) (lf 11611185315)) (node (lf 14832738501) (lf 954875276826345544) (lf 14832738501) (lf 14832738501)) (node (lf 202317723713640) (lf 1130511270018580522) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 918813498284261508) (lf 136348770959432) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 129753983303844) (lf 981879283881033772) (lf 129753983303844) (lf 129753983303844)) (node (lf 16577519767) (lf 1080983764853407834) (lf 16577519767) (lf 16577519767)) (node (lf 1941725) (lf 1130522267014070342) (lf 1941725) (lf 1941725))) (node (node (lf 954862087049461892) (lf 7822284261949826400280) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 3959840795) (lf 8412724202890844700724) (lf 3959840795) (lf 3959840795)) (node (lf 15101321375) (lf 1130512367516958732) (lf 15101321375) (lf 15101321375)) (node (lf 3162407) (lf 84671790792716) (lf 3162407) (lf 3162407))) (node (node (lf 2214846491) (lf 1144013269854748700) (lf 2214846491) (lf 2214846491)) (node (lf 55530505183301) (lf 119852807815226) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407143297191) (lf 1103512760925143066) (lf 131407143297191) (lf 131407143297191)) (node (lf 3506533) (lf 8191264177221939052564) (lf 3506533) (lf 3506533)))) (node (node (node (lf 4630814725) (lf 94567328989228) (lf 13153894448) (lf 4630814725)) (node (lf 30239724199971) (lf 139646433312796) (lf 30239724199971) (lf 30239724199971)) (node (lf 16175079569) (lf 1026940568519524424) (lf 16175079569) (lf 16175079569)) (node (lf 2023651) (lf 138001997414448) (lf 2023651) (lf 2023651))) (node (node (lf 1433735) (lf 1144037459715145824) (lf 1433735) (lf 1433735)) (node (lf 12819226795) (lf 8412535051706494795828) (lf 12819226795) (lf 12819226795)) (node (lf 66526963769369) (lf 1103458883646619656) (lf 66526963769369) (lf 66526963769369)) (node (lf 3227907) (lf 1130531064315183192) (lf 3227907) (lf 3227907))) (node (node (lf 1253401) (lf 8412634115505134338072) (lf 1253401) (lf 1253401)) (node (lf 69823350956091) (lf 1008906378532044854) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101272225) (lf 134700106907668) (lf 15101272225) (lf 15101272225)) (node (lf 3309873) (lf 122055186694156) (lf 3309873) (lf 3309873))) (node (node (lf 12819095703) (lf 123151745237020) (lf 12819095703) (lf 12819095703)) (node (lf 954875284410613892) (lf 1144034160575987770) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 62129454227529) (lf 1130514567882424352) (lf 62129454227529) (lf 62129454227529)) (node (lf 3482023) (lf 108861718052886) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1122439) (lf 1144014370239397942) (lf 118760812511306) (lf 1122439)) (node (lf 11141415048) (lf 7084369473998944649260) (lf 11141415048) (lf 11141415048)) (node (lf 1728659) (lf 126450951569480) (lf 1728659) (lf 1728659)) (node (lf 8121147495) (lf 16443326538) (lf 8121147495) (lf 8121147495))) (node (node (lf 1204243) (lf 981868287690506264) (lf 1204243) (lf 1204243)) (node (lf 3959873587) (lf 7527136372163099492404) (lf 3959873587) (lf 3959873587)) (node (lf 52232909840411) (lf 1130507969201946632) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293449) (lf 8560009900915381501960) (lf 3293449) (lf 3293449))) (node (node (lf 119307280507017) (lf 8855464059666025971736) (lf 119307280507017) (lf 119307280507017)) (node (lf 1144019871287656622) (lf 954863182198407222) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 128108474425541) (lf 16845553686) (lf 128108474425541) (lf 128108474425541)) (node (lf 3260743) (lf 87970862596116) (lf 3260743) (lf 3260743))) (node (node (lf 87046200935750735069642768) (lf 1116998268757737500) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 48933166964745) (lf 1008911876090298432) (lf 48933166964745) (lf 48933166964745)) (node (lf 1630361895557480490) (lf 1130511269615927332) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3359103) (lf 107762474844186) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 548899) (lf 83572212711448) (lf 8560181050895361425440) (lf 548899)) (node (lf 11476967587) (lf 981901273039798300) (lf 11476967587) (lf 11476967587)) (node (lf 119860459298954) (lf 9150593972437638709312) (lf 119860459298954) (lf 119860459298954)) (node (lf 140203907735783) (lf 1130522264866586662) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1155211) (lf 1144019867797536832) (lf 1155211) (lf 1155211)) (node (lf 1417261) (lf 981879282807144492) (lf 1417261) (lf 1417261)) (node (lf 14564352199) (lf 9150593983432754987092) (lf 14564352199) (lf 14564352199)) (node (lf 136905775456473) (lf 1130514570298343492) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 83418980840614172431630340) (lf 810731502924365848) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 105015642841239) (lf 8265060178308352278580) (lf 105015642841239) (lf 105015642841239)) (node (lf 1008927827197329612) (lf 1130493675819008012) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3227927) (lf 8560181037701221892104) (lf 3227927) (lf 3227927))) (node (node (lf 86871821664394) (lf 98959939239964) (lf 86871821664394) (lf 86871821664394)) (node (lf 13624713411) (lf 918839882200645690) (lf 13624713411) (lf 13624713411)) (node (lf 108203214782563847118798918) (lf 16845586458) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3244383) (lf 118757188632596) (lf 3244383) (lf 3244383)))) (node (node (node (lf 1597603) (lf 116557561364508) (lf 127554489745446) (lf 1597603)) (node (lf 125905692565667) (lf 1080987063388209180) (lf 125905692565667) (lf 125905692565667)) (node (lf 15906480269) (lf 112157300195400) (lf 15906480269) (lf 15906480269)) (node (lf 16175177961) (lf 1130522265135022122) (lf 16175177961) (lf 16175177961))) (node (node (lf 253969) (lf 1035944471588290644) (lf 253969) (lf 253969)) (node (lf 1433647) (lf 8486529189186280128556) (lf 1433647) (lf 1433647)) (node (lf 1108004269683425430) (lf 9150612004428334268512) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 1720444884563640414) (lf 1130531063107223622) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 10256524826167014998022) (lf 864774698452910104) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 532539) (lf 8486529193584326639668) (lf 532539) (lf 532539)) (node (lf 1144037465621479582) (lf 1130525561656688652) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3309863) (lf 7010483400919983849484) (lf 3309863) (lf 3309863))) (node (node (lf 2080595991) (lf 954863182198259740) (lf 2080595991) (lf 2080595991)) (node (lf 97926090784102505085681668) (lf 7114129466) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8781695141208057757862) (lf 1130494776672829472) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3359083) (lf 6125012669280108625942) (lf 3359083) (lf 3359083)))) (node (node (node (lf 13221568645) (lf 98959939239947) (lf 118760007204926) (lf 13221568645)) (node (lf 88859811120685952352403462) (lf 7084360466799689891884) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 131956429389968) (lf 1117012562409111624) (lf 131956429389968) (lf 131956429389968)) (node (lf 2056403) (lf 138003205521456) (lf 2056403) (lf 2056403))) (node (node (lf 1140957193) (lf 1117018061242564708) (lf 1140957193) (lf 1140957193)) (node (lf 16040583343) (lf 864790088797077556) (lf 16040583343) (lf 16040583343)) (node (lf 12691900407449987383320) (lf 1130488177992351752) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3318163) (lf 1130531064717836382) (lf 3318163) (lf 3318163))) (node (node (lf 18143619768329) (lf 8486457120597125791768) (lf 18143619768329) (lf 18143619768329)) (node (lf 96111964126363120197550110) (lf 1080963973643714614) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 7181475939) (lf 1130507970007253012) (lf 7181475939) (lf 7181475939)) (node (lf 3244351) (lf 8560181039900245147660) (lf 3244351) (lf 3244351))) (node (node (lf 1318945) (lf 131948912001052) (lf 1318945) (lf 1318945)) (node (lf 1630279) (lf 126450951569466) (lf 1630279) (lf 1630279)) (node (lf 15638257893) (lf 1130531060557086752) (lf 15638257893) (lf 15638257893)) (node (lf 3473779) (lf 7305793441184017317910) (lf 3473779) (lf 3473779)))) (node (node (node (lf 1122313) (lf 9060286522) (lf 130857453863016) (lf 1122313)) (node (lf 15570616456) (lf 954857684640153644) (lf 15570616456) (lf 15570616456)) (node (lf 1531272257522516036) (lf 131948912394312) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 7986798647) (lf 16846143582) (lf 7986798647) (lf 7986798647))) (node (node (lf 10134659219) (lf 83569997479960) (lf 10134659219) (lf 10134659219)) (node (lf 12282388643) (lf 8486367063997741006900) (lf 12282388643) (lf 12282388643)) (node (lf 1558297154224209946) (lf 1130512367248523272) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3244301) (lf 93467615510536) (lf 3244301) (lf 3244301))) (node (node (lf 119307817394313) (lf 810742494416699420) (lf 119307817394313) (lf 119307817394313)) (node (lf 1144019320927797406) (lf 100062672257078) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 130307497435301) (lf 1103490770423824406) (lf 130307497435301) (lf 130307497435301)) (node (lf 3162443) (lf 8191075026037589147668) (lf 3162443) (lf 3162443))) (node (node (lf 123705863954585) (lf 119852807815196) (lf 123705863954585) (lf 123705863954585)) (node (lf 57729259970569) (lf 1080969471201968192) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906676941) (lf 1103500666968145956) (lf 15906676941) (lf 15906676941)) (node (lf 3473791) (lf 7305793443383040573466) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 1204357) (lf 94567328481308) (lf 108862657576996) (lf 1204357)) (node (lf 12013854883) (lf 116555346771996) (lf 12013854883) (lf 12013854883)) (node (lf 42336231399437) (lf 9371972915721065496640) (lf 42336231399437) (lf 42336231399437)) (node (lf 139654084813030) (lf 1130531060959739942) (lf 139654084813030) (lf 139654084813030))) (node (node (lf 1155085) (lf 116557561364552) (lf 1155085) (lf 1155085)) (node (lf 3020251173) (lf 94565114118188) (lf 3020251173) (lf 3020251173)) (node (lf 16577667271) (lf 1117009263874359380) (lf 16577667271) (lf 16577667271)) (node (lf 1121531563521933528) (lf 1130525565414785092) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 99516071190661) (lf 819738698957897752) (lf 99516071190661) (lf 99516071190661)) (node (lf 135802505322647) (lf 8043735278220454035508) (lf 135802505322647) (lf 135802505322647)) (node (lf 69825364451407) (lf 1130496974353940492) (lf 69825364451407) (lf 69825364451407)) (node (lf 3162395) (lf 8781623031379431981064) (lf 3162395) (lf 3162395))) (node (node (lf 981871590588432522) (lf 954862082686615580) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 14161600707) (lf 1026926274868150330) (lf 14161600707) (lf 14161600707)) (node (lf 131407277777095) (lf 1103490770692259866) (lf 131407277777095) (lf 131407277777095)) (node (lf 3408225) (lf 7453367392674450538516) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1409359877) (lf 125353386082332) (lf 8560262118987189125158) (lf 1409359877)) (node (lf 12148056197) (lf 125351439925276) (lf 12148056197) (lf 12148056197)) (node (lf 6375989323) (lf 1008922871206674504) (lf 6375989323) (lf 6375989323)) (node (lf 811091) (lf 1130531061228175402) (lf 811091) (lf 811091))) (node (node (lf 81605370723245044590002182) (lf 119853881704455) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449485359) (lf 8855473077860397006892) (lf 7449485359) (lf 7449485359)) (node (lf 53332287332425) (lf 9371981942711529554020) (lf 53332287332425) (lf 53332287332425)) (node (lf 140203773386943) (lf 1130522267282505802) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 100615582834835) (lf 918817891968155672) (lf 100615582834835) (lf 100615582834835)) (node (lf 532533) (lf 8855473082258443518004) (lf 532533) (lf 532533)) (node (lf 1585320401457315872) (lf 1130534357749841932) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3244331) (lf 7305658327697637818380) (lf 3244331) (lf 3244331))) (node (node (lf 6375596055) (lf 100062672109596) (lf 6375596055) (lf 6375596055)) (node (lf 117111747289283) (lf 954875276826345530) (lf 117111747289283) (lf 117111747289283)) (node (lf 1908841) (lf 16442982432) (lf 1908841) (lf 1908841)) (node (lf 3162479) (lf 6125039690877872898070) (lf 3162479) (lf 3162479)))) (node (node (node (lf 11074183301) (lf 981883684142137396) (lf 122058944790596) (lf 11074183301)) (node (lf 15503581351) (lf 8264952087519248678956) (lf 15503581351) (lf 15503581351)) (node (lf 5704933395) (lf 1080987063388209224) (lf 5704933395) (lf 5704933395)) (node (lf 1728691) (lf 138004279394352) (lf 1728691) (lf 1728691))) (node (node (lf 3288473609) (lf 1117024658312331376) (lf 3288473609) (lf 3288473609)) (node (lf 11215908654132681342992) (lf 981883680853540916) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16711950553) (lf 1103473177297993736) (lf 16711950553) (lf 16711950553)) (node (lf 3482023) (lf 76974940848136) (lf 3482023) (lf 3482023))) (node (node (lf 48930482233365) (lf 9371900836136794882072) (lf 48930482233365) (lf 48930482233365)) (node (lf 106115691372719) (lf 8043645207327418089526) (lf 106115691372719) (lf 106115691372719)) (node (lf 15369789603) (lf 1130534358286712852) (lf 15369789603) (lf 15369789603)) (node (lf 3178821) (lf 7969669061156398088212) (lf 3178821) (lf 3178821))) (node (node (lf 35736342749209) (lf 918839882200645660) (lf 35736342749209) (lf 35736342749209)) (node (lf 12027736546106405347334) (lf 131948912394298) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 136905372803301) (lf 1103475378200330276) (lf 136905372803301) (lf 136905372803301)) (node (lf 3424633) (lf 6125039693076896153626) (lf 3424633) (lf 3424633)))) (node (node (node (lf 9740205138888510980100) (lf 119856096297018) (lf 8191246189211708604484) (lf 9740205138888510980100)) (node (lf 58827831877675) (lf 94565114003500) (lf 58827831877675) (lf 58827831877675)) (node (lf 1531272257522401300) (lf 1144046255204073544) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 16712130743) (lf 16846274670) (lf 16712130743) (lf 16712130743))) (node (node (lf 10403111059) (lf 6641602569237720039448) (lf 10403111059) (lf 10403111059)) (node (lf 3557072917) (lf 918833285130944564) (lf 3557072917) (lf 3557072917)) (node (lf 122610245001371) (lf 1130522262853320712) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211535) (lf 108860778528776) (lf 3211535) (lf 3211535))) (node (node (lf 972861642219094152) (lf 94562832187420) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 35738356162593) (lf 8855392018564662329398) (lf 35738356162593) (lf 35738356162593)) (node (lf 9003074083391570215076) (lf 1130522263792844822) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3342667) (lf 8191093040436098662420) (lf 3342667) (lf 3342667))) (node (node (lf 123708011454609) (lf 7114129436) (lf 123708011454609) (lf 123708011454609)) (node (lf 50033081294923) (lf 8855355995265201438784) (lf 50033081294923) (lf 50033081294923)) (node (lf 62129856929895) (lf 1130534359360454692) (lf 62129856929895) (lf 62129856929895)) (node (lf 123154362793995) (lf 10737811488) (lf 123154362793995) (lf 123154362793995)))))) (node (node (node (node (node (lf 155655) (lf 954846692946640920) (lf 118757993938976) (lf 155655)) (node (lf 8265006124671624741008) (lf 981896874993221660) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 99739700883462732043010058) (lf 9150539929242110165056) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 69826572574799) (lf 1130507971215212582) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10268844169) (lf 139647305891898) (lf 8560262136579375169606) (lf 10268844169)) (node (lf 90068884532267570048622602) (lf 8412580083304722071596) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 119311307415701) (lf 8412724216084984234060) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577781943) (lf 1130525565012131902) (lf 16577781943) (lf 16577781943))) (node (node (lf 1220629) (lf 810731499703140376) (lf 1220629) (lf 1220629)) (node (lf 134152566636692) (lf 1035926877187407924) (lf 134152566636692) (lf 134152566636692)) (node (lf 9224371956382669815962) (lf 1103512759717183496) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3178773) (lf 130851011411976) (lf 3178773) (lf 3178773))) (node (node (lf 50029859676187) (lf 1026915279751708700) (lf 50029859676187) (lf 50029859676187)) (node (lf 12953567392) (lf 8855464076158700388406) (lf 12953567392) (lf 12953567392)) (node (lf 61029942616103) (lf 1130491477735243802) (lf 61029942616103) (lf 61029942616103)) (node (lf 3277145) (lf 7231889370199221420052) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1335431) (lf 3892543495) (lf 1071947978161651750) (lf 1335431)) (node (lf 55528894275619) (lf 1026940568519524380) (lf 55528894275619) (lf 55528894275619)) (node (lf 15906480331) (lf 1144019866924957760) (lf 15906480331) (lf 15906480331)) (node (lf 139654017630382) (lf 16443064362) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 112711552868493) (lf 9329000520) (lf 112711552868493) (lf 112711552868493)) (node (lf 95119232770189) (lf 8265096202707324796972) (lf 95119232770189) (lf 95119232770189)) (node (lf 14161600663) (lf 1035947768177016922) (lf 14161600663) (lf 14161600663)) (node (lf 2056413) (lf 1103492972668338246) (lf 2056413) (lf 2056413))) (node (node (lf 954846693886673028) (lf 1008889885857628184) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1107989974220062870) (lf 8855392017465150701620) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 15101321435) (lf 1130507969470382092) (lf 15101321435) (lf 15101321435)) (node (lf 3244321) (lf 7969660049559096819724) (lf 3244321) (lf 3244321))) (node (node (lf 2214830093) (lf 98963160465436) (lf 2214830093) (lf 2214830093)) (node (lf 1613893) (lf 1144019866924613690) (lf 1613893) (lf 1613893)) (node (lf 131407143526567) (lf 1130525562596212762) (lf 131407143526567) (lf 131407143526567)) (node (lf 3391845) (lf 7969885233938512265236) (lf 3391845) (lf 3391845)))) (node (node (node (lf 4630618117) (lf 94567328596012) (lf 118758665027626) (lf 4630618117)) (node (lf 125905692565637) (lf 1080990361923141660) (lf 125905692565637) (lf 125905692565637)) (node (lf 16175079629) (lf 1117009263874179144) (lf 16175079629) (lf 16175079629)) (node (lf 2007251) (lf 134703328297008) (lf 2007251) (lf 2007251))) (node (node (lf 1302667) (lf 123154362876000) (lf 1302667) (lf 1302667)) (node (lf 7449468967) (lf 819754092120686644) (lf 7449468967) (lf 7449468967)) (node (lf 66526426865689) (lf 9372026978707803340900) (lf 66526426865689) (lf 66526426865689)) (node (lf 3187075) (lf 1103512764146368586) (lf 3187075) (lf 3187075))) (node (node (lf 12282159251) (lf 1116976278525247512) (lf 12282159251) (lf 12282159251)) (node (lf 368669) (lf 864791188308705334) (lf 368669) (lf 368669)) (node (lf 15101321377) (lf 1103473178103300116) (lf 15101321377) (lf 15101321377)) (node (lf 3211569) (lf 108861046964236) (lf 3211569) (lf 3211569))) (node (node (lf 10671579287) (lf 112155286781980) (lf 10671579287) (lf 10671579287)) (node (lf 125907840311429) (lf 1117009263874179130) (lf 125907840311429) (lf 125907840311429)) (node (lf 62129454243913) (lf 1103490771094913056) (lf 62129454243913) (lf 62129454243913)) (node (lf 3408241) (lf 7305658333195195957270) (lf 3408241) (lf 3408241)))) (node (node (node (lf 188423) (lf 864791188308672523) (lf 122059079008326) (lf 188423)) (node (lf 15637733541) (lf 9150395803058917769260) (lf 15637733541) (lf 15637733541)) (node (lf 14295916691) (lf 1080989262411497544) (lf 14295916691) (lf 14295916691)) (node (lf 2007221) (lf 16443277380) (lf 2007221) (lf 2007221))) (node (node (lf 10805715081) (lf 864774695634042904) (lf 10805715081) (lf 10805715081)) (node (lf 1466419) (lf 1116991671687921716) (lf 1466419) (lf 1466419)) (node (lf 136904298930329) (lf 137997836484616) (lf 136904298930329) (lf 136904298930329)) (node (lf 3211529) (lf 87970057289736) (lf 3211529) (lf 3211529))) (node (node (lf 119307280507029) (lf 8855446045267516456984) (lf 119307280507029) (lf 119307280507029)) (node (lf 140200551833775) (lf 9150449851752004452406) (lf 140200551833775) (lf 140200551833775)) (node (lf 1603338648727339076) (lf 1130496975025029142) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3162439) (lf 7305604288900155785236) (lf 3162439) (lf 3162439))) (node (node (lf 53328528744465) (lf 1035933474257109020) (lf 53328528744465) (lf 53328528744465)) (node (lf 57729259987013) (lf 918839882200711232) (lf 57729259987013) (lf 57729259987013)) (node (lf 61030076604459) (lf 16845668388) (lf 61030076604459) (lf 61030076604459)) (node (lf 3187075) (lf 90170288537626) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 548875) (lf 1026904286984699928) (lf 7305793446681575456800) (lf 548875)) (node (lf 2885984291) (lf 1080976068271767580) (lf 2885984291) (lf 2885984291)) (node (lf 120410282221763) (lf 8412724209487914467392) (lf 120410282221763) (lf 120410282221763)) (node (lf 69826438324303) (lf 1130512369261789222) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 221195) (lf 105560230330375) (lf 221195) (lf 221195)) (node (lf 95669055742090) (lf 9371810775139363586092) (lf 95669055742090) (lf 95669055742090)) (node (lf 9002984002601856041108) (lf 9150566961834990714964) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 206716307161192) (lf 1103490773510832196) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 46732801187861) (lf 8043591147639215128600) (lf 46732801187861) (lf 46732801187861)) (node (lf 11437512784544503578662) (lf 1144013269854912564) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101305045) (lf 1130488178260787212) (lf 15101305045) (lf 15101305045)) (node (lf 3293461) (lf 8560172030501967134728) (lf 3293461) (lf 3293461))) (node (node (lf 85231410240267290920763402) (lf 1116987273641295900) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 5033730115) (lf 9372026953419035902006) (lf 5033730115) (lf 5033730115)) (node (lf 65428391780391) (lf 1130496975293464602) (lf 65428391780391) (lf 65428391780391)) (node (lf 3440987) (lf 107762072190996) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1597579) (lf 105562444922908) (lf 111061815083046) (lf 1597579)) (node (lf 12148056227) (lf 1026943867054456860) (lf 12148056227) (lf 12148056227)) (node (lf 15906480325) (lf 981896874993221704) (lf 15906480325) (lf 15906480325)) (node (lf 1657386792662138928) (lf 1130512369530224682) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 7527046280383705464964) (lf 139647305891912) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 129753983303820) (lf 9371927868729675431980) (lf 129753983303820) (lf 129753983303820)) (node (lf 1108007568621060294) (lf 1117012562409242714) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 137455329968348) (lf 1103503967784779846) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 954862087250813060) (lf 8265006119719660945432) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 3959775259) (lf 8486511179185817124916) (lf 3959775259) (lf 3959775259)) (node (lf 140202833862815) (lf 1130514566540247052) (lf 140202833862815) (lf 140202833862815)) (node (lf 3211559) (lf 7010456379322219577356) (lf 3211559) (lf 3211559))) (node (node (lf 2214846487) (lf 100059450884124) (lf 2214846487) (lf 2214846487)) (node (lf 55531042054213) (lf 123151745351738) (lf 55531042054213) (lf 55531042054213)) (node (lf 135805189808295) (lf 1130534358689366042) (lf 135805189808295) (lf 135805189808295)) (node (lf 3408231) (lf 8191327227616722354196) (lf 3408231) (lf 3408231)))) (node (node (node (lf 9463472261) (lf 1080958477897957420) (lf 13288128560) (lf 9463472261)) (node (lf 10846928735012479320070) (lf 1117024657037197340) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 16107962572) (lf 1035947767908483144) (lf 16107962572) (lf 16107962572)) (node (lf 2023635) (lf 134703730999344) (lf 2023635) (lf 2023635))) (node (node (lf 1433759) (lf 1035953267681312868) (lf 1433759) (lf 1433759)) (node (lf 16040452267) (lf 8486322028001467220020) (lf 16040452267) (lf 16040452267)) (node (lf 66526426767385) (lf 1130480481410842632) (lf 66526426767385) (lf 66526426767385)) (node (lf 3252619) (lf 1103512765085892696) (lf 3252619) (lf 3252619))) (node (node (lf 18143619768341) (lf 8043735262827291246616) (lf 18143619768341) (lf 18143619768341)) (node (lf 35738356211759) (lf 1026920777309962294) (lf 35738356211759) (lf 35738356211759)) (node (lf 1013431976714764448) (lf 137998641790996) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3359031) (lf 127552744914956) (lf 3359031) (lf 3359031))) (node (node (lf 14966579351) (lf 125351036928028) (lf 14966579351) (lf 14966579351)) (node (lf 1026932878448541828) (lf 1080989262411497530) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 66527500738633) (lf 1130522264463933472) (lf 66527500738633) (lf 66527500738633)) (node (lf 3359091) (lf 118757322850326) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1237127) (lf 105557411708935) (lf 127556905664586) (lf 1237127)) (node (lf 15570616484) (lf 819749695013699628) (lf 15570616484) (lf 15570616484)) (node (lf 14698569923) (lf 1080990361923141704) (lf 14698569923) (lf 14698569923)) (node (lf 8121147447) (lf 16845979722) (lf 8121147447) (lf 8121147447))) (node (node (lf 1543675923) (lf 1008889885857382424) (lf 1543675923) (lf 1543675923)) (node (lf 12282405043) (lf 7822284277342989189172) (lf 12282405043) (lf 12282405043)) (node (lf 50033349713947) (lf 1103489669972656136) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326217) (lf 90169080578056) (lf 3326217) (lf 3326217))) (node (node (lf 88520954912905) (lf 9150611964845915668504) (lf 88520954912905) (lf 88520954912905)) (node (lf 1144019871287656606) (lf 981884780365283382) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 125909316706469) (lf 1130507970141470742) (lf 125909316706469) (lf 125909316706469)) (node (lf 3293511) (lf 7010483405318030360596) (lf 3293511) (lf 3293511))) (node (node (lf 87046201075363972919820304) (lf 1144019866924613660) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 57729259986953) (lf 1026926274868215872) (lf 57729259986953) (lf 57729259986953)) (node (lf 16175177957) (lf 1103490771363348516) (lf 16175177957) (lf 16175177957)) (node (lf 3383707) (lf 108861986488346) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116976279532273688) (lf 91270471270436) (lf 77978150488493595035746308)) (node (lf 12013838499) (lf 1008922871206674460) (lf 12013838499) (lf 12013838499)) (node (lf 981896882577490058) (lf 9371954901322555981888) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 132507192058031) (lf 1103503965637296166) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1269899) (lf 116553870278663) (lf 1269899) (lf 1269899)) (node (lf 26941055131685) (lf 1008900880974020652) (lf 26941055131685) (lf 26941055131685)) (node (lf 14564352151) (lf 9371954912317672259668) (lf 14564352151) (lf 14564352151)) (node (lf 1121531563521933528) (lf 1103500669115629636) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 99516071190675) (lf 8855247886883911794712) (lf 99516071190675) (lf 99516071190675)) (node (lf 100617327796375) (lf 8855355988668131672116) (lf 100617327796375) (lf 100617327796375)) (node (lf 1826911) (lf 1103473177566429196) (lf 1826911) (lf 1826911)) (node (lf 3277079) (lf 7969903241739952013320) (lf 3277079) (lf 3277079))) (node (node (lf 981871590588432522) (lf 864790088797028380) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 14161584323) (lf 954868679756480570) (lf 14161584323) (lf 14161584323)) (node (lf 108203214782563847118798886) (lf 1130507970409906202) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3277151) (lf 122055723565076) (lf 3277151) (lf 3277151)))) (node (node (node (lf 7158066364012550996100) (lf 119856096296988) (lf 130853024677926) (lf 7158066364012550996100)) (node (lf 12148121765) (lf 1117015860944044060) (lf 12148121765) (lf 12148121765)) (node (lf 121509793800333) (lf 1080976068271767624) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507124990184) (lf 1103503965905731626) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 647185) (lf 1117009264881107028) (lf 647185) (lf 647185)) (node (lf 3288719403) (lf 8855464070661142249516) (lf 3288719403) (lf 3288719403)) (node (lf 1108007568620961942) (lf 9372063005305799114848) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 1720444884563640382) (lf 1103512763877933126) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10256632912558071889926) (lf 8855301930079440338968) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 483381) (lf 8855464075059188760628) (lf 483381) (lf 483381)) (node (lf 1843297) (lf 1103509461450686476) (lf 1843297) (lf 1843297)) (node (lf 3326247) (lf 7305631306099873546252) (lf 3326247) (lf 3326247))) (node (node (lf 4228112411) (lf 1008906378532012060) (lf 4228112411) (lf 4228112411)) (node (lf 97926681079912863791333380) (lf 131948912115770) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9076843046387410583718) (lf 1103475377931894816) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3391851) (lf 84672461881366) (lf 3391851) (lf 3391851)))) (node (node (node (lf 10000375941) (lf 98965375107124) (lf 108864805060676) (lf 10000375941)) (node (lf 12282290339) (lf 810742495758942252) (lf 12282290339) (lf 12282290339)) (node (lf 16107962512) (lf 1144034160575987784) (lf 16107962512) (lf 16107962512)) (node (lf 2056371) (lf 134705073340464) (lf 2056371) (lf 2056371))) (node (node (lf 2214731789) (lf 126450951569415) (lf 2214731789) (lf 2214731789)) (node (lf 1071961176664260774) (lf 98960878813236) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 15101272277) (lf 1130491476527284232) (lf 15101272277) (lf 15101272277)) (node (lf 3326211) (lf 1103512765488545886) (lf 3326211) (lf 3326211))) (node (node (lf 48930482233367) (lf 954846691000483864) (lf 48930482233367) (lf 48930482233367)) (node (lf 96114251527134608856825886) (lf 1116992771199549494) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 7181492323) (lf 1103489670777962516) (lf 7181492323) (lf 7181492323)) (node (lf 3277119) (lf 82473304375316) (lf 3277119) (lf 3277119))) (node (node (lf 18144022470681) (lf 136347495383068) (lf 18144022470681) (lf 18144022470681)) (node (lf 12027628456416746422278) (lf 1080990361923141690) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 136905372803303) (lf 1103512761327796256) (lf 136905372803303) (lf 136905372803303)) (node (lf 3252619) (lf 8560172038198548529174) (lf 3252619) (lf 3252619)))) (node (node (node (lf 40133852274697) (lf 9328721978) (lf 7305793463174249873470) (lf 40133852274697)) (node (lf 15570600072) (lf 981879282807029804) (lf 15570600072) (lf 15570600072)) (node (lf 1531272257522515988) (lf 136347495776328) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 17114800375) (lf 16443572328) (lf 17114800375) (lf 17114800375))) (node (node (lf 10403094675) (lf 1080947480969052184) (lf 10403094675) (lf 10403094675)) (node (lf 12282388627) (lf 8855301945472603127860) (lf 12282388627) (lf 12282388627)) (node (lf 1558295504352788506) (lf 1103492968507588616) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3260685) (lf 9127198728) (lf 3260685) (lf 3260685))) (node (node (lf 720660063086346376) (lf 819749693805658140) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1581121) (lf 1116992771199664182) (lf 1581121) (lf 1581121)) (node (lf 9003074085041039229124) (lf 1130512368188047382) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3195211) (lf 6272631656766815633428) (lf 3195211) (lf 3195211))) (node (node (lf 123708011454623) (lf 123151745351708) (lf 123708011454623) (lf 123708011454623)) (node (lf 57730333745161) (lf 1116998268757803072) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906676909) (lf 1103503965503078436) (lf 15906676909) (lf 15906676909)) (node (lf 3506559) (lf 8560172040397571784730) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1335429) (lf 98959536390151) (lf 118758262374436) (lf 1335429)) (node (lf 15235080355) (lf 1080980466318344220) (lf 15235080355) (lf 15235080355)) (node (lf 182524098199620) (lf 1035933474525855808) (lf 182524098199620) (lf 182524098199620)) (node (lf 1144046262788341934) (lf 1103512761730449446) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 42334217805837) (lf 119856096297032) (lf 42334217805837) (lf 42334217805837)) (node (lf 24741897609229) (lf 1080958476085690412) (lf 24741897609229) (lf 24741897609229)) (node (lf 14564253847) (lf 9150666041026793046100) (lf 14564253847) (lf 14564253847)) (node (lf 136905574121688) (lf 1103509465208782916) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 117108257235077) (lf 7084369463003828371480) (lf 117108257235077) (lf 117108257235077)) (node (lf 855784546461073558) (lf 8265096207105371308084) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 12913153249393756454942) (lf 134699570036748) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3195163) (lf 8560289124092278980616) (lf 3195163) (lf 3195163))) (node (node (lf 18143888236565) (lf 981883680853491740) (lf 18143888236565) (lf 18143888236565)) (node (lf 15235342531) (lf 1035933474257109050) (lf 15235342531) (lf 15235342531)) (node (lf 131407277777063) (lf 1130512368456482842) (lf 131407277777063) (lf 131407277777063)) (node (lf 3440993) (lf 7969876226739257507860) (lf 3440993) (lf 3440993)))) (node (node (node (lf 2483101701) (lf 136348502523932) (lf 8781623047872106397734) (lf 2483101701)) (node (lf 15369412773) (lf 1080989262411497500) (lf 15369412773) (lf 15369412773)) (node (lf 7449731147) (lf 1026937269984591944) (lf 7449731147) (lf 7449731147)) (node (lf 1666396739890462770) (lf 1130534359763107882) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1187979) (lf 119856096428122) (lf 1187979) (lf 1187979)) (node (lf 3154468903) (lf 9371981911925203976236) (lf 3154468903) (lf 3154468903)) (node (lf 66526963769429) (lf 1080989262411546724) (lf 66526963769429) (lf 66526963769429)) (node (lf 1148555360443678942) (lf 1103503968053215306) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 10268893331) (lf 954846689523990552) (lf 10268893331) (lf 10268893331)) (node (lf 532525) (lf 9150620987438333214772) (lf 532525) (lf 532525)) (node (lf 193520556769312) (lf 1130488178797658132) (lf 193520556769312) (lf 193520556769312)) (node (lf 3260715) (lf 93467883945996) (lf 3260715) (lf 3260715))) (node (node (lf 10805829787) (lf 1080963973643681820) (lf 10805829787) (lf 10805829787)) (node (lf 125907840311491) (lf 981896874993221690) (lf 125907840311491) (lf 125907840311491)) (node (lf 62129454243941) (lf 16845635616) (lf 62129454243941) (lf 62129454243941)) (node (lf 3244399) (lf 87970996813846) (lf 3244399) (lf 3244399)))) (node (node (node (lf 13221666949) (lf 1008905281637974068) (lf 127556503011396) (lf 13221666949)) (node (lf 15503646887) (lf 8412526040109193527340) (lf 15503646887) (lf 15503646887)) (node (lf 6107586579) (lf 1117015860944044104) (lf 6107586579) (lf 6107586579)) (node (lf 9224480056518695862450) (lf 134706147213360) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 3288604689) (lf 774702701744455704) (lf 3288604689) (lf 3288604689)) (node (lf 11216124835161333678124) (lf 1008905279020417076) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 15101272217) (lf 1130494775062216712) (lf 15101272217) (lf 15101272217)) (node (lf 3514795) (lf 81372987424776) (lf 3514795) (lf 3514795))) (node (node (lf 48929945329673) (lf 9150566928849641881624) (lf 48929945329673) (lf 48929945329673)) (node (lf 106115691372703) (lf 8412580088802280210486) (lf 106115691372703) (lf 106115691372703)) (node (lf 15504007363) (lf 1130488178931875862) (lf 15504007363) (lf 15504007363)) (node (lf 3195205) (lf 8191029990041315360788) (lf 3195205) (lf 3195205))) (node (node (lf 53328528793625) (lf 954868679756480540) (lf 53328528793625) (lf 53328528793625)) (node (lf 12027736546106338197510) (lf 136347495776314) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16175145189) (lf 1130496975964553252) (lf 16175145189) (lf 16175145189)) (node (lf 3449251) (lf 87971265249306) (lf 3449251) (lf 3449251)))) (node (node (node (lf 9740205143286557491204) (lf 123154631229498) (lf 8560181070686570725444) (lf 9740205143286557491204)) (node (lf 32438747488291) (lf 1080958476085575724) (lf 32438747488291) (lf 32438747488291)) (node (lf 121510330785941) (lf 1144050653250650184) (lf 121510330785941) (lf 121510330785941)) (node (lf 17114783975) (lf 1130511271360757822) (lf 17114783975) (lf 17114783975))) (node (node (lf 12013723795) (lf 7084324427007554584600) (lf 12013723795) (lf 12013723795)) (node (lf 99517816152213) (lf 954862082686779444) (lf 99517816152213) (lf 99517816152213)) (node (lf 9224371956933029675210) (lf 1103503963624030216) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3244303) (lf 111059801817096) (lf 3244303) (lf 3244303))) (node (node (lf 972865490711134344) (lf 918828887084204060) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 4362477601) (lf 9150539923744552026166) (lf 4362477601) (lf 4362477601)) (node (lf 9003074085041038983332) (lf 1130525562327777302) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3391821) (lf 91269397528596) (lf 3391821) (lf 3391821))) (node (node (lf 864779649745617040) (lf 131948912115740) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 58829174317131) (lf 8265096213702441074752) (lf 58829174317131) (lf 58829174317131)) (node (lf 69826572574827) (lf 1130496976098770982) (lf 69826572574827) (lf 69826572574827)) (node (lf 83571943637016) (lf 104464342564896) (lf 83571943637016) (lf 83571943637016)))))))
set_option maxRecDepth 524288 in
private def p37636 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x94c8f751f58a6a12ba8f9c7350f321dba8f8c06900d6383a8f7c18b1b1947b612891eb84160a4a8f4c21104a1479e8eb806922b639448f2c4a91c9a478e2c891dea2b70254351915aa3c31a8432b864b064a0e241b651df87220f7a8eec54d0965475e351843f088646ae72890eb1c99437e02890de9bdb42b46dd419d812e0672562c6a105a237b40d5837106ea0c641c481ab0d461a848569181237d2b063508abd158a2b026f6ce7d23ae37b48ca82d100e21a848d581c306ea097c7218d250536212c428c0eb01a1212e3508851109a18244254ac58c122b128d5c2d10d420e241b6837106120c640e881c91c860b0c0488d250536036473a8d6d088a019c05e86fb0d8e1d14170862b235609a473c51db81220a6c06c8008a3b343ac75851d79bda46548a88e28a3ab1c5409951d381da03cc8ba8d8ea3a3367c8758da2a39f01e40008132a387470c05e51cd81420b748e5c6f323531fa43a351a3813603426f6d1a905a202548d18e7d0d4237b40d581d1039a07240e1838906da0c241328d6d2396390a8e3d1c70179472e8dc91aaa3931f5c38a4c218d4230a461286091841471e38a91c58fae1bfa8d5cceb00ce0af406e8dbf1b2a46ac0aa80f30e02436c0994ded85a237b404a807101a1470e38182e323831b543a651bfa37a369c0de8d5ea37b06d40dc8d7ea37700141ec4009857a1a8c16e91490e8a0024033806b0d8e359c6bb873921d60a142f38d7aa373023c0488d8ea3530b4404a8071235237b406851b5a36a379a8dbc095228146d614b8e28a3671ddc20451b18fce1c428d4d1a91bcd351604a819f0156015c6a251a9a352390a8bec06722f946be033803f01b605548d6c079228702f48a186e4a35339f41688095234638a410781c3039207340e881ab0d4a0ab414b91a8a35735b473a8067088a02f28d4c0950d4635b403391a922b639ba8d4c2c301221a8c21f85e7155a0a1439d86cb0dfa02f406f8d8709da37428d3c36d234b0dd40e183889bdb1a8406180e3226d336e6f68cdb07d237c28d1c21b052546862c083dea33f0ae403486a1017a452437f83770d9e0db43988309049d45a68b4872ca29f1a8c3509149227e453a8cec1b50265466e1688324a3331f9c39651978fd21c7a8cac6a523270abc1598099059a463a8c8c2b3231f0854149518d8fce1d9a8c5c0bd0dfe1b3c3b583d6a3131fa437e51878e4607b28c2c0df230944e63509138a30b07ac8c1c0bd22861c8a8c0c6a30333025c0cc513b8cae192c0378071064a44ea8bfc6c70dca01e28bec0f322f702f437f91798d9e45de38a8134a2eb0724896517381ea052a8b8c24f22df1c5c3e08732a2db04cc03c916b8e2245a63f386e4a2cf1c948b2c7e90e11458e20d8406a2c31fbc3e7515f81be45228a8c09922a1457602781690111456e2148414a2b31b5439a5157a1d612e23dbc7eb0f6d455639a9153817a1b54381419d8d4606728a8c2cd051d453e8568ed8a29b025c0ce514b8422093a0cec0fd0339452616e9147817a45163a291438fce1bea8a0c057015544fe3518441087a44f675c90eb1d9144ee35080cb019a0dd23e5c6a1018603141ba46dd8dba1f2a89cc0c5226f0e241b846db8fba1b6c3e4862ca26b038404451338cd61adc84a868ca263194c325825f0b6544be11f8300a25b1a8c895c0970339426685784b486df19ac84c436d86de033c1b651298d42449e16a8626a1f71a94350835d0c4e18da3a9c6150d811b8626485d121f51a6e3708752843f199426c869a843b087410f865ea24b092c18751238676261a890c4770dbf1e1434886df0fc5447e88486e38dc61fb288ed0f90d21446e0a28324a23319b42e4868ca22f19ac35c51158cce4452371c6e30fb21a4288ac2ef0605444e543833514f1444633e9104a21f19842f186988d2f198434b510d8cd61a42885d0d5006d442633986b88e9f1fbc3a751078a1a1aba882c6610d351f4e3e9863ea2071e043c5c7ef0f151a5e2eb8696a2031b6c3a88310a1ff197c87ec0310066158a145c2cd051543ee34690f98a7643de3ee87df0f3d43d600e8033079943c628790f0a1e71444878c2030402070c1c150ef85fe03e409250ed87361042875c09b07361062180c667060143a607a8124a1cf0b84872c72d0fce1d12871c6a10d5d435e86b84b4a1c301cc34283e2a1bf01b4073816f011143763b690db8f821c5a86cc3e30b4316642d0865ea1af07143408534a1ab085c10c865e89631a1425890d380e60f8a868c64d0cb212ca34ec6790d39433e07381c102d20802866c0e700da432e0ba8088a19305c427450c782c6082607a8126840708240618202a18b17e4357469f8cc21a7a861c6610cee1a6a860c54708ad42fe0678204a17b1a845f044118136104225bc4b70c9e12c285dc54b0d5d42e62a086aea16f115c0618534a16b33e42768d00a167199c11f857ea16312cc2588685215d429e04d8395214d42be039839307c542b60e285470a6942ae03683e2a15301b40748088a14f108c20850a58cde133434850a38d1e15a4850c7db0f4f1fac3d3509f8cba193c12f8324a13b100427b509b8cd616dc2dd85bd0bf6426634790978d6e42563ec90938fde1fb20cbc103032d42463378690a11f423c19a834113a9423e4f5833b174542362328467006d422e10d82cb04c5) (ReplayFast.packedGroup 6 0x37466f43339cfa0b6c0e6819d2372061472182990665323635286a30d4232c43028cad0c6e178c2ef8caf194615a488b858fa1261e922c6cd2d095234d2199c5870b1a163c10880690bce0af435286a30d420a1439c873b0d8e1b2c3a2872f22960c241b6837705be18145618cb1217a0ab411d84ef06660894661856917ab18fc8b087a495830cbc5e548d78916323216dc1cd033a46e40c28e7d1c860af456286a30d4237fc6c780690b2238bc87584a9158238c471c843f037213b405e86fb0dfa1bfc36386cb0d9e1d1438f87770e620b6c46b824f06120db41bb82e50c0a17f465848d7852a1a8c2c88e2f21d638c421f86a1002200541068191081a101c6ef8609013e230446b8d1c85b701a421f82bd017a1bf436587770df61b1c3a2919f05c200542fe840c830b07340ce8e7d1c860af456286a3030a43ac25482db0f7e37fc71c8d8f1c62111455fc093158201a42548e390d4206e455f80bd22921bfc1bb86cf06da1cc41848252958301bc06980df01ba03646dc8ce322ba347255fc1cd095238e427681b9012601a414a8abf017a034c06e80d919c6484468e4abf852a024c03486a10dfa1bfc36586cf0e3e1ddc398825304a20c2400880150f960dd40c884070192106c04f80b11a391efe04c82cd051e0a4c8fd822d04de1ef68ca81cd00de1a94350804f01c209ac04482ad02d20b3489b42db839a0614254819d1cfa390c15e8ac505b61ef42f38aab1b1a1efc70c4aab812201a410891e9050a1cbc3f4873a8f7f39f45628e43030a073416d87bd0bce10fc13c8091057a1a9435186530c9606e427688bd194e2ab42d982ad04d61efc05e86ff0d9e381439891e88f7f037467547bd8122073425486a321d606740378da31c223b040dc8211088a467c06980df01ba03646e68cf922ba34ba16dc09109521a8c875819d057a0a5414b829b0f7a0b6c3df8da31c223b040dc806923d211148aa484ba38a1cc23dfc6a3087e179c3df8aab00d2212c45e4aab887e179c3df809123de025455586cf0e6247a455dc8d71bb52ac602c80aa9557025437f80bd0372362446bc05903b51efe0488d351bf2386404a805900d2039405791e9083610c43978e9d0d960e3c8d947bd8952067415e87bd087e179c30887bf0d9e1cc446b8e1911b701a48f448d78d4a1a8c46d86370bb2235c5558ca691b71a8c46d8cad155747a4425c4ed1b191ef614d8297052a1a8c8758d2f1be60a0602c809503b7039405541859c86061414c81db030a024456291f1039a067473e8e43057a0a046c6821123d21cbc365873b050a179c8ad8da28ecf17fc65542818d4a061413c8281055a076c0488ac523e2192c32985bb1cfa390c15e915b24161d9c3de8e11042247a439786cb0e760a14141920d0d461a8431585ff1d8a32ac135818b19f203748cf47bd8bce0cbc5ea47678d4a09e415682bd0c5218dc13587670bce2f5430887bd0d8e1d1419a82de8ecf384467c91e901ba439a140c1db030a2b1432586530b7607340ce8e7d0d462aac53d8abb0bce456c6d181891311076e0c28091158a47c432586530b7607340ce8e7d1c860af435191950ece2b0455f829b01b22aac53d8abb13120a040c4884b1b1a361c55881db233d2afe0488d191a1e34448f480df035a4552425c6a310962aac53d8abb157e26242f38447031210546d14ac18d461a842228443241634b4758809b082a0a6c29a8447157d1d9e7218e7d0d461a845608767088a110c8568eb095831a8c35086550c96037406c8ccf215a433c2a684ae8ecf46540c28091158a47c432586530b7607340ce8e7d1c860af435186a1240203141b8876703fa0a6c29a91ee957f1a8455d8abf0bfe2b02900c6a30d42195432590ad243612ba8f7c0911a32343c69a920123d11d9e15e86a30d422aac53d8abb157e17fc8f74185958a47c432586530b7607340ce8e7d1c860af4351818523f637fc7178ce3088603749028d1d00761d9c1f683e91c6a38b48538e31243a03ac90d521d9a3a363c8dc86a31b72068490c8a45080228a290dc1cd02d615341005219835a068405e80a3242f1bec3f386f0a40b485c0c28ac523f6338c7178095240a0fa471680e50862016c0575217830a2b148fd8ce31c5e1a948ca82ad012a481402c83e91c5a039490ac431015947ee04c82cd051e47ec8ca4185839a01bc350818501320b34147829306e2465400f80e1011205a41c44185958a47c432586530b7607340ce8e7d1c860af435291b91bfe363c717844301d20614906863704d60ab46ef820d04a21cb4363874524223474909c0d905460b82908c095009e02aa0c2c2bd0d4a1a8c350862b1c7a09ac1568ddf041a094439886cf0dfe483c0c28a450bfe29220c2c185031202f416d8aaaa41f1a845ed85ff17a948363518ca917ae062452347678076481c03e82510dca0054363876707b1482e21f84431d5148263b880bd0db21c12903c72d0e6a1b1c36a86e50ede46ea902cac523f647c473e8e43057a37fc7178ce3088603748ad8e3107220f643b3876f0d8e1b54372873500fa000c1285203839a01bc06852018e6206e48ffc6cf23fb1bfc05e51fb812a0b3414782a704d947e605e86fb0dfe1b1c36786e50ed646ee8dd807ca3ef1f5c3b551ef839a0674350837106ea0ddc18482e50e8a1b1c37d872d017a)) (q (ReplayFast.packedGroup 6 0x7240ce80650d4235846b780db058a0e1c921837d245621c41a98892a45706740df8d61039235bc1be81cb1afe49240d580cf0d4202f48a486fb052a1f9c8d987451ace0b9413e862924562e9a8bfd17f0df54926351843d088235ec8758d76a48f06fc0e48065061a45846e080db02aa01e437287e70e2245d2922c2930062066a8bac1c9037e37040aa81ab00ca45d46aa80ef026945d60639174a48739141868d68a48347ec5d047418e060a0c3cc8740a47f378c712923d8132463a91dcdaf066238fa3b0c7d70ec11dc63ad8770a42f485c05e52398dfa02f291bc0db234e36d291ace2506623912919c0990435255e0a88956a46332340f54d7d9b9e35f2917c06501aa028403d922d8f7a1bd2912c0f302652c9691280bc943b019406d81af03d604cc8e4872692af056c6b042cb8e821e6437c421b84360b2c149491592ae2454592810b134d255e4ab8109021a28724abc957021e23d2915c19d0d42072c3118d7f0d663612914c4b902d612ba913c01d0335460e8c181eea44b1f043804dcf9b9e35840b08cd29b9f05640ab8cd69afb35f46e7815519f9448622d84c72241488e335868e8f1b1fac3c647dd8fbe1f72910c7030179487e6cb819d1add1e0e3f58782a437187c6ca921b1cc948761498e2aa437067490e921b0cae192c191521d8cae192c19191fb86ee2e348fd90bca4370e0c9064ac384b60c82544c6a114fa2b0c1a68a88a41b2e345d0520580d2452c12791eb1b1d4806398824e971b1a845c6834b06a6309a5c6c6a1171a0d345b151fb86a22d4a8f7c2890e7a1cec3eb87e90e621d1c8a591e906a216048f0c2e50c5218728edcc211d05474e741843f1d1946ce04b91b2a38b07241ba51b385220a3c01880cf225946a61fa804100f9469e0df9180a33f1704851419d838e06728c4c09722eb1a8c8ae5161812e1a8c01e8d5522bb03dc0cd514781c646da8a0c431015d44e635082d50c66188a3f6c7ef0fda445a384c7090fd21b9a89bc0c301ce44e285ad0b519a944a635186a12159187e350818505aa469c30f818505aa44ec32b864b0d420c940e68371071243ec313859d04ea09bc073816900a6022287dc6530c961a84873c6270c4617642db4e1d856e0ae46ff461f830a0b543508e1d0712070c1ba825f0c3e18cc87d50cb80ce38e48e981bd02753876350836d04be44a26d5c06719c638f4717815507de020216fc441087a0b7a69fc0e12421343e06180c72281342e6d58d3f1a16067c6874d3f834a068469f4dab9a82361c0d18d109abf037c6884aaf955e357c0d68d60994702f48c4873a8f7f328c3df8d1c9b4b1a8c71890eb1c5d366e35184151842106c6b9c03b01453496108859104a9330e034914b04a616447174caf8fae1cc2651c2a30536377a646c7270f7b1f5c37446d980d21ef236ac5e71c211b3e351843f08860b7e70890eb1c1d0b6e03386ce830b2b1473e8e43030a0b6c36a8e110d4643ac70784431aca1a8432b864b064a47841b681c30d960ddc16686d91bfe476c16f46d5830a39f472182bd158a1a8c35086570c9601a489d832523c20db43e586cb01920b3464690eb08320084019838b072a45d46518d771ae6359c221859123d21cd436a876f07b20fa41f28cd3219635f2651c6a321d60ddc7148e6b1b2a110c0da91db22b63492646c2db1cdd081e075854d040d3086351809b21d610542148d2c983f037c06e8cd695631a8460f8c210c0a309a367c0bd0dfe1b3c38a813a955f06bc0da8d8691af1cec8d482e085b706146b68ac5030a47840e182db036a46046ca42db958a06148f086cb059a0324350864b0cae0c941b683770f960b6c73e843f0126390c35186551c52476c69290ad11ae03746758aad809e433425948d78422467c14a82971562379a3dfc2971a291ef601e80788db306d48c08d8c8d971a8432b864b03860c941ba4185958a1efc0c246c79c2216447544185830a0b6a305d1cb0149162e3f486f28667451c17042dfa2b6346216dcac51c09061673e8ac5039a06740c282df06660b6c8dc86a30b1643ac737458b9cfa164410880691c860af43508ea90db2182c14287390e761b1c36587450e5e452c184836d06ee0b7406c858a8c1739f42c88e430d461a84305860922b646546968aaf150603640c5919e8db339f42c88e430536162e8ad8d2c86671a8c6c68da30b2243ac6cf42df85b607340ce91b9030a16047218ac51cfa10fc2f383331b1a01a42c385911b56367c16f8295052e0a6c6c48d0f04d6016466a80dd012a01bc07290af07c602bc6cd838b093e106c0208da508120fcc3be807d0db21bba16fc1cd033a161c6d5821100d20af435082850e721cec36386cb0e8a1cbc8a5830906da0ddc16f82dd0c0a037456187bd19a90cce73e82db039a06147218ac506920ccc2c548bd8d461a8406f90ad1b69162e0ce91b90bce22f470c84a91c1e162c2c291f11c3a179c21f82bd0d4a1a8446b8299065e32bc53e8be10d8e0ab411b86050e8a2b8c19e82de91af1a943518c8d044a0a5c1568aac917b10fc2c082bd0d4e1a9435186a10caa190c0dc84ed1962181465686370bbe328c62888bd1c1e42bc705849f075e235a45ec6a3117a0e4420687770d961bf43c980bd0a3e037c06e85371b6a433c66f4caf8df61ce41428287041e062c6ed80bd04d6) (q (ReplayFast.packedGroup 6 0xb92932c0cf22c20cc491f51618d4645845a55257a4ae3992931c5e71c554986163806501ba02f437d86ff0fce1f5c3a2873105ca094431485fd0b022ac292fc2b9019e1a8431386230b0218a4128925da1ca0b9292bc0cf0262336c3658dbea4ab0a4c6dc51798bf60612435ccdb0262219c067886b22f2365c3658d86a46f07140e88dc0a2f321ac1bb91791cc948761a081908fa31fac3e8863ea4032e0412751799c0a336c09880cf0d421b2c1b6830922fe0ae46dd4b818e6a1e6438c813a90d7381466d813110ce019432b864b0d420d24162830d06522e048fd886b169a023c8e38e5901ba47748bc8b58a3bb06ac06786a323ba094c39a87990e0602f4201860f1d823b6487590faa3bb033c35085810c12189c76c51c7861a0b140e2917f81e606ac032813b0e2e1f0439991ea969b369c0e28d8690d70c345c082c5069204c4433864b0caa145c0e9917f10d60d3428c91dd169921ae350886b0a2e04c443381ab00ca1a8c3258655097243ac6d1843d238e02f416d86ff00221f5c90051c790ce03746c8517f869204c4433851703a62e043509161069a45e60c489c0a2c303cc04781ab0d422d6428e851905b62d340fa891d00ee2d22687c6a30d422e041a5835117992d7635186a116ba30341a98b9899b7343c70286a119b60c241b681d50711376e032917e9a1f06ac8bc8d0f22ae39140d591791a1e055406d82c5239d343e8bc886722c2055406d81ab00ca363470380f3244a471c50e87151a32067c3eb8d490eaa343c6ed8dff0582485619883549bb70a5403282a71c02376c15d803f05ba01e48eac7bd0e91471e4338d8d011e45840aa80db0356033c0638065034207ac8b6872906621f046ff86f7051e0a5401d80a0a2db03cc047916ca2c31a841bb916106120db48bcce05061a35544338d9701e6055406d81ab00ca45e403d86e50fce1c4409a51798186031c01c803b0082349c90a8e7e9ae7033c063820b042248726aac1d50262219c0e98d551cfe0fa41f98e8109323a126aac8671b2e03cc047815501b606ac0618065026a1c443f386f10e4635540f6853708a2106c2188d731a4d355606180c7033e06846aa8d2700ae48528b6c18f22f21c828b0c15501b6219c0d5806519b6363404792250e221c5c3f387c10dca1c048b080bd22da376c8bfc03f00f145b606d80c3018e019403c8039007634640558e01054e38728b0c2df1c320744703837d1c01455e0aa80db0572473a6c1c5810c4d336e03281550356336c91287110fce1b940aa80db0356033c03291cf00f20ae415f803f247d336e0aa80db10ce06ac8e782b91b21219e06780c70d46072c4338cdb246e386266dc1bf039607240ce80cf018e1a8c35086a5246649546c18cdb087a1114220913f1b4a189c43885ad1d6a37247408ea9082a30848ad8423070e0abc7268e9106fa0a6c1fa8a849b071a8c32586550122024c8ab8e3099b748cc66d8d83037e072c0e4819d035601948b08e2b1b72036c0aa917f017a1bfc8b687d7000247528bfd233019e192c35086550592495c71f516d9b0606fc9198db902aa036c8bf51619b0606fc8b081551b7d458692e8cdb1b0607240d5806522da00048b081330582471a8b6d25d19b6360c0d580c700ca1a8c0cd80ed22d949760df915d80ea457292dc0652359496616082b71c89495e31385ad097145fe032917e9a8346246a05255839639d266dc1cb19b639d2929c0cf0d4210ec21f8eb11db249162d6862699b7219c06780c70d46336c91bd237248a37fa91bc86724a60b7c6c181bf1b6a05540e48e07246e06ac0328091058246b2929c03d231235228bac06500820fd403d42df8d460b7a66dc0cf018e1a8c3508cdb087a1114220913f0c4e16b475484190066066a6f9c2c91c7d336e6c192331c52336c3b687c10e2e1dac3eb86ff037e06ac6f98e6f012645d403282c11b7e036c05e5251a4661a9431486370b5a38bc7268dc91d020b0406e924d86fa0b926f9c1cb033a1a8c325865522ad336e18480cf0196031c03286a3249a494466d821304c639bc133858121d6106473c8e6b07160fbc1ec4cdb818e019403a86a31be643ac20c8df107160e5466d83d6a4a301940e48309249a468491992511c51468606780cb018e1a8c74190eb08323a0401a838b2342098a928c0911b0606fc0d582c1235e36fa926d2330306486c92685e71c5149361848065249a49442c091df1cfa16b47355251819e032c35082630c4e084c6fe524d812648cc6c181bf039206ac06786a124a2189c049923300ca16048ef85ad1d0237249268e2ea4a33a346ec8e3f249b0b048d751bb87d20f626c1c19d1ad9255e06780650d42189c2d688710b0235dc6c183ef237521c606786a10b3e189a433c19d0392255c6b782c5037e358406d88710cae192c12583290306486c03283871ad20df4433922a92af06fc03a895722bb036c60f8dba92af21c40df819d0356031c351924d058a473c4ab815522ba35028f5c0cf018e452c12791eb1b71473e03291cf0f321cd41278011000645b28e7c0650dda1c648e7524f888a44fa425c84b04a5493643881c9037e06ac03291611b82036c0aa80790dca1f9c388813897031a8c3508b81069a2d2a925cdcd21d63722924c06502aa04e2923c0bd06b21c043e0875690e3491c0c1921b037e) (ReplayFast.packedGroup 6 0x1484314923300ea38e40e881cf12ae38ac6b3924d23aa36aa171c6a503a6033c35086270b5a14843148867246646e40d58065227e0abc8ad82e31c7238bc71881d10876255c19942e38d4a074c919913f055e456c06786a10c4e16b4290862910ce46e40d58065056e1d1c0e88d8d05c60df46cf8da30876470a3a3c1d3019e1a8431385ad10ce48cc8dc81ab00ca3ac4760843b06650b8e15b86a503a621c4919913f055e456c06786a10c4e16b4290862903aa219c8dc81ab00ca1a8c1c38d8d06fa0cc48e182e317322e843a4874708061f5c3f48ec51d521ba439d83ef0506000c03e513f83a6033c35086270a4218a40ea92330c3e0e1c4ab8d8d06fa29c4547835304be29b26c6c1d3019e1a8431385ad10e201947438e8b1d02073c1f78d6f05c205543a680810f321bb266dc37d066229c2290c1d32466219c06786a30d421a942908445087a11048bf913f1b4a189c43885ad1d523ad48ad90a718420abc74881a105360fd44be45218c52219c0e99233237206ac03286a50a422b1431b89572466099c449452190ce074c91991b9035601942908957017a1bec3f38745249a39924abd259057638aa449c0bd06661bec3f38745249a38ac14b8de890d7451405e452183a61a840e681d524660e241b683090a420adc714452190ce074c91991b90356019405e86fb0dfe1f9c3eb86e50ed61c544ab8155244a36520e9c8670356033c03286a110d6336c0e681c11126188c31491bb03a636346da8e071c320b7c04780db017a1bec3f38745249a38020e9c0cf1126336c0e0886b018e01940e985211ba2036c72c837d24be082c10882931c7114868dd80cf0d42224c313858119b6070443381ab018e019435185211b0e036c8bf91d1052600d41058419229e024c6d151d1a372363c108914ea2ff1a8c21e844123a114868dd80cf0d42224c313858119b607040d580650d46023c2908d7322fe453c21e8441249535ce06780c70416084492a4521811e074c8dd80cf0d42224c31385810c4606ac06380650d46194c32580db1ae616f42db83d521d6487c1058011000608441498da5087a13b405e86fb0dfa1bfc38087e70fd21f5c3e086e50e3e1cc43cb807903260644129835303c6148290fc629229e094421e872d0fce1d149268e509ae7036c04781d323761a8406788930c4618a40d58065243e35cc91fc0bd06fa45168a282e4a43f033c3508627018e10f4220921f06fa497c10582110526369290fce5d0b3a39326b9c6a1019e224c31186331cb9074e8dd80cf0d42224c313858119b607040e6886b03a606ac032921f1b8235cc743808f01b6453c8e3c6a3087a110474190eb1d0146ee66d81cd23760b1415c8e44a377336c0e68e0705763802449ccdb039a224c6d3cda7058e0b247034da79c420b147464893912639f2560d15b1a79224e8e38cdb039a21ac43386a3112638647438da7158238e419891bb087e110c8ecd1d91d8146ee5608e390422219c6d3808f0356031c03286a3017a1bf437f87e90fae1cec3b582890bce3b0487584191d620e2c1ca85911b3746ec74e4ac190ce369c04781ab019e032c06380650d460a4c01a820b08323b0421f914f0b0216441f18eb09127471c66d81c1039a06ac03286a30d4211141c38ac11126023c05e86ff0fae1dac6cd923f1b6a381c7088e010d664992930c37d181948fe93081cd03820e1c06780c70d461a84105820d1ae60a4c91f86b31b7238c4932c37d09da3032930c4450356019404780bd0e021f043cb86ff0fae1cc437d87e70e8a07340e08387229e093c18492690d6649949308dcd09da343a934c4450356033c0638e831c563914276828f052a0b843028524a4cb1acc930837d248e343a930c08f088a1a8c3508c0d24c2491e2768e509127336c0e681c1070e111443381ab019e031c3508d8d1b2e361c6c88d8f0d660df4149889304164982560ccdb039a07041c3844510ce06ac0488ac11b1a365c6c38d9104220df49304d9b819e031c03286a307f6106401a838b072a0a4c7168dff22aa3692560c445238e06ac032808f017a1c043e087570dfe1f5c398876b0df61f9c3788cdb0382073406386a3158243ac20a841908360e2c1ca915b248e49a49328d2d0342366a934c08f1c16346402081a10145499603292578b2247a2923c0651b6a37246e291558b2246ea560c1ab0d4645549238ac11d05491e359833106f60d5a8aac6a322aa37028eec5e71795471e66d81c122b945fe06e8dbaa2ab373419885e709da2f2a8a7d15504a1336e0e98d6c958313b42f38ac090d7074c0e78d6c83a7195c325813119b63814435925706920ca48a781d286b306ac5c041d3861a0d6407982c5069204c443381ab00ca45fc0e98e7524ca083490051618d4610fc221924aa29f336c702886b24ae0c3409886570c960d241948359058a019406e925d229e45fc8b08ed8a2ff0c348e38358a2c3023c16286a30d42458471c833116962d648ee8b52a2c306ac06780c70d460a4c1478035052a10648a4843f1d81453e03282c5061a037492e8359011e219c0d580cf018e45fc8b0914f0d661114923514fa29e48ec933c295051d497606786a10c4e188c2c08629240b49741294359858a219c0d580cf018e1a845a692050e5a1cc43f387d70e8a1d541ac86b31b5e188c3148d9101ba)))) (q (q (ReplayFast.packedGroup 6 0x4864292c2bb1c49074e329864b0d42026410d82cf21cd0026433800901ba364400480d501ba074c06786a31cf2070c0e28d15184245048a285250f2a3a1c7608ed9066247723cac5252282002406a8d15184239e40e186a30d421e545e58bcd22ba1acc6cb515d8f2a06ac43381d3246646e48a08e790382070c29280cf0012037468a91451bf21c843eb87151b0a03cc03286a3026a01dc5d647959cf2070c0e9800901ba48cc91a4525819e074c00480dd1a2a45149198e3f1cf2070c71581c51c721acc0e08d6701e6450405b81ab00ca1a8c35085250f2a315c3eb807722ed45161978e4ca283345400480dd01aa30847288e7909da00240e280dd1cb1345668a8e789b573a1c69384ed1b5544f671c8d1d09da456c7184e8d9a4239648ad92469cf345740044df99b0a3a340798331032537ce6e48747034230826f4cd6f1af60b8c6aa4ddfa46638a26eac53708a11c1638280bc9aff35fc2768d7a9b8b361421f8d7a9b5f369421f8e3e9b471a8c89e4d9f8d463a0474390eb09da3a0a6cdcda509da38e26cbc5e71d05363e35985249a2b07040e28d149b1b02f437d87e70dca01f26c4c41b0829361e0328155026935562f3840c9a8b0b046f94d1587aa192c32a84b8984f1bec3f386e500ca2d3602083e900f92ac620c8e30951306844e248718bce0a241438011068e063a197c6a124890b8e1608331002600540c9840505110026721886703a648cc8dc81ab019e031c03286a30d420b8c00486270c4621c42c085ad0c520cbc15d8ab10382071454480bd0dfe1f5c3b58b4d184a477c76283df07161062612c3ef0dd12d3643381d3246646e415d81ab00ca02f437e87e90e3e367c7588e2f1aee0cc40798193066613b414d8c211d512a2635281d32466219c3518a891b3e3ac47178eb5087a0cc47548c2122b6429c14d82af1d220fd45394a898d4a074c9198867088210ec5a68e391daa3b0419883ef22b634d41578a8895630cbc15d86a1019e002435281d310e2189c2d6858105c6219c91991b90356361c6dc8dd51b920cc41f786e9087637348ad82af1a222a2614d8a728dd301948fc432f8012074c06786a10c4e16b42c0887105c6219c91991b90356019491b86e91b7237546e48dd1056e0cba374c2e3246e00240e980cf0d42189c2d6858110e2219c91991b9035601940e189571d163a04743832f87de110490483dc80130b8c43381d3246646e40d58065158a255c00492371b82365c7468e2b1d0e07045588d6f017a03cc37e86e90fd213b438f832f0325002654481d324662b144ab82e310ce46e40d580650d4239f455880bd00121bfc6c38db9070e1f5c1988ba717421dac2f38c24956310fc5584009838a39f400486b31ce9002643381d3246646e456289570356019405e87010f821d5c5448357038239f4714886703a648cc8dc81ab0662486c13e80089513019443381d305c62b14919895706f22a22612cab1018e019435186b30c1230940e28dcd21d610646e4838b072a0f641f48dc4984b031c03286a31d8243ac20c8eb107160e546cd4ab18d4645842228443038a4762544d233237206ac91b8dc11b2e3a1c0e091c71ade02f407986fd0fd21c7c37484ed24391ba60d591c7017a1bfc3eb876b2342148618482da85c7074c06786a105c6188c56286e905c6074c35080cf0c462b140ea83870a422a24919895710ce46e40d580650d461a946128ab11b5e38fc91d8cdb17322e8415791490806456c7644ab190ce074c91991b9035601945584c2590ce074c91991b9035601947468ab1a2922a3e35086010c0e309a544c6a1019e188c0e9923315123a34715862b052e3a2c1338de895130b6435080cf0c46074c919886715122e84906923b04be2ac2544c2d90d42033c3118a89174e17fc73e4a8983a648cc13e8e288a4307540e986a1019e0b8c3118ac5070e48cc43386a30a421ba46148c0b1746309413e8e3f1b1e38ac359818d03120d4c71c81cf1ace28760aa8a1c8dd30df4732452183a648cc35080cf05c6188c562895703aa0e1c43381ab00ca1a94374837d0a42365c04e81a1055e2632374d1b90d42470c6148ba3184a183c91d8e8c8a430df47468521087e110c8ed452190ce074c91991b90356019419942e383aa074c91986a50a420b8c5628637070e255c374826705591d1e9058eb908763b22374cda30c52219c0e99233237206ac03286e90e8e34540e7803b1a8a0a6c5448d971ade35540d0922e95131a841be8cdb1512470c547860f1b5d351643381cf03a648cc0d580650d42363c7158d6703420df4079916d143a0d4c4f746e980ca00fc03c86e90fae1d24170924d052e38aa68ac1d32466219c0d580c300ca1d1c0e78d8d1ac637a46c48d151a8a377c198916c9b1b099c0e9474784ce37e2171c52110ce074c91991b90356033c03286a10c4e21c42d682e3052a1d1c15b829b1b4639e40e88ed51a6a36348ad86e51d821f9c929913f8df602f26d1cda3039e39d273cc2e30e8e0a6c14a81d310e2033c35086270b5a44fc6c68e78a27f0b8c3a3829b056e074c43880cf0d42189c31481d510ce48cc8dc81ab00ca1b9437487e70fae1bec3a480bd24a2493421d8d271b57456c7414da382aa35b26c6c0c3018e0194040917500f20fbc7488039228234b23a3c1d3019e1a8431385ad10e2) (ReplayFast.packedGroup 6 0x2f6e1ad80230a3a105c3098e7d0586026c92781b9011e019435180bd0df61f9c3788ac51c8a1ba46d546138372023c1988d7f01361a8c20c839507160b0413c90eb249e019435086a5017a2f6c37f87010e061acc3eb87c10f321dac3ab87c306ae456c1578a8317c6184c61382d91c992f8e35086a5055e2a0c5f085fd17c618dc13387bf1c85309e032861307b20b641f48e4897b7493c1608065017a1bec3f386f11cc2026c3518ac10dd30a6c6c48d90882f14746bf80230a3a0d6c20b86e901361a8c20c839507160ad492781b9011e019405e86ff0fae1dac0c280231cfa01946cf8e0722aa39fa374c27906920b5a20bc51d1afe0d6c01184170d46147487586e9249e023c0dc8e7d0586019405e86ff0fae1cc492b81851c0d1ba60c28e80882f008c32586a30a3a43ac32985bb06b606e404780090d420cc420b86b317b62f842fe8ab117c5105e20b80d51581105e710821105821a8c875809b249e019405e86fb0dfa1f9c3f486e50e760a0c7308b4d05360e5469e842b082d0d6e351851d21d6002432586a10caa0d6c37492331c560b441ba831909711ba6011835b1cfa147404d924f0372023c3518e29184e0ad416684191b3e381c72283950b2203743748e7e984f38a428e86a30136365a1adc51d184e0ad4066835b1aff456c73c435b8046192c351851d21d6026c20c83950066493c0dc808f0306002403286a10caa02f437d87010fce1f043728757169a1acc8ad832b06b60c2425c84af029605ac0b38d0b13b12d360328eb9169a3a92613c51d0046493c0dc808f00ca1a8c6c68d7f2466366c6a280bd214e309c7164d8d8136002406980d5227a0a4c01380d09aff008c1a48da70d46147404d924f0372023c03280bd0df61f9c3788d7f1b1a365e14980350831364601d80a49b1b1acc011864b0d46147487586530b761a846cd8dff0b220cac5ed4d7f8136023c3518e3f051e0a4c14a8035042a105c6fe841b085200fc0528d3c8a3b13b47374023811e002403286a3004614746bf809b21d6345420c8eb11c720e5474e804107d2456c69a80d5031a0ad41698e591c320a6c108828300fa1ef439e418d81361a8c20c80290d4206343114d7f8a3a008c04780650d423b046bf82b505a60b541678e591c323a1c71c80dd042206dc6c68eb11b22100c8f790bc9b23019435080bd229e1bec2c087e70c3a42bc37286331d3a46a476a4d8d8d4210ec8a785810b1218743198ed49aff14747608023011e002403a86a10c4618cc72c818b1daa38e46bf81b7237a3a1c1ba831904e935fe15b80dd0d42189c2c080650eaa3ac41978e19042247a48a7873108061f5c39e82888eab037421d8c248e730b94872914a8a3b023c35186a1037213b46bf80c9056a0b4c16a82cf0a3a38ac6cf8e831c8a381c20a8423083203743aa838b1b2e3a2c2c086330c3914766bf82cf05a60ad406484ed0372008c04786a30e7243ac20a915b084610641c58d8d1cf2147431984471b223a5474883f51d693a561f783e91d41147603286a10c3a16046cb8e0f0a3a39326cbc065088247fc6cb4e7981ba03546904d9780ca1dac39883d907d247a47054d8d89da06e40478065227a369471680d5007611046c64739859e0b4c15a80651c62394470880dd0422147430b86331d8a1d5475490af1d2a01041fa807d0dca1f9c39c829905051d5606e84410b12309228ec2110d4218742c08251229e1cc428e87d717c61cf43aa828305b20d5a6c6c3e91b191ba61f486e89aff13b40dc808f001201943508d7f0c46189c314858103162ac47418e311ca20dc406e82b706ee0b943a4874d0fae1e64398870323d202f47088441065e3aa2558c6a3156136463508bbb0a322eba6bfc4ed0046002435186a10c46189c3198581031635fc3ca8ab181361064014818c8f2b00240c5879515620344038807321f52ac672886a5156135fe27681b9011e369489e8e251c7a110406a82bb1849062e04c8293004e062a558c0951a5e0abc14d88468f2b394471883490d4a03ac0728dcd070e1bce69782af04ff0a6c66d418d8d46026c6cb841483171a9404c8d90804739d40c4818b011e0194011818d056a0b541678dab1c56471c72280d500760a6c90b80a0831b002435186a10c46063404d84150832112c01480d0831b1a8431385810c4618cc01184ed04fe06340c4818b011e00246bf8e831ca23b141ba837101ba0c241bb8a1d1b9a1b2c919832f1c623aa415b84411849008e27686a306621e540138023005203341498ab084ff39d4037800900ca1a8c35084ed0f2a09fc6cf82d506ea0dc4184831906ee4504311862721d618a42c08e111ca2037415c920484ff01bc3ca84ed031a06240c5808f0012019435183d5088239e48a08dab1d06035401d809b082a106420d838b01461bd437987d70fd21b3437e801704fe02f28a0c6530c961a8416a913906ea189c18c85b69cf301bc00486a30d42074c7188e2b0136105416a86231b2f112c068479580121a9419887951b3602641678d91851e0a4c10a80d101ca0aca68ac099059e0a4c01a86a30831219e2c0914e8f2b0cc427681890316023c00480650d460f54220879501d6074c718913d0136105406a803b01a2106c05182b5242d1e5622083d509da023c03286a303a638c46dc913d0136105406d803b0836)) (q (ReplayFast.packedGroup 6 0x192c32a8e2b0a860dd418c84b48d8f110c1ea86a30d42002429a80651b2e0e2c1c88ded0d8e2b041ee4ded8d46106604d84189b8b44ec0684d9788861a8c35080090a6a01941eb83df07da16446cb4d458c521a845f08605241e2f5a5eec2bd058e3802143c023050e2f0e06d80dd06f1182e2f38b5286f31a8c3508dec85c71c7c39d860a850f0de4198828705c61a8c01190eb0d4209e43528e4d1842027414d90ad055e37240d0897885c7008c143837905b3026c3518419072a1a840048535082a0cc413c83490d4a456c8568543088e0abc1c382e315122edc53982d917252a261f683e91d310b8e7248d211b760fa45444287836e008c00480650d461a8417185350a6e02041438ea9095212646bd8ebd01e6056409a87110fce1c8c8568dcd03e20df47284bc185a60cba143c02306f20b8c04086a30d42002429a853706620b040db808f00ea10fc1fe8403178237145e187471a8a12a424c87110e2e42b422387e70f8237646be8bdd0e461cfc0f8828705b239825e1c2d3178537161a486a30cae192c3508d9f09520ca48fd8ba1215a0e1a6cfc3490d461a8472690ad1b920e1c6bfc37d17412f0e35084470c45020635186a1001214d429b81b700ca10ec56090ad0a86373475e81611ca20df40408c8d03e10b8e1bc82c1036e008c0478065017a1bf437f87e90fae1c7c39d871505c62f0c3058ea9095235ec0798499026a056475e4bc385c60de4160808f036e019405e86ff0fae1c5437d87e70e8a0d240118d451afe366c5e1835b1d5212a46bd4d7f8d420b4c31186270b3e44a49284d4580ca3ae4438849901e604d40ac8ed097871a8c01186a1001214d41bc82c1011e06dc03280bd0dfe1f5c39887150dfa1fa439d83310692366c108828908020d6c4388d150c3a42b4223838717862e541a8914a9a2b019443348719d7212a46c2435b836e023c1ad42e386f20b0404781b700ca02f437f87d70ed61bf43f4873b0e3e0cc401180090d461a84171860b0a6a2b0443883d695830fb42a18ebc90e31cec38f808f002600540c783470505184e002807c8c170cc416081b7011e21c2171c3790662182c1718ec905a61e52171c3790582023c0db8065017a1bfc3eb876b0dfa1fa439d871f0046002435186a105c62b0416986130a69182e73783790582023c0db8065017a1bfc3eb876b0dfa1fa439d871f04f20d2401180090d461a84171860b0a6a0b5c1eb83df07de0fb42c0861d0a8618cc7664ac186f20b0404781b700ca02f437f87d70ed61bf43f4873b0e3e008c171860a8c270f5c2a183ed1da1182e00480650d461a8429a83d707be0fb42c086270a863b421bcc1b70046023c351837907f6026c87584150832106c01a83950c26287468a8291052a2b046d18e4d1d220104610860b1b3d2b0635190eb08863a945608b4d008248b40524a1d81361a8c20c83950d420fec1a48da51c5a0fa48ad90ad1a3a36e41c381a11c4a0df44ed46138d46026c20c8395071600a4875834900ca184c10d8d151b4e02f437d86ff0fce1f5c372876b169a28746d58e0e943b01941eb83df07d2164470546138d46002404d841907160fec0328da50c261dac3eb86ff017a0ad40c68d4486f306dc01186a30d42149450e837908861d1c21f8daf0952026410d8dc5215a1b3c1868dcd22ae39421bcca1d059206dc011808f00ca02f437f87d70ed61c541bc92331c6235fc71784a91ace03cc24c813502b238d26bfd2330722184e00480650d461a8429a83d707da184a1bcca1d00462f8c6bf8023036e0b240478065017a1bfc3eb871506f2366e0328e0f095235940798499026a056470a437981320b2403280bd0dfe1f5c38a86fb0fce1d141a48d9b019a36ac25484991be238a4148829506f20b72714c6ff0fae1cc40328035041609442c083e29be301949218e551ad2056409c4dab81321bfc3eb87310df61f9c3a286e5059200240328e4d1b3e0a541488031041608541278df106120c346ed8d77029a052a6cfc2c90d461a8416e837d215a37226cdc009031508ae115833d05b935fe164808f036e019405e86ff0fae1cc43b583d51afe38443638251002a0f7a6bfc08f00ca02f437f87d70ed6002435186a1072235fc29a83d707da365e2a18e149aff0e4403280bd0dfe1f5c5edc76b17b52f8e164808f036e019405e86ff0fae1dac7188dff17c638bc2548d7e97c701948f14bdb8b220f7a50ec0230a4a0d2435186570c961a8471f8ec90132086c7108bdb0e8e100c25483291b0a42b48fd80f3061a37645a9818914392f6e71f8099043638841a48da7036e023c03280bd0dfe1f5c3b58bdb1d7212a41ad8d8497b7002435186a107222f6c1f68ed10a8614d25edc06507ad14960db808f00ca2f8c91982d3065e38bc6c68bdb0ed61f5c37f852501792f8e00481b71b062f8c6c684a90932309c6ff8e351ace056418691ce9b1b105c0e98e2e882f0f5421d84169b070aec1628e0097c700240db808f00ca1a8405e86ff0fae1dac3988bdb1b1238bc5f182cf1b0536260db808f0952309c6ff8d7f86b6359a613c2cf03152f8e0328e0f1c5e026416791ec97b71a8c35080090a6a019428e839107be0f5c2c083ed0c4e0b3c309c5431c6914761ea841783a638c21adc0f3061a0b6a011ce75004614741ad84170c262f6c06a8ac51b55) (q (ReplayFast.packedGroup 6 0x1fa43bb86fb0fce1b94721802300121a8c0028e811c0e38ac875818b1d06031405990af1cfe01041c7807d080e0fcc20d8e8508a2126429b851f1d0d02ce04c80bd0dfa1fa43bb8581229e082c00a8291080e0a5420d83330c52114a002c613050e023c03281d31b4e02f438087c10f2e1bfc3eb8715004600147108d9b0ecd00163098287011e01940e98da7017a1bec3f387451c86008c35186a11182026428e86c7019a160400280b3157632c42fe8333052a0f8c01a829095771a8c30486051d322f2a059c6fb0fce1d1435186570c961a846d58eb10d6632c42fe8aba800b390c0478065017a1bec3f386e51b463ae400290af00fa3a941f980b29183184c0e98e430046002435186a105ae38fc6d28e2f07f601cc5f18df10d66230406880eb070e49846dc46c7813202f437d87e70e8a212c8a783090416343c148829505b9147604c851d1c85184e143808f00ca074c6d380bd0dfe1f5c39886fd0fd21cec38f86fb0fce1b9472183d50c261b1c1988e0724ae39f2363c64b0ca616ec011808f0d461a845e58bcd10fa064c5e4801101e218241418d5d169a0a5414d805f03b634f2309c64b03a6194c1ea85bb1b4e0a1c7218023011e019435186a10c26381c7158e7d01321644653914f1956082c2ff8291052a0cca309c02303a60a1c04780651b4e02f438087c10f2e1bfc3eb876b0c26388436387679b1e3862309c02303a6192c32983d50b760a1c04780651b4e02f437f87d70e621bec3f387451c8600243098099031603143b3862906660b9414a8d0f05220c24105824e8ecf192c32983d50b76008c35186a117ba16443b38ca897bb008c1ea808f00ca02f437e87e90eee1bec3f386e50d462d348538ec907223ab2309c3d50d461a8471f8cc30b222f241a98caa8a3b0a4c74a828e83a70a1c04780650d42074c3099259017a1bec3f386e50a3a3a0470382111a2a187485786331cfe46a4745451d811e019405e86fd0fd21cec38f8e4300461a8c3508331179a21f40c9801105060a5414d82970a3a019405e86ff0fae1cc437d87e70e8a1a848a58d1506a24782309c0090c26309c7154613850e074c7218023011e019432b864b057602f437d87e70e8a3a446d28dff0c2618a455dc2e50642343a309c08f00ca02f437e87e90eee008c35086230c3a031468a8453002a458a143c1b7035a2ac45ee41d383a649647218023011e019435180bd0dfa1fa438f873b050e381c198887d03260044141829505360a5c28ecabb1a310a1e37f87d70e621bec3f3874500ca1a848a591e9061216042c4861d0c5218cc1728d0f1d15074e1ea8e430046023c03286a30d42074c7078e2b036e02f430986fd07de0fa43f48e3d1c5a1c7c3bb8633214e0a1c311851d018a3ab6203841b08a53a5610582951d293a86166818a96970cc41868b4a9d3b1a8c8d54e99869a0b92059ced1093e0d6c6c24005811e019405e86fd0fd21ddc0118039000a000c01d84071d2a34f420d829501653a560478065017a1bfc3eb87310046452412783091a1d1ebe3e887ae9d23002461347678ece329a70ac3d50c96194c2dd86a30d4239147008e611cb21acc2c88caa8c27023c03280bd0dfe1f5c39886fd0fd21c7c37d87e70e8a1b9401186a11bfe38ac309807d0b020004001861d0326093c314834b05c932b67188d670722432c38d877107ad32a635186a1196632b43048ca89c1739147308df38d461a8419886b3179937c63518eb11c723b64875833123ba3b026e7c3911aa92f760db81b91d0d212e42580bc97870afc8a548bf8d46026493188be95831a8c35080090a6a008c3a390a7215a150c7488df31d5a0fcc4fa4aaf8ed21cfe3f48776882b026c20a461380ca02f437d87e70dca01f4001914e850f06dc011808f00260e440c983310a39008e0118bc300460024350873f050e0b445ee42878e7e48cc30982870d463a0472290eb1782255c8e98aae8e7f1cfc8bc873f0bf6184c14386a31d022b0487591d28e7f008c73e873f1b8339f435082d500122f761b886a3215a0e2239fc023050e1a8c35080090a6a184c29b808f00ea381c7408e451c162ac487584a9184e42b470e8dcf035a3a0c6b78e2b155e100c07982111b0e1c4438b87e70f821c8c39f81ed03120a22560cda7155f184c0118287011e019474084a9093235bc74280f3036a05648bd461380461a8c35080090a6a0a1c04780650c262abc73e8ac5088639147058ab1057a0fb40d68161017a1bec37f87e70fae1b943b5807b000a0f5a557c3d50d46008c35080090a6a0a1c047864b0caa0b4c3138d970b02167c894818d0a862abc25a91411c8a496474587551d05184e1438023011e01943098e7d08861b1c5ee876b0fae1bfc05e81ad030a2ac635186a11be1184e1ea86a300461a840048535050e383c309843b1b820fb45608e0b05aa2ac43114dc187aa383c309843b00461a8c35082870d4a385416a82cf1c8a3a0c715915b215a349c1578dc1034238a614d897c9c2b0f5487d4e0f8ca6192c35082b521cd184e1ea80230d461a840048535050e194c325861307da382c16a90e69c17150c742461387aa023c0328e0b017a1bec37f87e70fae1b943b5861307ad382e14380230d461a840d690fb05aa37c68568dc0955f060c35081ad155e370418c83749b2f48cc35186a10a6a) (ReplayFast.packedGroup 6 0x143518cd719fa307c1be8ba1173210042018b9506b610c46698cf1172612a41f28cf48e1b0a5490846d58d461a8429a85430a6e0e1c6c1800519c638946dc8e3506fa037c37e86d5174210042018b951b1210c47178e2d07ca2e4a37ec04f0cae192c0ed8329028a42a236ac1b7011e195c325818903de1ca43e08701017a100c6c68b8d09520ca22a2c069036e023c35282af0daa0cc41088e430a8a1bf4688829b01b229f4141840319451bf637483310a8a0df406f8cdb1742270c14d87bf0806342c029835b1a1a059485446e9800a335c13f8cce8dab06dc04786a31c4a34746dc81a101b20df4363c1ef13d2278439484031649184e38080bc8c17063416c45258816396228ec6a5055e147419885250a8a13b46e8827f1a6915163518b9914ee0df414d8d108a4b1a8c6dd8d211cb2068427689ca8a3b1a8c7128d1d1b7238e40d0837d09da278220bcd35081713b416c43ff89be02221f1c5e724810de60d089ae850f0c3407982c500d20844143432f8662182a16fd21701490a1e5c08254843738141868d6c83a7195c3258329000a1a8c66f8cd319da42d45a5418d89da39d20c5c7c10e1902ee1be81ea80ef01dc6c240099ca238942f38e60800b00240028d9481670c3409d40b18a8a12d2040d25912ae3892004c009230101de2f38d668047463437240058012001406980231cf202540c282d51b89008e00280dd01b6008c040807706f2382c72c40778046001406e808101b61a8c3508e7906f239147308e25012a396410d86b31c0238546588e4d016242bc6558e490b0e17f472e8cb30bbe315c652807707e60ebc4b08e5509b63242058c6a30d42001406e8e450102398406d83791cb21acc0118e79012a389410d8dbb01a6194c32585b30bb2115c2298c570a9a10c472a83f31c91020600280dd004639141438009000a03740588e450662008c35180d31cf2025443d80d105a6074a002c081030a020400280090d4217ec16a837106ea189c3118377061218a4059818d04be02ec6e0818b065e0b7c70c432f80ca1ce20c5ce51087a3962059c2d50bf60024613818d1c6210f46e08e388103001401186a30d4202cc040924f0326062c1988bcb179a183c76c90ad070e37641be8b9883170014040924f0d46474c73e8e8721d6110c560408181660014004808100e22f04169818d03163a0421d8e8283171a843118009031a008c35183310f2a2f2c43e83ff01a2112c5df40818166001405c80bb00ca01d435186a101020cbc8e38e071d0e3a0455890ad095212646b78d7d01e6361c38887170fce1f04372873300f247a4020858103150cbe01182d983a60a1e1c181da83a7195c32583208103074c05980050046002435186a1087611040408e871d0614d4558915b214e150c6938a89034227d2040c005088210ec0118331050e0b64040428784f21a8c3528ec122b60abc69a829b14ed074e002800903a60b4c8a2818d087639420e9ce450166001401186a30cae192c35081d31c9a3a7421e8e59215a12a41c3832903b7343c5ae41d3800a10ec2208e5105b23962059c00500461a8c32b864b0d4202cc92781931cfa110c21f8daf0132086c0e990ad15820e1c8b090eb09520ca4741837d16b9074e35191d88327475c73040b3800a00246138e2b016636941fd843d0a4a38e2059c441082e287471c40b1984e3892002c005030a001400486a105aa0dd4313825f0d42001416a80091c8602c415b80b30c4618a41b883770bf6023c0328dc11c3206e443540b39c8602c415b80090d42001416a837506120dc41bb806522961cb43f3874505ca18a431140b180121a8400282d506ea0c241a48065227206347508e3d01620cbc18c8d971c5e0fbc65640b19c86002400282d51d4244e435086270b0206347188375061217ec047818300ca194c3258dff1b8216dc70e884b157e46fa002ce430046023c03286a3050e00149198957017a1bf43f4871f0e761ddc05981d307c6064c73e8e8121d63a0c45f85e71aaa102c00a841b050a0a5414d8d2701ca02c20c9c957050e023c3518331179621f40c9801101e203cc141829505360a5c61081db1bd237cc2f38df109523aa21f1c1d301660a1c04780651c8600149198957017a1bf43f487770df61f9c37880230d460f8c73e8dcf1d06026c8ad86e91a4d0f8e0e980b3050e023c0328e43000a48cc4ab80bd0dfe1f5c3b586fd0fd21cec38f80230d461a841988bcb179a21f40c98013002203c4141829505360a5c0ed860907bd076e6ae8d3d1bfa01740ed41d39bbe0012059c287011e019472180052466255c05e86fd0fd21cec38f86a105a602cc0e98627178216042cf8e81184a3a2a0e9c2d300e2008c04780090d461a84198887d03260044141829b031a189c06887950b02167c0728d3917821d5469640b385a648cc3508627178216042cf8e2f184a38f2002c2871c86008c04780650d46074c6d380bd0df61bf437f87e70fd21f5c37287450e3e1cec3bb87310c2600140598e811c0e39f48758e8323d235542c0838f031742bc73f40b38046369c143808f0d460cc45e5819300220a0c14d8c2101661b5471040b3850e023c01183310326000407686a310f61a845e6800900ca452c8f4807906122aec0a6814b1bf100163098287011e01940e98da7017a1c043e087970dfa))))) (q (q (q (ReplayFast.packedGroup 6 0x2048dc86a51c4a38fc6dc843f01be0df413482650c6e38f4315889111250a0e14385e71a89074e0048387032606dc919808123721a8435282d31782188c313862903a60a0c198825f04ca076c15682d905c634fc143c287065e36ec06c8d10865f037c06b8d2085c710ec2018d9e85b301ac7354287817a1bec3f386f1050e36ec6f18d210342011414f80a0850f1efc19942839c4a36e46c68e2f01be01ac91f41d38d420b4c31186290c4e03a45e081b7070e48cc04091b900e2147404e809501a2097c0ed84ed1d1a3744758925306fa037c035870d2385064e91980050d461a846718ce719ae1ba4198828706fa0b4c5e08ba11732188c67a84010c662e54682843117260f9c6784009801236520c6c055215100260048e6481130b3c31340098d461a8400490ad011102ce19883e28113182c7374009831a360c0db808f0cae192c35083870112031c06780091c2239447648dcd00d20df406f81931d82073c1948d7b241a0c345a38b690662183c2ff8e3124ce470a004c089019e031c1c3818d0166073c004828f1b7e0a5432b864b0652076c6c181b7011e1a840e9837d01be483420182d90506359403391c30bfe0cac5d342d99c420a0e034914883a7195c32583291c02490c1bd82e28013195c3258329070e360c00481d31b6a36e46ec8d61061a0cba0e9c1db036e023c1be80df241a100c03b8067017a1c043e0875703a6179c1ac8dfe83a706dc7108e3f061a4852004c009246a4902059c2830a4902261c3818d1b0606dc04780050d461a840598cf91c2239447648dcd00d20df406f81931d82074c29a80890e521f04380874b017a2a3c92641d39ca2373406f808f0d461a8469781a113de27a429a860f0a6e460a0c9cec90d461a843598c0d174e06244f740b3870e06340e9819305060b640598dbe86b30c34171c32b168d02ce6c181b7011e001435186a106fa037c0598e2119be1b3c29a80890e521f0438080bd00ce47c42548d648167037c1be81b7011e1a8c3508069016610fc05e86fb0fce1c8c17180890a690b8e0db808f01be01a421f80bd0dfe1f5c3b5800506b6334c25491e319e902ce03480df06fa06dc04780050d461a84684853501121c9c39487d70f821c5438080bd087621c407980b2811314dc070804f00da07c40a6808885b3145c6c181b7011e1a8c35085350a6e0b646da8dd922c2344403480d9017a0d6c37f8d610fae12a43b591e31b910b660db808f06fa037c1718d19034220b416c42e3836e023c03482d9034234f421f835b017a343437f858d0fae0e445ed42d98d461b1a141c387031a0a0c17182d90e2203840278359036e023c06f80691b0610fc05e86fb0fce1d14391837d00da02240a681f1249a14dc314845686b3102c76c42e3800a1a8c3508d0919ae42d4680837d0d663032141c38705060b662058dd085070df42058d3503420cac4e141939b0606dc00286a30d42339c7008dbb03263984034840b1cb20a0c02780e10a6a0b641718359095235a492180f324010d6632586551c9a12d42c891e723e60942171c0990416083414882a71bc509460348250850701a40db808f1a42035c05e86ff0fae1dac1ad91e51ad109fe04c86a523220a3a0e9c387031a0b5c141828700da09fc04a81d284ff06341c382830d4a0abc171827f0c160e1c6c186a30d4214d429b854485c71a941578db91a3a0df40d0897b05130ce44e14287800a34246718cd70bce0cc46bf42839b06195c32586a10012380471292351cc222045f08ba10d660d4417191fb1cb21fa4194872f09523494726418d831a02641678293042a1a84313862304a7176413741d381c203420c6c1b70d42063406786270b02074c7088e3104a607041438d7a84a738c410880691ca237341be80df24bd074e350818d019e189c3258655050607040e2828904a62ab40e94253838216046c18dff1ace01a4079830d06b2094a144c6d5082e1bf2141c6a1031a033c31186290c4e160406180cb1b0606dc04786570c960e1c30581cf0652076c144837906621c0c0278089029a1c5c1418db5117a35941be924d00ce2e843a6840322a50a0e198808f00d208448f487310fae1cf438682828e2f360c0db8e011ad2490c03491e922de4892381c00519be339c66b8cd306fa0c345a34379839e1c5a144c3870cae192c0c686a1019e189c30581cf0652076c2c08d83036e023c35282af0e2e0cc41bc828904ff36d413f8d18851301a48f4821100d21cd439887990fae1c0c39e82890506100c14d8d5f01790de632b864b065238046dd924306f2348238bcd831c4a37fc6dc8d6700d20df406f830d24b91ba635282af000a338c3748ce68e23102c70c418d831a39ba379c0e707ff01b404442d980da0ffa0f7ce311ca21a94379418d83de0b6435186a1215a063220bc3311b0606dc04786a30d4a0abc20b829b01b229dc4228a7d09da100c70c80bd04221d0237ec6a30d4242b429246d5881638e20f7cd83036e023c00286a30d420e1c36a8cdf1bfe38046da806d01d20cc41be80df10de2e845cc840309da02f470c86fb0a6a1f9c29b872303de07c40cf81a1029a352468c805701111b561c38d83036e023c35186a100d2182c29a85370a8a1b5419882111c861c4437e8dbf00d21a841be80df174210042018b95088e219c30e47118a86) (ReplayFast.packedGroup 6 0x17c43574a1d83a2100a4f0c127025e03e41804961871a0f5a4abc1cd00de100a46bc1ed014623062c58724917f1e5c1e8431d863a0c5432f48bd8e161bd2449c87b08ad0b2e06f81a500860b2a448c51309190b2e14d82ca911f1b94440d1b10fa91b3609a90db0d9909fe43d80e304fd21ee31a86ae90e30394437c43301591ece3d986e490d700d41e748678cc21aba425c73d230d211616a86248fdf11cc08942a985521aba3f5c5130d5d1fa686a82488fcf014c1ff47df8d021afa3ebc0f502951f560da80f302691f4e10d80ac8f9f0adc46b82848f9b00c407f830304911f0e2b983d08f831e2c27847bf81e606b437a86f723921c3409981eb06120ddc1b547bb8f7a01e23dac393079d1ece8d887588f63039421880ae8f5715cc3d4c39307a10b2e05082cb05091e8e8e481348f4303ac100479ba2d601e23ccc51104091e5e1cc83970cbd1bfe03c916b0dfd1e561b5836d05aa1e26340852b0d7d1e1e06c804505461df2399c0eb08a104ee39990db027509fe22b827f08a51e163448328864f1a24190431f863e1944193477fa3e60f623bec08d23990b7e04682de8eef01a48a7477580e643623b9c05107fd1dae03592068ecf06bc8d744b1896212ca3afc2bb24991d6e0498d5485b306bc16c4759835e361a3abc08d1b211d5615f8aaa80fb019403e407980ca01e203fc06500fd01ee032807a831f023c0c7424f80d2093a052c08d01490a1604882848323023c0c843db80d60f6a1ecc06b07b1028604680a08813024c20443d780d60f5a1efc06b07bd0f7603583dc84ab01a412a413b80ce04ea09ac067026904de03381368273019c09c413380ce04ca203c093080d028e04680a2881b024c20647538fbe1f4a3a8c7df0f611d363ef87508e8f1f7c3d447418fd61dfa364c7d70d911c2e3eb870a8e7b1f9c89f473b8fce1dd239cc7a30f411cd63d187848e631f343dd472d8f9a1eca395c7cd0ee51ca63e687aa8da71fbc369471f8fde1ed238ec75b0f351c5e3ad87888e2b1e643e147118f821e1a386c7c10e510de63f483788e071fa43af46d78fd21caa31fc7d50c7d1b4e3e7863e802f1b5c00b46d18da6005a366c6d1002d1b26366801686f31b2400b435581b601941bc41b7866206dc16083548e0301a45e146ff81e6019c8ce4359835a0d6210fc67b043d1bf6350875285170264145469d8cc21a7237dc05d21dd1ba607484568db303ac86040af812a02ba2bcc6630af10c1633383048827026c209426380e2098a149c09905250a3604c828c851f0264147429181320a42362c6a10d891b0635086c08d7f1a8435f46c38d421b0a246c6650919140635185008a071a8c28145058d46141227fc6a309fd052e037814a815b025405640ab812a02aa2bbc6630aed15fe331857e8af7198c2bd457d8cc615f2249c6650925123e332848e8917199424544918cca1242181c66706050c1e33383068d33198434c4197812e065a0cac0970329066e04b819a8a0f1a8c28346978cf21a5a36ac05521991b3e038908a8d8f001468046b3800a33f2307c00519f1182e0028cf48b1b00146734545800a338a292c00519bd14760028cd2882f0014668440b800a3352202c0051a09100e16a80d087c717d4357437b82c207b21bcd23100f10d6e0e0806f02c645ca1acc08f01e2067c0c7432f8862114a171c0dd0db109fe21a90ba843717e415641ef8576037c1be82dc83b7013c0369134833b153422b418381d6115a05ec53508d21412059c7990eb102063ad877c80ef1f9c38e40099cde00248d38e650012064c04981830cae192c0ce832324360e0c0ed8403016648cc132808100ee02047218dbf0376019c06f837d236a452203bc093033a35846b4835906fa01da059c0090306195c325819d0646486c1c181db0806064c04980970166086c6c1827f2302033c06181ab05c6390c0f78dbf231e037c1be9149017a2d1c37f827d0fae352c38a82d883df07bc00442e3833a35846b480df24550a1e04680d905460114050427f870e067405986570c960ca417180930306486c6c181db0806101420083592302033c061827f1b6a36c41868d7323d61cd43cc86d31a8203bc143427f8376360c0ce80b304fe46241ad80df06fa1c348a4427f865e09fc1bc837d0f7e45221bccd211bc6389414f804505bd0d6e0598e011a9e378c921820d22e20b621acc19d1ac235a46b181b101be0df48a48295052e46cc6b342e3800a33b467391a705760b8a03bd23300d6223c6bb8bc100ed0b8e049819d000a339c60f8cd319ae019c0dd918919a203bc0a791810396340421e917a85b303bc0a78132850f012400b4283806600741e841ef8c9607bc0ce865501ee44b40e583ff02e612ca0f7c0970d46489a059c06700d23592004cd951cca02cc00492330d461a8435281ef032609941568e6f215a0cc43518e431cea13b453b82971bcd07be6ef800883a707040684193800a33aa059ce65070e00249198005016633e46e681ef24660b62059c387001248cc352819303a603a4143828304d2099431b82ad08a6484491986a70d4a0b8c21c80b304be42ba141c009246602041c3819303a60a1c3a3828305b303a43528265055a4842141c331036e48cc8dc86530c9609a413285b105b20a0c171c6a5055e39846ec87bf19b50a1e0db83872466)) (q (ReplayFast.packedGroup 6 0x3c8241ac5091069207619d881c90cb08ec155469b812a026434d485d8a1e135c685485b86a60dba429c5550ad120d604d80970a52140a411c65b0609202622d847685d7026c04b850b05d5200e41188351006043c40448358216042442d48239002208c0868834905f155413e84010bd90bae23185048117031c04582eb0056052c102833b108120960c48fea8d3717cc1574385870a21b41a68868870b0d2c1a9889485d70bac04583850d5a025404c8339055e2072188c3110d361a3a3fdc09b012e11a429885068fcb08dc15843858676022a1a7c34f0ff50bae01580c702960e1424d84a102ce12ec045813105d620bc41287e506920d4c3618842905f022c01580c702960e140b3882f02d62172175c2e705da0bac1818852905f22c441747e58cde1f9241bc1fb1bf90d3e1a78f6f03463cd2417c08b067620da1c2c08b105e031c015808b029604c41c281fb0a9e37f428b8d49067619bc176884306a6445c42bd1010fe51fee3fd8fe0870b0e1404581311a160cec412883b106a12fc432834910ad219633782ed0fc921760c48095012e3f7c79681a51ec11f9618886910d371a6c3f24385818e00ac458808b029603241ad838506ea37f442e8dff020e219443e833b107521f625f833b106921966a4833b106a116c6da485d906e0cdc42e812110ca21f26fec52b0a9d0e161ad83851bf937fe090833b066e208a6fec82f0115352619d8824905f0cec19a882e9177146427948b18136025c442c4690a0921ce01d807b245a1d5a432c8b1097e22ea42bc099012e3fc4823833120a9022e41588650056031c0a5813101160814442866f10e612ec0b3816b0d221f643a788571a920c4242bc2e705d20c0c42b4873811621cc1c4487d812a025c7f88f4b0342401a439c0c70056052c0458205110a025404b81fb06b621fc6fe84c910ed1fee7b181a51e5d0d3e0cf81a11e45022e01580c70296022c44282058cf6138488241878a3221f2045c87310ca00ac063814b01920dac04d8095012e08146ff808b030e11a428383510a62221a102c87310ca031c064836b017e025404b835b040a2d2c44383511fd63d0c0d18f8c811702546ff81870696022c43e41879e8606847ff408b9bfe061c3fd809b012a022c1a78351110e2d2c43f81e51e6640140d184ed1eda40240b2816709523b9c803900301aa13241c8843b231537fe04b8fdf1fd607941a5835110fe2d2c4434dfd9f2a3fc40d18f4a815f016c0574df9828a118484c848a9be70884111865e881b10ec1c883df155e10326f8c43f072237a62c883de9bc7104c20c850d1a9d377e049843d0e79376608e83069ba307240ca4dcf8ce21ada6e6c1c301a137262e785cb18dd371619f8c1a9b8317142e485c118cd1fb63f687d89b7f42843474dab80de36aa6ddc66f0d19334666885ea9b731b743f04db5a12236c63ed878308ed36be26a87170ddd36ae03984b68f9f179c3e74da789da101a6d2c05d0255368e2f384089b3f1eec37a4d9ba45a02823f7c04b0fdd365e04c82cd01a1365606e80789b230fcc6c7c47309a11c261f9847300f61c240894d8d80ce45ea6c4c0ef034606d43d18721031d361e03080369b0b157c343865e9b0717e405382ae850b0adc107829705090f66221858507b135fe8e582e09afb14ec3ce879f0f061f7423e847707ce18ec3464d7b89ae0f326bbc353223d35ce84986b49adf2ba41a18a829adb139c34f4d6983f60e226b3cd67066a0cec19c823712f5359e6b389c3067e08dc4bc4d6786820d1c11b8a70972f27241a08b969acb154c2b44d638a7a1fde39c87f69ac308dc1804d5f82420c0a6aec50f0d5d3556287848a9a9f11a4280412f81ee0652094c12f003a04a26a5c5ff0d6d34063c68d009a930d241c24d458736434a6a0c56707a71d1c3dc43cb879600841e94d3d81ca02ba69cc395079934d632d857c9a5f19ec8824d2d8a3214f2693c50b08c61232692c7830f4e159c31e84749a43198c3574d1d88c6124268cc1451a2b1a2425c4d118d120c8a687c461091d343611f8306872f19642bc857700c20e5c1e64d0b88c21232684c689028a0c8a682c6670d5d34063ce853a99fb1a240a284db096533e62ae803699eb0b341b843e38cc60f8a678c1e90a7d33b62ae855b006d33ae0ea853e99cf118c27f4ce38c32034266fc2d50c41336e34086c299af109c3574cd5842a0a32210c093011a1082669c0930122330a668c7dd0f71333e22680d0998715542f644f788b613da659c2cd238932c6034876f23ee45648fe800d04a132b6049843f0e7932ae04a80e301a132a628685048f5f1ebc2cb4ca780b602b2555c0eb155532961ec8ca3804601f2648c1c510a1315e8d886f0984f06940504c2580820fa41ec802300f5308602780ac97c711a427f4be1838e2f7607e819497b7028446081ec979b04040ca4bcb83760c340994bc988d2142429384fe9787052c24d8180978303dc0df81948f9f0a5c10787ce977f15243574ba7807606840514b998b4a16ac32f4b8d8ac6197a5c0c5130cca1aba5b4c39f073a197a380c30d01de1c048b7813296bb11842454b4d85de0c025a5c6810a561b0a592c07b158348b40514abf839e052a55dd1b1230d074e03781d29563035401d8078955b0b0c8fe4aab8a8e0812547c1d106d52a2621986ae94ef) (q (ReplayFast.packedGroup 6 0x3d7c7d084df0a9a35ec3e18f751d7a108c7be80db1bb61fe45e48fad007e083437390cb07223dac07983789e4f2174293806d00de00a400c85430a8e3e7c7ae8f7302f20f340aa843121963c9c7b48ed183421ffa6bec06d1dbd2a264628ea51185218636987d8907f01b429b8a891dbe14dc544807300da3bf474e883f10c123662428ed090c33a7454480c100e201b477888d908ae3c1474c88611e0d2366060806d1512115c78080711de23a74014801907ce162477d848707a23a9446c8d7d1169203e40b869122321a4c33488130b7a173c4074f9d8ab215e27c5c6590c9a12d27c0c0250032049a430c5910bb23e0241fc4c9097a132c45b8817024221841a2883e9ec7176422b4f438d0a3d8a768c665217a3b42758c0c100e6421422b8eb10d0a3d0a7c3c4511d8a3ab27c0cf5911b116e61c8843b01961604758853509d6439c1ef45b58b7219342da4f658a26342a7acd0f90d253b5601480190cca198c1e88d568667030422884571d3244f47d28f8b01ba0ccc7ee8f9c866701c47c08591058e110c0378f590182114420d84570c5203340658063004a009c04983910ef6179c7c3828d052a0ccc76a81b522563d927eec42510f53e660d78fdc951342f4060807315123e446a8845708a20fa41f78f8f1f3244f6216887a95132a2489e8171196144f685e80c100e644f4738906507d211447628ead20b544f603990bd1d3a032c06084c907da12f41f99067116e415c2288423085a43145e080bca27744ec1fb83ed20d144ee83283ef20e132c685e8e9d00e613a424386651d8244a2544ce9d00de2a240a684cb1d520fa465884e92273121c7e5913582aa4002658cfcf02aa401a544ce9d018201cc038806f00da2a240bf8817099241947e79031200e0fa41f781af08ae114406d905b20e218cc211907320a241b42218591072232c41ef4a89a17a3a740608073151213a43328487090a224c894d12907ea0fa48345129a0ae0fbc82f511f883601cc038806f00c60fa4020902d1f9a400c82782c701b606bc03c86e50dce1bb4656858b2382418c172842903ca028c7a34a8989b63f8c1f783e9217a03042288ec51512447a3e1c02900321f0a88fc0c108ae0fbc1f4807100da00a400c911f07a2177c13a511f80e201bc031902b20be3f2c8008e9901b606bc830904d00f2110c16385910f7a47f4007ccb1001e0f7a544c03b007e447c7338a891e89447e014801907a210c47a785731e713f8e85e80c100e601bc7e6900308a2036c7f18fef01e61d6486d86eb00f200ec0208f470862415a7f1d0cb0182114422b807300e239a4036850d1e6f21ec13a4d9f9b3e028a45ec1a511793cc67988fe303463cda798c1a5033e3cc288bc5df079d441e28690ca9d4b174c3428ea4a20319ac35a4e91841a3a42877c029003217c42f783ce9d6319fc75850e7955e101a872c391080d43660da917ca197032c012912aa18b1a047b150c18a161aba85ec0cb00da1a8435185350d8d22f605188bd022532962f88412802b0ae477b4003802a000c65250b58cee1a6284cc5ef0aed422e2a985669fe314346824f2f80de01b47974feb866e21d27f0c10d08f930961c68c249f1b19ec7b14f1d80e601b478e85911e213dbe8ea82e09e87032c039806f1e8614d27b1c07300de118425a4f4388d212d2791cf2300de01b40abcf0102ae3b8a797ced91e5e3b7c037806d1e6b053c7714f2f80de3b64791c06d1dcd3b6676c815502b63d5a76ccf6d02a23efa09dc13b04a93b5635180c108a23b148834ed19d8a1aba766c4850d5d3b260aa90089d8b030422b85f108a13b06060845708a243cc43d4e9d8cf63a7275ec15102aa3dd275cc67b0d313ad633e86988fd717c43f54eb180e601c430a85b89d5b10b4357480f9d4a203a754c07300de01b47e68efd02aa400a69ac5f7048a34d41804e9d8d32030474e4ea580e601c4750c5590b6d3a762f184569d3303046ff4e958d122da2658c2b919613a4615c87768ed71dac1284e8d871a0f941eb4e8b841a3a1e16382509d0b0084014802f006a42342474e83872a1042740c0f10346064273fc6830d8139f615e80d923f913ee27d912a8ef7102430887150ef539e602f83ce96ab19bc2958e79211e38fc5aa4e79969619bc19d89bf06c2423a73ac66721892256295878916961a8426b885d1bfa22541ad831508c21994257848b215e169432f4e6f8e621e42735ce6b1cde23c40868a189cdf042408789529cd724444d1810b1641398622383ce9cbb1f6c3d385669cb3185472ac67f0d7d3946336868c9c9b1184724c6890cbd39161d78e438aaa159a71fc68306c21b0a71ec46909fe351425c4e39875a173c2b34e358386365a718c66b0d1938be1d78d249c5b1f1c3184d398af215dc0308d389c571a242574d418aaa35042f44e2585e6046c1824e218bfa155c2f44e1d820e0c1a70cd0611e0e0fa48354e159de240ac1f4902c9c23408c81785e7206d1f263a387c890c7218c40e4e0f812a02642fb82450561218e04a8099108f08dc155482b846e0c1a40ec81d108e0d1c41546fd8cfe1bf2420c863021e2102705c2a31e7d381e33d910e9c0302fc22b46798cf21a626ffc63308ad36d626e8d2e903b0ce440e4d4983f605ea44ac4610a561a04259487d8e6a11d2436c5ef0d5d21a67b68f610342) (ReplayFast.packedGroup 6 0x3a96048821106f137e606b80a29ae7010c0d1811291b31c2c39048138052006428788129167144453b4705834a235a363c04301ae22f222ec5770cb21242199c7c309d1003e22e80c108ae003c46c833300e601c4037806d00c600640c98ce91dfa3bc47718efb0882230c0de838d1d32386477b859107be1dc43638edd10e221ea363c08d05720364382445d88ba003c363806d0a9a3b9a22ec45d0a6e003c46c86c7066601cc03681b3032633a477e8efb0882230c1c685490b7222cc3fe8edc916701b4031808d01ae005438245b980da01cc77e8441019a1dc438e83df0a4616042c886b10b723c1a3fec6af018210d445984528b7318cc312445d801e01c40368ef0801f01cc038800f205a003c00286c700e616e422e85491cd21aba22ec45d001e001446c86c700e644a47c88e69200605c4760445d8182115c314845108ba010400788d9066601cc03181d501b606cc8948ea91d3201e4835911f0dca111416387fd0e7916e622e8041001e23643638333019a0304039806f00c6009c8948fcd0c6a16e423c81bd08a6418c75490030bf2024c21e80db051a411415f91ac902f135c09348078546029223cc54d1d89117603988d920ae003e46c86c700de0fa4007845d1ae63f2a22ec00f07d223640a6800500e601bc73391291f963b0489a400f87de0fa4199844111b21b1c039807100da018c6fc81bd225240ac22e8e991c3241342c880dd001e000222ec44109be06f425d853709ba135c40b88070d261f6c3c1847908ba116c09a851f0e3a1c6a6fcc06f1f9535ce0aa854d200134f6382871d0a3d33fe106824e91b320fc46c88cd00da064c3574cb189da3d8246cc6c700520064241842d0799231e32e86510971217e40c8efd07e6415a40cc3ed07ca3bea363c3330a2e36aa000c0dd05721cf46c686e5000201e22c9c07300da182c357454187d60fc47844417882e41ec1fb907e882f0fcc1fa908687c70fa41f783ed21050cce199841707c61b1c2c983e907da150442f800511b2416a2a0c8190a8242023bbc2110eed217e41f8e968b270f8c0399065082e0ccc1f186c70b26151c039806f00da0fcc89d905702fe3e0446384470786217a46cc6af119b030421790ef08a5232e3448df8907310bc3574593800a030403990851d5e0fcc1fb907d211220e42c948c98fda488a40cc02900321224409c51107991b1e199841707c61b1c039807100de01b42a38efd1de23c040bf8f2307d614ac6da8819102e19ac91184c30fb2201c8498f430d6a164440948c78182114c00c8029222d231678a83e51e1d22ce00c8d3d0be61aba2c6c06d0b19217e7a18f8d0bc920fe01480190cca198c1e846c780e601b478c8f1307ca3c34363883980520064216848907991b1e03680731e263c641f28f0d07d63c7c3638cff0182164e43d86af085e114a1f1c41700da0f8c2a18f0287c7105c2c983e28b73030431a842708a5164e1f480730a86419a1f1c4170a86152426b905d000a00a400c83d107c60f3220bc333107e01bc74e88cb10be105c25d8593118a1724336868d0fb61e0c41c83e90b7213a44068cb1227116e625d84db0b7120e641f8593118a3a7446585c900da3c1441f8593118a217c038806d1de2164474c8f068b7311f44594593882e0ccc41f85930b723a7441c48c39e0a0f9c77d4839919601b44648f048b73030403980290032164c894848708ae3a941e8459381823d8a20bc85f107e105c41c83ef07da16e40388593207a431474c88cd207e18244634839882e20fc74e88cb00da230c7a188c50b9220e478d48c3882e217c41f807100da16f441c8ef30b2616e67a188c48b273a7446585930b221a3486287d91ae6233220bc85f107e3a7446580c100e201b445984c3082e3bcc2dc8f0b07ce0ebc78d88c311b2115a2dcc83f1d3a232c45984c300da105c78c885f005200641e883cd083601c40368ef30182115c2118f170b72236674c85d31e3a23122dcc07100da3bcc78d85b90b12231220bc83f1d3a232c45984c310be0fa41f788b3082e1a4a42fc83f1d3a232c19980c100e601b442f88d91166130c7588f1120f60fd41d790871daa230a758ce9d00e601b475848d9866623647684ed58bbe115a464c5c90b9e174446288c31d4a2322768c85f018211446bec51316b9217e41f8e9d11960ccc039806d0052006442f88b307a2130c6be8eb1a1923bf47548fe29afb030474e8457119601cc2ef90871d621724462485f907e0ccc74e88cb151210b40608457217a01cc33284870786230c2e7883910f6421a41cc83f1d3a232c19984cf101a048441c834510bd2a260608450882f1f6c3c1847c866701b403983331dc23ea420b85431f4e0fcc7cd806d00e63b840378f5b0a863e9c0ac854702f23dc4014801910ba149c1e690cb08623d9c7688f24882f20fc19984170b7a01b40398ee101823a74465845708a2177c2ec88c3118a2a2425d83f309863e6c459842d1a152a2674e88cb0cda1a343f0872b07f20e9c1d788b30f87144c2308490882f01b40398ee11f5203047d583f71f4e150c74e88cb08ae17242e78a88866701b420b80c11afa0fa41f783ed1daa0ccc7d88fa31f66150c7c343339afa0fa43e18ed500da105c19947c39afa0fa41f687c29d7b17541e847c380e201bc0318029003221747938faf1f06)))) (q (q (ReplayFast.packedGroup 6 0x3a9e34084690a6212ba752c5311a9d3a6619b833512113a1e02e812c972f2e5c19a833b13bd397683790750bce412270cc10f1216130c48c4e0d91d623a426188f89bd3143c2464cbb8b9a171c2e88cba98e7370463985fd18f1370630285ff18d936ae5828c3f021e27e26cdc68909520c926cac5bf0b9a172c638483398d2370463144fb807620ca201c10309f5038603680e1080535d68b78138979705b40ed4bbf81c23082466c05101ea059409348c388c6140245ec1cb025d21862b08036907f1674869483381aa366c03c481989fa14d2409c03d1b291ffe0e683728ffb084c13147f980aa0ffa3d9c66d0aa63974347470590c21a3a371c5911d0d184e0d287fe8b73144c24845938a22438a23cc45b08e90b8e3ce853e85b31b8c35a424d80861c12099c4fd2255018e32386410971003e0d7800e803310cc43d4015857a1cf2007c0df1b190006007806d002a0064000815102a63c02000c019000201bc0368ee307da3f3a00cc00f020e0054797806d0326000403780631dc635ac1f480191f95018e007801502a2018c0368ce9001e041c00a8f2f029a064c00088c30a9a3b02031c06d002a003c0a88193020e3cbc6748019818211e42a68ead08a10056036806f05b23b8c0388ef10002003c08380191032230c77d8f01071a04cc38d90db0ee209340bb8ee70ff206bc00a85370a8616e4781401580da01bc77181af0002230c0388ef100e6018c74c80151c323bdc22180df0c250936000806d1df60e3440c8f01118601c477880730a9a3a6470c84431bd104ce03682d90002006440c8f01018209342a68451000201b400c82d911862064780824d0a9a030422b8ce903260b8c76e8fdd02650b8e219827e849b01b416c800f00de3b8c0778ee7035e04d2099c00100da0b6477f843b0126106c00780191df6012c1c688191e02230c0378ee301de01c47788ce9032603040318133049a3b9c2a68457002a164c77b8ee501b206d491c401980da0b640388ce90326030400c842d05c63cdc22b424d80e201b477880cd00c6009c2c58ea51dea0a3414a80a501b23bda099c043011a03bc0d78df901ae1bd437891c90d921cf4126813285c7006420d800f00da0b640c98ce905c63b74021806f1dc603bc3cc8ee7035e37e43d186f48f3315343fe4019801e041c06080290032114442e83cc85c72334060843108a2204c35742d98002030403983ef05b2035406d82e3225244ec7a7900b0862153422842e385b2036c06e80d500020fa40368193209a3d044198ffc85b3003c01e807900020fbc007803d019a0304039807100de018c01386e70b160b8c894913b206a3f4c16c854d01de114420d8423086241bc7a78391014a3a9414a828d20910b8e17182d9107e01b40c980c10f321534228913d08ad1e660368193001e041c0378bca85b31b948d886e7001e00f400083ed020e01c4037806d00c605dc3fc87b3200e3f3c81888bd05b206bc077906d08760e443cc480f835e203607781348f331e641bc47b380da003c083806f02ee20fc373858b000200f41f680c1119a2efc228880d083610c46ba87b30a2e3a7487c880e9aeb3efc6fc8f28977f01b40c98bbe8f67003c37291b101de1ecc80488db837a04d23d9c00f01de1eca3ccc24d0e790b8e37291b100020fa41f6800f00de416c7e580ef05c615343ac900085c700041f4807120561bb48e086e523320334060807300da009c22b8e990c5238648268591057a0b8446d8295051a410a000c00f018201cc038806f00da182c75480011cd240b47e681511aea36ac894854d08a2115c74c862920d6413c15e80dd05c61bb48e082e506ee1e6443d4dab9aea3aa4007806f00e63f340a88001007a032c06080250a9a114420d84311e8e035403c86e70b16028c0d181951fdd35d6754800f00de01cc734800100da182c083913b179705f43fe8ec0917b00a400c883d8846429c69383cc906720fc060801910de09fa3ffc2a301411ff62a38daa8f33032c06087988f7f0fd4747400180e6000480147bb83b20b72000c001035e01bc03981b31fb206b47dc8ea9001e056c03681070f76150c3fe81790ffd1eee03780731aea056c06d803d00da182c060845108ae106c2c98fdb07ea3f5403c84310dce3cac2c58df88b27441c43d40019d52003c0ad80db007a032c0608073004a3ac42288ec508ae106c7068001117a164c289850d085a44ac79888330f7e0fd41d7883d0f761bd46fc85df1ea91eee0ad80db007a1eea3dfc0cd019601cc0378f531faa3fd46fc80ef0f7e1bd483b91c9179522f6039806f0cc620fc6ba8e8f1a5603bc0d288bd075e20f2000c0c108ae3b14228815b00e601bc0318431085210cc2c98d751d1e3a9c1fa80931d6618cc7258eb7087e0002706c0c108ae1144754807300da182c00780711c1a3b4479e8431086640e443d83f520753b46037807300e23f1c07780c108a2106c01e8df90dea47243ac4eb19d52003c0ad80db007a3ac43dd87269d6314dc754800f02b6036c0f687fd80e6003c75487fd034a3d1a3fec19f00e601b430580cb0182009400c80ad0a2210c4758912b1da23a3c3fe4ed18182006405684290a2201cc036860b07e63b443238eab0a8613fa768c0c1003202b428887fc9d6301cc036860b1b3a1ff2754c07300da3bf26fcc1a51bf1) (q (ReplayFast.packedGroup 6 0x445e73785e895d7445c8bb8aeaa22f0cf488b515d876245728dec535096546ee02b812aa12f425c34844cb8996311a8dcc3fb1c4146d62fd851721dd115607584549a03340427851b3847e15ea8d7c46b0cbd46ae8b28768a35317fc7ed51a78ca21a628a5c4011c4136e68a58db91f8d096612c85b6a34315642bd507b8bde41ea8cfc5ef0afd46761d58478a32317fc316518f803e00d41e6518b80aa09c245dc45b117546262ef82410afd461e1df857c898313044a3514f897e130c263894099a333443474af9a29e2be2260c4c1098a317a64bcc97099231225c1cb83097a2dda8c1c2e90cde0c3a613c35b21612ffe8c18bfe966319b45a04b0396062c3459884bd16512c0e5818c2709922bfa581cb0309862c7a8c1c4c917d12de65bc84c316e1251e4b48947097a256a5c5c66b0cde19b45c551818aba08c42be517f8ba22c1a8b3c4190871044e089916703d921b6331886ca0fb17bc83e517d872a104a8bdc68704be15642ea85b2a2f31164245514b8c0a171431646798bb619e234ec5db0d39269e4d385cb0ba231924d3ccbf0b9e31d23b7c76f134d298e2fd8636934f298c4d34af9a2962be289cc6870ac2197a530d13914c145de1a18a8496bb12ec5ae5173a1421a328b8c50b08c6122c69383951cf145be2ae82310af145b62f785590ba615da748c0df1d2145ae285846322d3018402e8490a2c7178c1374dbf9b7e390a8b0c5fb0f11457643e8e42a1cf0ebc722887d90fa1eb252aca5521970cf41a290e6930f0d144c34a5594aa432a3b7c343068a262a38ac7150edd455e25e83af08e9453e19e914ea2ab182433886b4a2a70ec4692514f86862a328a5c33f14cd451607180aaa283042c48d513f8c8219142d8513b94b60d1c4ce5081a1021eb289cc347134944d61a389a2a25b154c336919e99f315fc2bc83c719f144a625f89f6a2431a1c192511f88d238aa88cc10d11d1445e19f8a56a20f1a240a284b2a1f3173c72250f78cfa443a877c6770d7d439e1a1897aa19725d419f8996a0eb19b483a50c583f6153a52ac34114a942f61a18980930f0d0c4c34a63868e298a52ac34714a9422602c80aca10f0cf44d04af1868a2bc2842c0e50159420e2e78aeaa1031cd423e507f8746158a83ec5df0aed41ee2ac85d30af12bb64cd834115d941de33590758b821a3a836c39b0825228611d82ac90ab00044504821904220a61a2833710512086410833b10a9413e35086810cbd258e0f281e112c5411634285baa0870cec4cc4fad8b96173c5854fab9f5a3eaa81fc5cb0b9e27fa77ac09b006e049477a4f1f9e3e279281ed0f70d1940e62e585cd18ed2f6e81c8bdaa0771ee43a38e42a0730cf419b8b92911300044444ff5806600840954feb867a30727f1c46b006d3f7608691209fb719cc1a886b69fb30cec4cf47058aae19b43824fd5934a0d0457a4f419e821fca7e3c5c51ca1317625f84c318b93ee632c864d095d3ece2e8868c9f5f15647d74fb1838e45327d7c5d50b613eb61a2833d13d93eae4d5834115f13ea63ed868e9f371f6c3494f539f363d4a7d3c7b70f8e18b27d2c6710c0a1ad27d1c17504013e861a28a029f3f08141004f9b868a0cf44f74f8d8bfe18246374f87821e043447d4f838bfe182459e4f8188da197a7bec46d028e34527bacd250fb53dc6087810d11cd3dae03083d09ed30d144d846df8dbe11f27b3c4bf08f93d8e02e82b29ebf14fc87b86929ebb1fb43484ae39b922b8a6e0cdc118e93d6e2ea85789eab17fc8994f53935a0d0457d4f43878e091c2be4f418fba488a79ec7530f71373e3028dce9e6f06fc0684f318bbe15e21e9c3d30ad13cbe50085cb13fd3cae25e84bf14013c9e25e84bf18d13c9633590a29e471f6c3464c1f9386307a78fc1e312613c7619d89969e332bcc78bc34113452bbe5778345067a277a577c99d06822bba78ac1e911c12b96572833b13513c4e33b86c29e1f03dc0964f0d866e239256fcadf068a39f619b89cc95bf2b7c19d89a09c9b2b6c6fcc337068a272256dc99d06762b6a6e4c345066e274a4e1c33d068a0cdc4e14d7780023faa569c66b0cde2b4a60fcc1f1ae70d0419a899490b3000442c4c27897a12fc5864ae395c60cec4d34c1f932e0cec56a4bdb95d62f0e19a8ad69557266419d8ad68ef710fc3bd48cb8ce635da44ac0d717b521be0e78bc28f9b03d43e6477d81b21df23d9c5c10f65184e06f8612849b035c1264837811a39f21bdc0db06f5206626d88ca8e0306ec38042cb856e0b2a403c0e90ee5038604a80e08ebf03c46b94417808a201a1f1c3e3082d1d6e3328e4c8eaf17046e446cb89be20da307c043184d182e06f875e8b1b10fc3ad452583962062290c1cb026514760218df888171a0444a40f38b7e3592066c1c5155500a6071886e804f03543ab4025804e03341498025019644b48dc806f00da147420580f300e6182c01486a30832183c21d858d00e2149415c86a1036a00243658c1f0a420dd2201c1cb080521c602b88709e1301641244efd8bb2434a77bc4150826118c77ac3950921000e2c880029de70b3c0684ee1874e355276ec3611cfd3b5634086c09da303d400e803307a23d941e74ec18cb616da75bc6311b721a4a758d16900f13ab632e832487b70e341ed476b852e07ba001c0030ed53aa60e886bd0a69) (ReplayFast.packedGroup 6 0x1f6484985bd1a7e28bc2e58a351e7f18dc2fd92a70d6d34fe51b86b11e7e28d469f929e9e7f16f42e28a310ab215e469fc23b107708fc2c7d29b13090a2e7cf8985107634fc51a828b0b1e28dc91192a30b9628c47ce8a2e8b1f19e434c8a310ca219341808579134228bc11485bf20410a2e69f8a350b7a488c51b8679146218142f08a2f1f3e20ec954862f0b1e261411482a3052e2684180830707060e24178914705163cfa954c7c521264a669538dce9a7f34fc2de85e3244628da69fc6b110764a7c5178f9f1a7e27dc2e185cf146219e451b4d3f930a488c51b929904ee34fc79a529fa0f6177c31b862705a609ba41dcf9f130a20ec51892a9146e41d494f52a9844a26142c7929e81e703cc953c34907054a9619b89a0a547171491152a188da12d241dcf9f130a20ec94fca2f047e4a6e1a189a0907719e441d4f9fa53628bc7cf82250b1e20ee94f8a368b1f20ec42a867914620e0c1c48349038603cc51a85e30c6e0b5442840f39b9e163c0794f9f85664a8451b83830712038c0e18f9ea53319e494c52a1a53628bc94fd223253b173c4fb529b84760ab494d8a37244616f42bc8559146217244fb529b8cf2178494cceb524f71b3c13745698aaa1ca4398927b0ad1489e2ff9227070d3fc63518ff09f4f3e9c2f442fd8f4e1e0c2b582fd08f5215e339885722114a5e2d190aea52b00f4078819f01b60644921807aa52706f4406529188823a32947c43b07220f5a946c0f1035a0642592c3f3083a2c92945c53903660dea944c0fd0a411c2601e8708a50f0e341f2847307694a16074854308a14a0e0728429015a00842085281847609b2461c50b118535de6bb83289d933f447648f029aef0d247ae48599aee216293fc65b0c9a0c9293ec50b09fd36c66d8868ca4f747141128279055949e62f98636a4ef02b415952759be60a4a309c0430c25203e0a7880ea31317bc8c452738d4221b27a1c5f91e8503860e880e09ae70cf46b9441781b2105a307c0d70c1d3d3e2848f4e8f47054c3d14e19821638623bfc5910efe1b8a86cc08f21b149c62238412a4df014c885526d846e09da935c05f21ea049a934c6770d7e0b54789461b8cfe186c36045d38c2a174c31b52678bf618b2273c4e72209499602f83cca4c70bcc181526183fa4972798c5ef1e612d8e2718de8937b26f41a08b62a4bf0e0c92ec36506c60342205c50f081549667ca8f0102a23f3a3f6c7ed1c61495e28c91089e37033c3114f11812a026c21c4f0b87c63c2c7888f1aa4ab051c86984b4a4a7051c192520f96ce483a09ec13d064949462f783c72311493e2ad83c10aed49362bf85790ab60f32925cbf10c122fca923c5ef07924622922c65b0c9a0c8a921d1970dcd24761a6891ca48307441b8523f81d209d291dcb0316ff0cf45ff4b7196e22dfa91bc617052546be0df912a9857017c0954b91972230aa824c0c508a1410623583a4a0331a248d74f4f8a4e353a79ad0211e9e0a7c8244ed99db23b9c79a8ede9f031a147c04e0ba082382c80c52178136485a91ac6a316ce39223bdc3910bce16443bd4e4988d23922281c0bd0a0548c65c18e2aa45f030c228522b9d521142913c34906dd489610a8290a43f071c07e814aa43b07248955217872a00da6f6cded175e130c5e24ded897e485a534c339066e29a25f2c2cd05252de66f6800887430e842084b7196f213245b84b9197ca0d2c5c851f5819e434c8fa4f1187ce3c425b8cb6d16e212fc5bb4b578d0e2d9c32f44cb96ae132a90dc0ef035e363290cc39322a9485e2648baaa42b03140618370a423414480f8297208d2d0e573827d1685483e3448f80a41b15e432d8300a4172a5c25f8a92a2ab0bc4179803696cf0bd45b347b180b61ec2559caa1156612f455450978942125c32f4ea9818a189a5b3c2f7006d2d4e5a9893f099a30f25a9c4c7097e25024a3c66b212d0b6633582d888eb18ec23a44cb974a0d4c5b344c18982251c2658c9496a3488c46487d9069a0d448498b5322aa2d4264bc68908da0bdc32f4c7f98fe31866308c968f0b3aa429a81cf0f0948260a2831e980f38ac344865d06412e0e68c84e896ff2e0c5bf4bff97fe2fdc60384bd18292ffe5ff8cb7898612fc5f64c7f98fe328425e8cb698c3130c25f8c6092530d2c4944b5786a20d345ab47f3829234523a6c74d0fe5481e07c80fb0cbd48160e1837096631a3c9118b309e833d0488052018692352a8ffc3431615243648684cf15fd24068ff84c3098e24028ffca93099e240a8fdc6850b652afe25a8abf095d47e62aa8e38971f19ac3378b8ea3e303140618372a3c347845a251ef8aaa17a28f6c2750fce09ba664c5c3199147ae3378dbea3d31a1c2d951e7a3b20c028f2c52b1cb1478e2df85fd0539427622480d09cdf39bc84e44f58bd239bc27a51e18b9a2c328efc6850cbe21862af88608f031e0423b42598ac209628bcc3a722f147761de8490a3b717ec35f4f5d8cd63d728ecc22f047a00da8ebc6892235474e2358d84959b0cf456651d18b9e2fb28e7c6150c6d0a8639d86f0853b0a843e387a70f6e214c14e91c4a07740ec8e250a18d1a428442947c18f821e928e6c7470f3d358e6b186b8a38f163c42943d386862af2150c5550c5e0a6415083d3238b15542f551c38b7a1a628dfc01f006204aa8bbc5bd2169))) (q (ReplayFast.packedGroup 6 0x5a416782d305aa360471d8e1b0e023a22971d2d125c301bc06852df8d5218dc1698274a5b70b547445287889a4a1a114c6670cc219945818663156608a465acc9b1e4e32d2515c4c314554a1e33386610cca2c0c5bf916783f20e22420cc591e4e30fa0bcc84102f2199c330866516060cdc6f648b18d56198c33286a9003600bc04a80bf11620f448b384509483050c968817a945713246494841948221041f892d6908321040bc8a41097601bc2de86ab0cc6199435492d708e630fc44e85c1188228ac2a7852d250e333a515c6a903ea28aa420c1790cca21045a981791082199433392db08e64b7649f8aff021227ca96dca4125af198c332844714230f2c73348418cc6199426192d682f3290425d806f0b7a198c33086650d5221045a283eb07ee0fc40bc84c1089a111c1e58e8f19de0ffc0ed802121a628449688a2ba59218da508ca111a5105e65158178a5b301543d44179908212ec0838179010a39a496ace671d27198c33287a882f301bc354817919de33cc857928701a128ae3318665010e33bc22583ca9423111c35586610a9e370c29381a521da28445158e92a5a712a40bd4b458cc219943338b45188d2906330866725aa4b4c5208b45961a043c5004a41a5aa4b4c33186610cce2d1459c810f14812d1696986610cce17345a2810f149d4b4e33186610cca4b4a96ac6630cca4b6496a85cf0ba2326296cc6630cca199c2618dab0cce3eb42e5810f13fd4b5e26785cf12a54b563318665187e172c62252d39936327c2e68c46a5a3190432381c5038212ca967c6610cca199c594895b02122882966ca21021a26aa45cc6190c6d05e63208647028612cc0e2817890af0d4442b48418cc219943338841117101be320864700de01cc25a52cb84b609d2964c61710a14a1e30b8636a38f012c94344f5880213d26a5d1c71a9533462ab85fd0b8a3342963c5fd0c594b1607b8520a587481c01b4927924e0cec47752c1917a13fa95fcd251e4521ae00f886a9bb703746ed52bd81ce080295dc5130786122a907d20f006d174e2f785d2a5730d841c152b78d0214cc36152b588d20e82813c2c3057e0adc813478786fa0aec3c352b388c21a240a284b4a183199435190c0a2031464880411381de06bc08952b196f20e540044cfd88c233f2957c66b1b7d1f0622d85550762159c20087c0a55743e42619172a537217428784d71e5b017c24546d7a5564a6c796422b8e5e32bc36b874904554ab62fa857e8a0303dc07d8500a557069479642598d0a096439480368007110c00152a9859e0a4a953c25f04dd4a962898492a5470eb42b3529d81d6153a515ca4b080228aa796cf33033e3cb23bfc1a3253908461f2838d0422110c3bf529d87ca11cc4f9529b83463f7a7e7c2d50c451d2e386874a82af055c0b081551f9d35763328d5ca53300c40925201805e0f3a8d3c03b014145f6211917ca28f13ac89550e98ae62612851c03b00f541de06184529eb700747ad5075866e29fa7d1c1cb03293e7e8cb87249edf15bc4c24f5b80660f3a73eca3111e607a44f34c17940627dc28c89f493df073c29a496b80a243a2095c051025523ee00e83fe8e2b1c5460b893b03c627ba38ac715147207844b5471583d2079447d46118e2a18426e7c4450a7534fe2f78d3e97c715647ad46b583b609b2303c5f30559146e303851b0d6929660a2817e946704841834a25868a2962504c0dd1ede01f24dbc72916ce475a4c2c06104911fc62de8eb88f9308fc8d383008f8b455401b811706051ca62af83e10b6d1a662f7823f22de42cc2bc83050732017c08b80368c5f197432884b28bd7147c0c891970f250a6631687c90acd03ce4f1828b01e61ca414c8a370c5e17ac51a462f8bc60e241c1869f04ee070c0738fa28bd728c41c183890692373c3fa89b7145e178434c869f04ee193436a857a85331ca4518828b0d5a278c73e8a350c0a3e7c2fb85f5130a28cc50485570c5e0e0c1a48dcf0fe21edc14c85ea8c5f1714302862f0f8e1f143db90931c423e941fd84010a2e2f8c5124f9f8e5228c41458e7d146a17143028a2f0db641d273ec5f30bde26145178a330c1239f43ed90768e530a2c07989e30d621ca42ec8389070609bc0e1825d04be0dd2394c9e30e520a2a73ec7b7238a09f44e64729946a19e43948a2f107717d42274729946e19ac2e592230fb2424c1c19201146503ce4f18225107628bc0798a310cf228dc3358a330aaa4a7485140f381e628d42f989850e5228dc73e929a907717dc41d4e7d87120e0c2f181c30d321a7c328830302e21e82394c5c11aca1ca43f090769c7307cc1af8380936f18142df8f9e8517278c14587d9212626dc33c8a311c0e4a6451a49b7936e273269fc5df0c6d26de71c8a2f13c634fc51b86b1136e0dbc73e929f228e28d273ec23f254926de71c8a2f06a626dc8108e7ca28f17fc5195021847e2d3271cce39139a0ce44c24e3993c638e451a8d3f05161f8479f8a329f3f1b743164f3f8bfe15a271cc6b105161f6c3d38f3f13ee28dc2ec8a310aa638e45048f9f130a408473ece7d1341408611b838904360e0c5a681c3059a0dd27cfc28b0fb61e9c79f89f7146e176451885531c72282469f83430f6635944d083af044a285c18085130cae341279fca370cd60a2c3ec90931e7d34fe51b866b0516) (q (ReplayFast.packedGroup 6 0x296e084810b14b5240e48188df021e23f274cce9912460cf44834fff9bea350e0018d4290e703544394fc980ae04b27d1c05f02593e1e2a684e89ef3016c74949a58a961cca479c8f3143604344d244f9839613e40cc491d923a247a7a0cf87228226b2760c0e508661142758c73306ea0e1a69cc47307ca24fa468c341066a2712456cbf1066a2eca454cd390795220e00f884f806a0f423f8cb450fe222a2424c25f04e91fc63f888ad1106213a3f8c8ad0fe21744424833910ed21263f885d1109122a645487f10b9e174446848a98fe222a42e588a288ef116c08584768fcb025404c87e491bb20c419d887691070ce444142eb85d600ac00d81268a07100488b84f081371a8c063809b012e140a46ac29f05363de2432cfff02aa3f223f8c7f1012a0264432881c915b025404c88648fe31fc446a88ad0b9a2d1446e4e5f8ca23b0271dc0bf00360ffa70dc0c9018e0dc270cc27d1c1537f623084d70969375e0d081ec9b97121c1e84dc788760f7a6dbc54308ad36ce234850699f317d467c4dad8bea15da129c25f04a536ae08c813f09b605f2237c03308de32a47d184fe9b5345cc7214d9d8b9e4aaa690c5f71a41364e11b82ac9b1714c43ef4d3b8762390a013d22d004d345e07387e697ab198c3308b7f84be17925a8c5bb0bc92d1634d881c95ff03bc09b48518f4e15aa011c023251d106621480e508a507d63558b4b0f1237f416a92d110a1000e00186650cc207d420c8aff021e3832584cbd50acd2bfe20c86670cc23864470490d969637f41b1836510a110663308667098e043408589aa83eb000c3328667259e07d41a2890c83eb4b3c33288eb02f3133c4f9406981e628e2001c069000605e46b486e882f312ec083818103f607e422b4069883202140348e930cca198c1e883950716000c33081790bca09ac13485811bca380c7208e691cda083415c843b04a247cc1ef417982f239da034c1791cee19840018419010e198c2f2826b04d2379402485810976399c7018e410dd2114c034820d057207d420d82510e5e45642c584171a4610a47368bc901260e3c36880ef01e235ac8a68d92858f0b1c15c8e5e95870834520c2b904a121e62c5851c90af06cc126441999d2000c42b814d02f221e433186610cca39dc73385e50796290473483ed00fe1b94211841894831604749859d0b46016c0308e7b1c06348c6f28e8b01aa3ac243ccce90cca199c23983f315fe0cf45f448578cc6199401e8043009633bc666877f88620f2a3bdc431194d1c062c580a2883346349478e6c851706ec4064003800635a40018179250e053425d86ab0cc619043328647051601bc38081f501a21064259854f088e12bc09f81690796065496f8f4f1dfa43b401080ad1a46364c7368e6719d2390402181a301ba2c920fac6ab03ea14b42a747018976198c33280970132006c0178a4107a23a7c6d48e3b1d1211cc19888788833000c28b828b169605e43308667083217ec7d586650cce1c0457786630cca199c23984c3021e36ac58792af16111c06333870109862f6a380c6651e82288a20cc6a90006041c2a3852d097618dc0bd84a90cca198c22383cb0bb20a2c38080c90a2e01bc0bc841906222d147a08b5124951c06320864915850a2e00184bb0516190c32086490c8e441c88d852b05a20dc2145c4bb0006190c380806f05151c06064836a8c871aac0fa81d10a9d0a2e0019287051510662548003250e19943218311083211cc73346438cc6199422383ca86230c44733441984223122188c3e51cd10a2e1b6821199c61e22001c179250e12ec08386410cc219943338647160601bc38085d91482000c25984b521a63514019817b25a203441088ce30d820d8c5bf421189764b443558643032a02f2001c7010c66199433086672476000c33286610c8212a435f8c7f0cce2c0c1bb8df90cce19843328b030d52043c795828a80074a1c25d87011482050c03780d1028a04c42ec86410c8e12bc28b831100061dec22882111b2e1b0420c477b8286051409884bb00de338c16a841987061994330885716e1084601a86470cca198432084bb095e145c520814300de03440a28b710262191410883a50c66106416886c10706215a20cc41b056a18a435486670ef610c40b482af21d209b2108c0d10c820e54207853519c61b041688363019a371c6eb8db71b6608446e140038cca19840a184bb00de034409f814d0d561904323800317fe0e241c190cf059a0b4416a8363032a47d444284510852108c6ce8d3b083238246c5877f1a2d34ee3328d3b1d461dfc6d64d9d99e636747478d2b01aa03c40d187088833389c1088e668007191c33286610c8212ec2578517028601bc06882b5028a2dc4098862906ee215c67185310d82114416682d1083610643bd81691cd233a47208e7b1c0603741f680028ef7371c6eb8db71b661dec6e543118a2e199c3308665160605145b882e9028604c425d8701148201bc943864103aa0e245ff885719c61b041a48e1b0cde0c4270dc6670cc219945818e1b146e043c64a4e1b8cc219940f28f2b1441215e330866517fe199c58182e910ae31fa520c6410c8e00bc77e84b5028a022a380c6650cc24a1c25d81070e020e246e98bff1162386c52092e09c371aa472d863706fa4b6a380c14d0d5222c497192df0c6e) (ReplayFast.packedGroup 6 0x32c286840f22a94d8601e80db02b601e29afc091056e47f2557d0e5155e4a3a9aec38324c20e229adc3b121024b8a951c6510cb616ca35cc5c30aa64a8a338c6710a321ae29acc1cb0331472e20b91cb24254d5e230922d09b64acc08f839309154d562ec91cea403006c9005353a1a61fca8cfc23b233e4c94159514d8a5a43a20bcc4c702f13d067a0914d14460424595535182524a6c092534f806600840964105828e0412966cbeb0b9e30228f0d0d31f15466e8cd8726874343b41d084b4933f03245b3899e8f5701843d5474b81be0b743a581f0a33747243ea50b1a1ea3e8a4cfc689233645024a7c0c906e1243e4cf894f021e243a594c4611aa9256e23090b11aa9246648c92cd02160424594491992b623e408789189f5b3eb48f050ff979a43fc0ca534d83d207844e64ea588d214c4752868117c212ca9a5cc1b066a2f3a9a4d23305554d1e16282c120454d161a289dc92cf259c49b81e511ed4d0e5df826ca68311a42988ea50d021b0c827933f83922f3299ec34d1c794cee60d833d166d0d3624d8be11a9d0d2e1a6834aa6732e741a089cea66f194432486570cba49d299ad03f147d2b965728337068a2752999c5cb0ba24cc65d89295867627e2924c65b0ca2195c32e8df324664aa42d94505a5ee1412080c10103351fae33287ea823f046408f80369baf06b46eb4de381d63732237c1ad25290e8e1d18de2849f0b1412741f5835e4922037c06f03e9103e207846ea53f17bc94f50e588764392997c5f91fe1157e342855ea65b05cc3b94011838200428eec51323b94cae35e8fce92d705944b54f6f84323dba851c0d521454ace26d92b28e531a14394532982a64a4a946c19f2519339e2858ce6a537118494d47c98bc21f22993c6a10c96194c30e85b70d4643ac7e78008a64b03943bd526f80da49ba3d1c0ef0f454c8e2f982b28f9b00743e64e498d46392289cc2f522714c861c9839d0921329e0718ca69d033a0446c875ea4fb118493e912aa21701748854dd781ae375a8d3c29b234d4c7e0e48d969d5b0b3c66a4d7f81b235fc050464f8c9e3ab295fc3b1097e4afa98ec12124593dd67ba8692a63719dc88753199c5e3e6a98bc25b04be18828cec4c32339309e6138d54a53b113492e8b4a914317dc4504ef9a53a114a427c061109e0922432c8651df108ae10682a301b2011411553158d0a12d23f6c1b303621fb2760d0b90d5e3b0415953138c0a0a62988c51309154bd624392f4a61f15343994dcb80be372a258c46309ae149c7a78bc9072a2f842584c27984e153a52bc33714ad4c3625a80f5157d4c2e861849b1e254c262f78578a60f3fec7e281551de14c16136930385a2098a980c33b12f939be2008e6f0bd14bfe2fd8d8a95030cdc54047d185da1f4297ec1af03d94bee0ae87eea52b056c94a49df821204344ef52f9963a158c87e801f024925ee92e92b719c50a26144897b066a25e2144c33f051148661a3833b150101ce0399218a5ef06540cd81cb09fd20ce21f8832a5eb017c7fa83d0a5e7007c0188126a5e30b445474955806200d48c78cf907a123ce47989550216043c489495592aa042459140b78ed21b9c1eb80b700f5147e21e85390a3d1c260788708a5df0fa49774da7887a369a977cca3251d4bb603282b923593f8e07d8fe2a5d7096c1ae9208a58317cc8604885a582221296fcced048a456288dc0f72255332602b9084998b015c0564b33868a2cca65dc68504be446c0a2865d0cae192432d84b507c22d5c04292df04d91d5e3ab8cbb198a173c2e48cb8998b32ec662856519763322974c03505214b9e0b98806a5cb45541824823904615ea971c3b10acd16e61e285b8a5c32d3402e91148b630bbc684455f8abe0f842d852df80ba014c0be52db85de475a968c23716994b3e2fc82b2a55f0d845a5503d866a2faa680c5330fe52c9e680853b0c7640f258ec0330042049250aca15021604344d44a15943e0424593499f933e28540848b1c933f042c086899ea4b3072c8954ee3a4b24abc7ab815f1dc54abe0ac81531dbd45ce327865d06452e462f985f908a50a662df855305311dde0389172857f0afc3bb415782ae2e42943c5df0d31492e23092baa45b136c68545c78bfa171c31651598bee15f2121c24302460c12741c5f704762f8a6e6c2d51b99368e0a681291db110ae2158e829243037c8ac491d923a24841a88353124536560d2878690670e3c6d1475790661d5c6ca8c7aa3eb13047ca51f3885602ba8b9c2131b0d456615e91fc80fb034c03e419d81d618cc0ce514f872620fa803c1b31bbd0b6e86d86eb00fd093e186824e84ab16a42d7865e8277036c0b0807a802305ac103400d80420ffa005c1bb00ce0c3400591fd05b632bc00882548017002c006813a9b2706c415d873c9b0f1e5c6c34bd382da06323bbc0910eed1d5614b875496a713f487540b1816212e24a8c0e904ed13062608b53229e133c2648950971323ac47784bf11f12a36180911500ba049a494ca8d066a2a02434c5f31b251b5e36b886886972e2460e834b17a50d361a68b5f06a62e721a6c351069a2d3a490c91d125224ea484c909068a239a48ec91d12412e468038ee702b23efa265c4cb172145367a0895ca2832d9c6885117828605f2874c14914b71a2425949039206296c4c0810d12e9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17ec46891ef07520ecc3dc87470ea235942ca8597041a140c22f80170ee20f5c22084f5031227ca281c78b0a05160e22d863f18ee31c42aa87050b7a1e042fd85831dba49e45bb8aa105da3cf441747818aaa100428191ef0a2e1ee471f8b7705da19d43a947058aaa116c1d88e430e3a1e9433486830da60bb45bb463f8c7e16f42e08c6d0e0a17ec93c8a888e0b155422d8e6f031227ea31fc45b0e0a0ec463685530cda2c2495f82ed18b64abc5ba45ed8e660e222f4cc4d187e31a422d8c65080217a463186151cb23b743c0851716e613c43c787dd1b7616f493c93688bd3100422d8c690aae19b42f485fb1dba1e045b982ed0fa218fc3ed87310bda09f454c868d0b7a49e22f4c4010a0617a428b87b91c7e1d4c1768b728f831cd481e8735065a2264452845b152a396428b833517e610043e084f10b7a1e448e787310be620bc5424b01905e2a8254ac3b1066a2fdc5f98bf1212a17045ff916111a310046a0489991321cd23c0cf270f12316239ac32d17622eac5d68bb90762116c5da84010e6a2ecc30a8e592116145c23c910309e11cd62e087058d021c72291c8d117250cb6291832d185e2ea461a833517ce30b422d8c310aaa0ce419b838315222bf4861836109762dac1768679186619d441586d3020e1e02291c32d0e0a1cd42918c3b18a2155419c8337152a2c0486190b5097616f49ad87ad820e20aa3c5c7530a2e0bb471f8b6c8a470cb439a878b0a463b14382478b865a1c1419d89fc8e6b0cb494a8705976a2ec45d58bad0a4745dc1d884010f8246d46a0432d865a30bc61c8ba9186e30d46168c3108b615542e5833517ce4ae45b5866f0fa23ea21fec2ed0e090cb61968c3b1886311461f8c470b96155429185fb07f9148e3c4844e87fb10047d38c44865b0f2c19683fd252a148c19a873517e91c7620083b10e391cd66298339066e0cec54f8b0b09ee1cd2291c3cb065a0ff494a83b10a46315462885cb1c860cd43d38beb0f8e4ae45b7866f257e312c295847a8a470f2c19683fd252a0cd42918339066e0cec39a85bd0b963eb42798aa08e6b0ec433f89fd08021c763e091db1a81148e1d88bf317ee10042e58d410f8217ec28b8e5489ef16f4279c237060e09dc86f838888f7499c72a43fd976a2ec45d68bb7177210041d8845b0b9635048ae85fb21150cb63ab85e509ee148c1d8832d18a631d463d8c6f080242546a0916118b90cb61d8832d18aa1ecc627432d876213cc23d845b07621ac42df832d1fee0ff47d88fd689e73a7419a8beb066a2fcc20084f28a471d5c6268c6518ce318c20085fd0aae3e9a27bcbb517622eb45db8bb308020ec4279c5fd1a8111ee19d89fa87fb1eb439a87a50f16116c27b847909e611ec1fe81bd26521c6c38e85230a6e113a8abc33517e93e6e8a98f9aa1171e246f65079867627c27d9cbab1d8b0cec4f9432d8aa6422c19687a49d3b0cd45f8432d865a0cac36990790cda19d41b08b769ca32ec45dc8b49175e19bc95f4e3d976e0ce454f4a8986722a6a467c8cf11a70ce419a8a84919f29cc19f8b92916f00049ae48b586722a42455c3391529229619a8be891330cd45f7485983ca250242ac00123cd1e7e3408d4f243e38f23ccc509077b12ec75242e3877a4c42060c26123d101c67d985d10db500060008db51d3a0002036c38d0769009612285f72419000642c802500021e641c4402580da00947628b81151101b642a93730b7a01b4000807104da08fc06088d3116e22ac25e83891c5e075417140c1a6e601b4038826d047e21542de80010182115c1c485d903aa22643cf853e9133132425f88988f3f1e7c3ee879d0f06394434688a5119e22d431d9156a6eb42ec1c4537380e201b413a5371a1920e229b7c53b0c5a476e28b91daa6db17c46824de99bd20c1289ac4c702164d6a70ec2251c3937a632e8de89a3b142c68e488989d6064243ac5271c7902d605a807a80032224000833510e9297e2f98d048b7f154c2df8566930f261c89a8a5e9abf136c6af533586764cd26afc1211abe1974246851316c6485a9b5c26716a14c0619c9300a6d30ce454c52b7859a4cda90bc38903f2114281cc9c5068e29ca79bca79068e273a22ec5f50786144c22e4f358c0218b2665c665240e12048854cc186d24ada4bdc97b24ba3b52562d2330559269e4d38cc12072332a426c0971e6d16be1c990ab031a0154134826500da0e4c9b385af0b5a3a4c23084db26d20464562821d006e485c04c80950fe20aac79a8e5d10992b1656292b0a6d34d9c6858f650d5a3e741e7536787a20f349b2c5f51f394d8e12f90d2a68b0cdc5eb52c38676221a7c5c689096a3e2c32a865d2031483e2878492a03340649075243823e123a1dcc47300960ee2668c66d19a12bb6576833d26893f9619d833713553f062f282769f7b0d1459b4fb5a51a490c9b04f999f3206b40da8fbc9f333e647da4fbb9fca3f040d68fba9fcb06d40d78fe49aeb150c227430d8cb23ee483684fe849f06ec1868d75049d3bce04c8ef2a35b037403282bd088646b290cc0c308ad37361c1838903f2373284ac5c10cda36a27edd091212a3f6a54bc4c3097e2a5a838c06d00a24b0a5e6c4690965245e3ab85e520e123de50a88f7021e245a53ac33b068e29d246ad21913ae0ce44c7410191aa3c82065cbcd0202) (ReplayFast.packedGroup 6 0xecc95c89b30cde1a3c3ec874f138a4c041768a99846e20ac1c1838921be0d24892826c952b459c4bd4a93940223a426689f69523031416983ff04e11b0e06290be8a5f14bc3614a8983be2a160f3914894df1364888463f8c7e29ca22dc45b1771295e5bf8276943b102c00b49f5821e44624edcb05068a27e2000c001199526de0008ef2909b0004426499f80023e2a4bdc00124bd25560009018928b0004921494180024d5a49ec0012215047e000811e921b00044cf490b8002378a469c001263d234600092e4916b000496f48ab80024a1a452c00112a9227e0008fe290c30004430489d8002477a44dc0011975226600089b6912f00044bd487d8002468a43bc0011b0d219e0009140906b00045ab482f800233b212cc00104b11fee00092c88423000410847dd800249723e8c00124c11a6600086988f8b00043e247c18002338a3dcc00124691e9600091548f3f000484e479980022d9a3c8c00123b11e3e0008cf88e63000477a471f800238d2365c0011b2d18f60008caa8a630004648452980022872068c00101a100de00080368a07000484644f194020d1458644598be6473a087c10f0216242a1dec3b112790cb619e8bc2853b2fdc1a08a00851f0ec44f84017865a4c6c00b832d051e14342f886a11a0a164c14e428f80020cb400b86a1051e116423486810a621fec6c586c31cb20d941de86ab21fe141c8368ea71b9a13a222cc32d002e14a42848e59077b1a0499e8ea4865b005c1de850d065a0a74350879126010ef61de8ec505390ef614e9079065a08143988459218642d425d85bd09e21e3c4a289ff02164d6c31e83bc89e325044fb810b26b6155462d4459851e0cb400b88350d950ef68ae8c74851f0a3c14e432d853a13c4196829d002e0ef419c8337153e4cbc58543bd865a1cc414e80170a0614c428683bd1c7e0ce419b84590cde29bc9978aca88b30ce419d85cb0d1a1f6c2c987b70a1a4cbc4d98a9d0aaa1f4422c84ff07f6362c2fd91ee8a07005c196829d11a64cbc5ed432d853a3b14227832d0e620a7400b871f0976140c61b8c7b16aa31ec19c83370f022a7c27b8b0a8e3f14242948ef88a07005c1968731053a0cec50080010a1220d428189f108f7172c7cd432d853a2294398829d08f60cd45f38bf717fe0cb41d48bec88f70a748ab80170e620a74294833517ce0cb41d88bf31c861e943d3871f0f8e11ec5f891b917911cc694a829c8a0712ec486429d8a064c6c14e45238c7a4b8a281c29d17562ec400b86a1176e148c3988ba90a1a140c56b8791068629ca3c8c5f910cd140e5d5873117524cbc28147318cee470c3988baf0f1e12ec882478f876234943ce87c70a7646d4316473190ee1b2e2848730853b005c14e86cb0be23fc422f46cb802e2ec414e852317722eac5d4878f0a52142472c8e3f0d961e7a3c7cbaf1bda0ea42e08bb30c2a362a1d4c3b1257e18e431d887d0acd0a765dc8bb1002e2edc22d83a908be4cbc5398bb525fe0a721d4c3a91772116c5d5801717521e3c2988e3e8f1f2ee45d88e51169219bc3cc8781a2a63c8a1d4cbdb1726005c3c0932f07511e065d58ba90f020cfc9688a728f17131c7cd478197620ec45dc845b169219bc3a9cdbf17690ff66f68bb8802f1c1400b83fd0766000434d897b018a360c0538293042a4c8a3a8c29325520b343604747867a2c1239acbb7067627fa398c00109ba243238ec33914ad0ff61fe8705a60240e231fc34315ad140e5da8a7323c619e45d943fd8766005c28183fd0b270cdc82143fd802e0ff41d990c30b2617a62fc823710560acc05489e08a0727142818595868a2b5a2c9c82b02e20e22281c00107060d8c1b28389195608dc96743fd9f660ff4281858389e22ee2281c45b09eb4a5419d903e88b72ec42e58bb687fb0ecc00b933107fa116c278c33b1401116e00b83b326620ff419d89f506760cdc00b89992572199c22d833b13664c04337833b0bf2164c4fe89f70aaa12fc3e88f2287fb2edc5dc8bad08b60ff422fcad7068a27121fed2b9169219bc5da845f14e60a742fd908b07f9117e95c8b490cde199c2fc85931bda0ff68508e1d1b610ece147852287530cfc539432d97ea172c5fb428f866a0cec4ed4017802e4c6c1964017865a1a8400b8c2f18722ea46168c3108b60a3c5f383b30752185472c8edd186a2dac33783fd0b7a49e445a43fd8aaa1b4c3d28853044a0cdc19c8afd1522199c2f98ec087530ecc22d8c31187230cc2a985c10cda30d41d485fb1dba0ff45b543b385da4ae45b543a98ea61b4c3dc87a5238a214c13c827d044a181c548428f866a2ea200bc32d07961cd43e085e9002e185476e8415051e30ec62a8b6f0cde0ea42de927911550ea695f91e518950a3e00086fd06c60a3c44e897b06722a4c2f980e5264648f4157428f9cb2145c30a845b051e31dc200870509e216f43c892790e622c02147c45b07621bf41b18e590a2e185476e83a90b7a49e414783b308021554278904b0f1e09f453782ed0cde1d4a1d9d27906722a721d4c0010dfa0d8c1b286151dba19fc38e88a716ea19bc95f8ccf18b5005e00085e9002e227c61d8c55189e170433692bf253a312a00bc0010bd2160c621889d188e310420085c10cda005c340878912f61afc61e851722ce130459340179886155420088971136)) (q (ReplayFast.packedGroup 6 0xa241a08347067629c22d3c123160d116e08d886086534a6c5c943178b5a169c98a8149062e392429a430d9e5a12320cac45b0b7a097c0a0819504de212416ccd170711065622d82d9032a2db419a8ad685b3050412f85bd05de2d2430a8e591b3616d20cac45b028216f412f8729032a12ec19e8b6f099a131c5b3832925363984594419588b606549aa85f32195065622d814105f216f412f87290d0e0cf45ad866b16de065416c92a30b6a2dfc9388bc9259a3f744b5832885b30cf40ca845b02822dbc5ad910d0fb2424c33585bd04be1ca434387f10bf61adc16c83490a2e2de418692cd1fba0ca433284612536135c5948799113a3b44259432997d2173c600430da4e22f220cacb5b08b605042de868704be1a2c5b38195254616d45bf830d09d2127c19483491eba146496688c319ce07248368423025e0cca186c68704be116c0a085bd032a4a8c2da8b7f23f62d9c5b984f5259a0c3422591ec89eb19ac27a4b738d5a18da5b7c9310b9e24aa0cacb6708b6050488687d9212619ac2de825f0e521a2c2fd86b705b244041a48517259a11a45b984e916de06525b9c4690b7a097c3948b790c2e1fc487480d116ee2dcc3cc496b89ae25aa5ccd29b09ae2e4e1e78b2896ff145c2548d7692d7097c2de91fb0c8a196489887290d0e1fc4259814710c22dd4687893d12d609c25bbc469223e2e6435584ff0896104a3f9c93d0921065623086650d46230c5cc8f7d0fe606525bac06123152dce30b825f0fe216f418f814901a2020c4244b6f8fe21e642de825f1cbe0bd432d86570cca1a1c673916b20da16e483882708283097c34387f10b7a05148eb88992412050495180850c2a185c139920500ba05da5b6d08315e52b5e56b85cf15c12d2612f86870b7a2d220a0c5bd10921fc40a08e39010e0d740684b4985de2d225b5cb0f0b9e2cea5b3d1d1181d2d6e5fc85cf18392d5e19287cd15192d26190921523d9050612f86870fe216f4190831f2546050430b80d1010e212251fc1d101a1116e34587570d1228fc2e7868b0fe216f412f87291366116c19b8fac964f0d144f5419b81ee066a586c33713a92c26293911e960f046c01b4a039406268c19b89ce956b0cf478c413d85ee04f254fc33d16692a7612f872895330cf478b4a9395262e72543c339150d29ce1a38ab4947f29cc51f85d113f12a4e19b8af294e74ccc19d8bce94070cec1a28ae093670bbc88a89b301ea0c924f8c35f01a126ce3c88b4c92fb2cd41a28a3a928f3ef451f45838b062d6a464c46b1139216e8ff8a9e8f1b07f41c4471d81ee049a2cac9fb068a2c1a2c9c3b11b7d044e0a781128b070d044d944f7870e160a22fc38705390ff631b85f10e650e1e22f83b30e3a216c1fe83870b2613dc19d8baf099a24946af859489ef164c22f83b30e3a216c1fe83870cde0cec25d8bb10a1e19941a3834514e62b5c5da85f30d5e13dc32a8ee11b7d164e22f83b30e3a216c1fe8387138a1e345498d5f0b251e361a987530a2e23242de833912fa13cc2c94387802e1e3419d80170f1a44343f187390fb2424c5d88947175e0d1c53992c1175a495c696834903aa0e1a4a3d10d0fb61e9c1a38a73176a15541a28ad709ee159c465c3a71177135c594478d938a232c28b87531532305a3a9c50f08c2217426b8c2687fb0ecc3c6875306762eac1fe84c71ad224923a9c9f30ea6131c6b48e0c8f1b216c38e845f128e0cec22f83b30e3a216c4a3910d0fc61ce43ed878d0f062ec45d5834515ae0d1c53985f313e22ebc27b8e5117523fc45d688bb1a5a067c40449f19ad22494085847708fa2eb41d8932f1751251e337801713e627e44e283531196251c2fd93010be649e450185bd13ee305c1d489f11fe2164a501d2790b7a111c3c089f090b7005c5014753a25227ca27ac5192239117e2c18aa1002e280c38e845f067627fc4fc903f1612216a22fc45f0766357c38e866f1762116c49284f5097613345d78b29074e1d4a27ac0171406116c38e845f0766357c49292230fc61ce44e28bb109ea2ebc4fec1e30a7d13d633784d716520e9c6d48bb488bf13d42c9845f09eb160c27a801714061c741d98a9d161a0cec4f989ff13fa12ec25f84c713ee38342848527218927f61a98f5513f92c3600b83b317622eac5db89c5161a11ec1a38ba9265e29ca54ec583153a13d627a845a953b005c50183b3153a2c3419d89f313fe3cac26389f71c1a07ec91389fc961b280c5d58ded176e131c49281fb244e2ed254ec01714061c7454e8353067644cc4ff8b098bfe27f2582c5111ce92a7638e866f0d1a1f6c3c18bab138a2eb41a388090f5a29ca501cbbb0676280a38ec71d1691005e54e931b002d2c065b48774802f005c2c14a99a5824c0200bc3b32572005a173cb0706862a6a00bc0170b260b9a50ec0eb0711005e173930105ce1c7419d866f0766005c50e8d5f13ee23a454c90a48e3b0cec4d942e787664ae45a489c50b2a28745d789c50cde0ecc00b8d5f124a42943ec83470e9e0b9c539463f8e3a18fa54ec017153a2bf626c90c29543164c22f4a9d953a1cd231ec63d05552a7654e833b068a2b5c54e833b15422ee2565c6210d812a8699885cb153a0cec1a383b314e64ae45a4866f0d1e2a663ec874f05cf08dc18082e715312a7654e859313892a769988f2f1402) (q (ReplayFast.packedGroup 6 0xbe6345838685cf2b345af424184ca0c92108cbd70b922eda0cac3bf1b590306173819501821a84341821105f20902173c19501821a84341821105f211843f885bd0bde491c927916f006e226417387f285f3118433187f10b7a156489c8c970d6d084610882f9032a0906120902114c9084617c81950482030434587f10b7a17bc66086191172084406886370e661fcc2bc8397215e48c435e838112a208ec2bb8a6085f3065406086a10cc61fc42de855904be325c3948a7123422dd49b3424181821a840ca87f1115a0904230832307920f043cc875b105e22642418d210182090417c85bd032a0c8c35087f107920f043cc875b0ade22b454e857e85f30904230819506460f243f880c10d420f043cc875b105e22b444c82e7890649ca120c8ad018209045a587890a5e0d9c31082118fe2113410842418646065445682f91522090422e823b05cd117634584e9032a16f422e8aeb249a016c5834aeb95d60652583c2b305cd2a761b08ed5262e09ba22ec3bf08ba25ae236889884830c8c0ca88ad01821a8433187f1153a08ec12082310ade255432e8799072634044b5857e953b05145488323032a22b417c80c10fe22a741e383bf10ce0d844e14a9d832a16f454e8aeb8bee0b9a54ed24d00aa09da22ec5f508b92a460608cc10fe2186406881950bde16f445c83970d1622b419190af246218dc35e87330702254411d857e8647030419192b9032a17dc456857f85f2216c2bbc5c915d50c8e0ca85bd0afe15dc32d855b0fe229c40608683028e0c8c1b0823b21951fce34187f10b7a17bc84c91890cb6156c417863721a6051c7be86bd064518661b386191cfd1ade35b91a1153a1fca35bc3c10d6d0f0e1e18dac915b06540608e832572432a060ca910182065481088ad14cb29942e2917e8af708fc2bd4925866e2492548ca910ba217140608195115a2ea2548ca910b92030419b8bb6952303049a280c1115a0652532cb3d0b922c2a42dc343066e29ea1e9c3d314ca0d1c4d443d3868641d2173c3d30b8a174417343d387a6172442d43d387a62cf24b5c7f10b7a4bac068808703f20e041898274915b198c3f885bd0ab2097c8bd8729264e325c4568a7112d6188a538c241046200da4b5d1a116ea2a42456c25f22f63f3c90448238a0622b22bdc7f10b7a15ec411855b0aba169a3f9c6630fe216f42bb86a50d5a1fca35bc55907921ada456c11f16c51ee623084d7229903060ca85ef0b7a467c0ca85ef0182111c2bc8a550fe234fc359cb6f07051a6622692028283074429a40c1832a17bc06081410d3217b42bc87b90d663d4a3dcc5bd032a17bc8b7868b0fe212ec260924f248e140c44c80368af316f48b787f105de08fc8598579060a156c2d392648d6705042f68bdb0d16065434c80c1028217b42de85ef22de1fc42e487b9249e491c28187990d6600da44cc68924a91ace2f7868b0f72493c0a386b3069234423dcc20309d204a447988ad1ee61e1673e81e103ca259234cc1950282485c34c85bd14aa1dde2f7919e8d331fc42de82ef0d311ace7ae851721a6345232cd089055d05060a080c1032a17bc3f885bd22de494432c8147006e20bc1df90988cb349442de85ef22de198c3f8825b133e42bc84c445d8fe216f42bf83bf0f1d05060a080c10d1606542f787f10b7a13a492783c308ba4ab42bb90d300ba1bec4178f7d028e1a241918d3f1d5214a218bc3890fe216f4130d27912160e0a0a0c1950282136c9254141832a03040a285ef0cc61fc42de814104b642641e3916f215e267a12dc55b23c105060ca80c102821a2c2f787f10b7a09841df83c70f3245bc8eb803704b6342423690af24822e0a130c1450d1203040ca85ef0d161fc42de85770cb2196c2ad91d70646096c8698b8303a2279a0a0c5bd02820f1c1df8a70828305142f78577248a0d743138d3e81831a2c0ca80c122da41ec03085590bde198c3f885bd04c2050418b924f08c220d4958921508a10986060916d20f601843f883c3077e1e640a084e90982098495886b3242a1f9a130c0610ab2198c3f8823112a903068b6907b00c215642f786630fe216f40608261062e493c23088350c3e4ac218bc6870cc60f341cb84e90e52157c1f08317095d09868b6907b00c21a1c2f787f10b7a226413082650eee493c6d580368eef41ec34387f122da01842de88990ab217bc33183cd072e0f8468c922f160e14d41898e48818345b483d806107860efc53884e90982030435992b1226e1f9a060c7f122da41ec03083bf0f32198c2ac87b90b7a1a1c64b89550eee03043c2861712d6279a538c7f10f320514684890d06be29c2297c68306d214ba5d4c33717652a6654c8a92917316f42f888b90fe233044f3c44b01a122b645689e6972743f464b4ae1868223c2543c33b13c9273e1a289ce94f30cdc5ce4a1d86722e720cac195143a0cf419a8ae125a20cfc53c4a1d943a2e7419b8af325a22a1a5bfc33d168122b61a28af4832b06542e785c1143a22b25bbc5090d5d2dbe4858388943b0e0c1af835d14392d269808b4917612d9e23084b8969317042e789fb06762eca146c035051928763f88a1d01a12c1e399838094e31fc48b380d0910b118c285888492d705241af917321d1230e2e78986891b199432f86a709191ade3328503106916d61b380d08513) (ReplayFast.packedGroup 6 0x27a2545c5d9072d2a1e1a0833513a529fe1a08335138d29ee2f98d5c94f335844158237043648cc95b826d02de0e02539c5f9014e0aca4a5c5f91295257602b8051269209b2423c82b046e048c4239349015a038c1c445bb8d0a196c2dd87a4929702a415948af846e086c91988479ac208dc13681db07fe211c0629336910b104c44248a7a4463cfc3f046b7875e0eb44a543978be60e5a2bcc5d910c60e241c185310af118561c185d90d6d14c672c83630a6115fe1c18389038617642bf83750c2a102c1fe48a38986133c4ae4815875e0eb45de4811a5c2097c34389b310c216ee1f085ba8e532d3411282ef0d0e097c190866b0692000425d85450e52133c40a8d4b102115165a6822f25c2445444f85448e53229c6a588a28a8b4b84177868704be0c844d9886107c238ac995904484fb2d34912825f0d0e31e44578aa3177626cc534827d0e5209ac2a24a6985de1a1c12f83250cce051c8e9879094cb199c039889c94c7218c03988548b930f842e44a6185e2169c2dc87a4924f1324267892693ff19bc34687e10dba464233fc7a513fd116e33f86a108ce199c18083030cbe08f422d44678cba119c23288548423084489d4a1f943e0d046024a539e6e0ce48914a17942e4ce24c6ca5313aa0ce44c64a5386760d1c53f4a1d94160d045fd4a17866a2a1a504c5ff1fb527fe3e2803110a927ee090885c93b732fc65c8cc712eb18247ed45c1847a376222ec45d0b8225d24d3cb4b19be1e224bcc9791fa926560c98b8093130ae4504497d965a12fc5904979866e0cf45cf48c38cde19b45c2485b89da3ed241dc33d16451ff656282708fa3007c11692768ea71d4c4c4833b14f51d4e1a3833913a11d3e5b0834113751d1e13b82750ffa0b441c146b3868e2a0a348c4691a9e13fc5f0906d096d072699f81c9025e0c0a30bca691add172632e82f3157d17162638a168b830ce44ca445d868e0cec52943238d662dca108c345217900961a188de80031a2c2de8001064611743ab80250002117410885c10b8a38f22e0ca9b0672185a108c00108ba1a2c3ab83230b7a009422e80010ba2172455e833904211176191845d0b7a170222ec32308ba00043488b4888bb0004191845d0d2303042de865990d208dc93d445d8b7a000422e83230b8308fc984865b225d11762e485cf14e628ea191c0010646117453283450d21165632c82ac88bb11742f98323000216f42ca85c1233e276a191c0010ba217241918b3d066e0842191c001064611742de877688bb117431f469193f617144ff4617842217145d9445d8002172442d8a60864717242e7897c80030004741832285cf038c157400185ce0004060868b09ee1174000863e8ba72214693457b90ba2c74194432380020c8a279c5f917010bb65aa8b8e80030bb474182ed05ce000422ec7f10af63434897836b87820bc42d340018ba200041e942ed800217442e782ed269600042e885cf179e00042e885cf0b7a0daa176c0010b9e1172000c2e700020bb42f980c10fe216f431b8617089a0f0c0684397872e0aca1e1c52d0ea50bb60008e8300021d1c176439783b609da176c5cf00020e5c1e185f305da132456f42ed8b7a030417384610d0a0db41a5866509e61f44732857f0cde49d434882af0fb2076c3a782750496460c18782ed15ad13ce26d905487870c5c000c3c309e60b9c06085ef22da16f4927907b0fe2174c2ac868510ba1d4c69f80010a5a185c1ba92b0878713cc83d823f14aa13cc17385d3018216f42ac83c3245e34fc30b8eb08a5f217419483e1261913ce279852e8fa32d7c19a8b4e89e7230c1738d5f0fe216f4279838903ee07f42bf80d089e70b9c6af80c10b7a0e241c181c307fa15fc30a837485cf0b9c74187050fa213cc2e8883b066a0cfc53f483b95160ce45d147d185ce1f4441d823f06020bcc2de91a1060e017c6b4812691733c6c1ba483b8fa213cc173823f0b7a20ec7ce48ad847e4d923e8c63f09e617441e944f385ce3a0c27945778a121412279c2e720f608fc22cc45906720cec19b897488b31164529834512f111661a3834313290dae2798337166d0b9e17380170b9e17441b584c3099232648f28c9286d70b9c00b85d10b9e16f41b58397128e13cc9a543978b7a11621b5c2e7002e17442e7868b0fe20dac4d38ab7072e371455b8383179e454413e904707121f442744397979e0cd454a8c1a86d70b9c06085bd239e1bf472c91e50be214cc2f6904906d50b9e060868b09ee0e5c2e882e7266a2f3a173c57705ce1d1e2de8667046e21a4924830085cf15dc1738b6b0e8e31ac2e88cc7062e3faa3a3c5cb0b9e31f418b833d16b50b9e2bb80c10d160b9c1cb874709ee17442618c988e8f0e5c18b88ad0e8e130c19e8b20915b30042618bee85cf15dc060868b072e22e417384f70ba24cea173c3970aee22e417385bd0be622b42bb8397117229e45b642e781820b9a45cc0c10d160c5c27b85d1128d22b65318fda8aef15dc1cb80c10b7a120c3f9c3830712070c35bc3750aff031412e91ec8907120c889445d81821a2c1c385d108b915de060868b070e17442e785bd0aee11742bcc36d071235a40f983750c2e0ff22bbc38301821a2c1c3852f8b9e444c060868b070e173c241c33f1439117655b8339179d0e5e06083678d16173c27b43238182)))) (q (q (ReplayFast.packedGroup 6 0x4337848308be1a343f086dd0fb61e0c23b8d35074e1eb423e465984fa17dc12587e5047e1f1c1e483c11c4a1e9442a4483849609f422f88af0511092e52a8483000219bc34687e10e5a092c13e459791ee28544ac424b84763a0c35a8341067a25e412589a889072954000827d04763a0c35a866f0d1a1f843968597116911de60292c7180509f613e88f1090509f6000847721221f8436e88f112b6117c32c827d13b628249638cbc84fb256c22f8659134e256c22f86590d1609f423884e9122d19664ad845f11e211dc32c8341147625d4521465992b608dc2f982b310d2117c33388f104fa1a8437086590032005c84887db0f0625745a58509256e0c14083880908fa0eac642495d88e20f2c3458203070e13a480883ab1439256e4788ab508ef09f4000866f11e21a343ed878315322794498810b08fa11dc6048bef07564cbc5fd494b8cde2422491c66f1b3a0be2484cd9d002d23c613e866f00021a343ed87a711bf43e417c427d84fa2e5a370c6a114bd09f613e8289142e0004370866f0d1a20463ed87a71c860e9c45d892305f11b86000866f0d1a1f8436e845f0dc2306446f8811258e306a46fc66f0d1a1f8c39c8c0f070e14fa370c0010d1a1f6c3d38e43074e22ec3db8cd30fc61ce43f0845f0cce2a6c1d988e523f2277428985f90dc2423c43486590ad209e42fd8cc307f621ec445c185001109f652a8aef0002222c55a866f0d1a1f6c3d3868b1c86214c1d3833d044a22ec13e82032016237c53988f11516115a478c6b50bc9237e3d3832d111b47e4576452f8d0a118426b852e9117000448482950cde1a343ed87a71526214c112888d15160be44458aed0bf229cc4a583ff132914ce29980d0911b1f6c3d38853044a390c1d3868b111a1f0c35a8b1d05f217948699069100e0fa4782488d852a1f6c3d38853044a1ad417c8aed11171f8c39c87e10dba1f6c3d391f9111a222c60d8f350c5a17ec2ff86030c6230743c48c0f151214fa35ac5f30d6922d65938af6915f177c32c46cf8d9e09b236fc3071a6a041c1d386de821f043c4fa8998914b0d0419a89ae90870d0419f8976905b0cf41a0899290370d0419f88de8d6b0ab415986cf0d6920462f98237056619942878d5d21c60db48ad80088bfb27ac0f48a348b2f25e4125c55719a217f413c85970556092c35a47c79c4a119c8ac865b04850e1e1c389631e3e303a2f5c0d50bd51ee632e8a608eef177c3bb425b8ab2096a1d4c4bf07511e3e26b895a8abf03548d3402d805a157a394c1950f1d0f0e3dc83c2881f143420741958ab60652384c46523b91a1e0b88485025108ae15c822a8c770374976462385de2a322f5c047164915fe0dc85ea8af30104977455f803e229228fc1b30a3d15160af8708858b037c6c9400b858a002a22dc45b1565119e70788b4870f279447881e9145d09f61a08f151341046e08d827d05de097c8eb427d88be046c6af838704fa35a46f6833908b7482c54b84c9154d0e1e08d845f0af21704431867f07c21a146af800104fa211c2af857f14a617547508faf04ba459c4bd862284fb046c22f85791ad229e4227411b88be046c88a827d0bb20e2486f884884fb046c177868708be097c192911501ea0c841b0902108b612ec416898d0a8a1ca413e84cf1035046e22d882d023624041a38339138a130c4e4411b88b612ec08d83870ab2119c2ea91b288cf08fc7128d0d10c6119c1e488ae870f1a2c49383868237218c233885d25362ca408d88ae88b720b422d863b0f8e1a1c177825f16ae2d323e6c7cd06491f1e416845b0c76294c2af8847000215fa31dc5d50ab208fc8d98d0d0b77017c4f0457f8d16159431d83868abf29d44e483391301116e416884708be0004342845b05de097c8108b4d222a0c84529822506c24284335884305de1a1412f832106ba046c53489b310220f8487d445b905a211c22f800110c615fc4c6895d044a08fc11e8a5310a642843d3866b0cde1f1c31685fb1316116c3d285bb04ce157a4c5c9c106762d624aec82d08be15fc4c6886308c21a14423866700020c0418386570cb60bc42d383e1261a121424388ff2082294c1fd895d26823414213841492bb15544ae833b068e29ac4ff8a8292bb3e9c2ff89d906722642421d2c3108522be342930d07c2298a423c847068e0ce44e9484794fa0cec4c5482d88be20ac11b895d13c220ac09188af108d117e4168a6d05121a2c741823725a228cc5cb84c308bd29b6144882d00021a2c741823725a228cc5488b97142e117c31dd2ab0c76439a532ca65098e130c4954a65925a133c5f4482d905a0a2247fc5d5234120b64728a911d06285c47f92d1046e00041d984cf12462a6c54e90a50cde1f6c3f087e31b521edc39c83ad19a627742fc86e11516423a370c6dd099e0a5479a86e10ad218c429f81b30c06037c0f1882d2291248e47284cf06820cd49a68f5f139923fe47f8b9714ca131c472c92306820cd44724a65972e3a0c50b92d100021a2c3498aa30fb523fe96882371d061a1442e84610816389409184d7261a0db459483e1079e4ac42fc87e514c9239e473834711fd26c64d8834714d92a8e7178386953b2d1c19d89b09247239c19d89229537278c19d8b9a915b17544564a7f93ba1e045cb49dd94fe2e5419d89dc95232a1c4f4cba10676) (ReplayFast.packedGroup 6 0x40842f28757169a08bc95c82ef0eb641fc14888470c3a397208dc11b11a90c8e2f6866708fa4db41c48383168a112c19188350bda11f45a2838908964db487987ad08fa17b41ba844b168a225c471874710c216f411285a908b6235419c8dec8b531e9446a43758bda0dd423ec7c71c0211f41f085a9060e0c0c17987908b5311f42ccc6670cfe017417f822f116e16642d482748cff09dc2d1826c88fb17b447188630cfe22742f88ff107120e0c0e18861045e08f445683030cba1944179847d119e2a5429a48ada19223241ad889f21ad2276431867f0f8f1f1c180912f11a11f1e1788861047e1d3a33fc5ed0cfe0dd62f88389070617649aa81c304ea0b441ba467f8d0a238c2f6867f045e08f444e83030cba196c179847d152a1f1c72f825d0c291f1e54a88ad0d0a4dac3e38382913b1a1433382ff113e227408b84e9261919fe342830706021974179847d023a19fc46f840f152a42da471c5ed0a264db42c148df91be12e23d2cb8b0f49237e0b384ae91a308bc3a7c5e50e9d233e46483030cba194491448c986b6432425b42138d120c94109899f113e2da412a90d28dbf0d6c931814a8a83121c93543e39e160f8c2a086de918b17bc85d48b9996636ca45bcf81119200da45ac9011552131448248af89161ab42be485f9a2e22ba3d2c8472142294a128ce8b04a20ae48294615a34a0e0a2e6c59f04d9098613083888b770e240fb8383045e4c0c45b86148b2725cc2e6896e8b1320441c044b18b2612c22c3c7a50b75056681881591f89148e42f85228b0b16142c3858920d516168168585206d22be86f83069157017c1e846358c6a229685d87a087fb35a41c4838310c6242c1fe42618d360982446c42508a1218618082f10dc1215606a80db1e65210e80b8f3b053e408a41ac5f30e3e0abc00c859485cb037417291d500f120b60198021024d206e4f0830690230314067820090131a2c08d85e48f8f0b5445c4795807a00ec790459398e6164a3a7c27526060e0a396c0db03e11b8698283828c3f187c1c146df87c62312369c20d04562902348c42f170116fe32d83a48b77169c18145238a46416a085c10b075e420472245939f1a31f22c1c18307110826180830300ba0822291cf0107d24192122cd35048a16ec18344bfa10216fa258cdc118f1119e41787990eb5117e6c2886110690bf600b8b0e80e301c417e440188be02b499143c385a20ece16986c085fb229454e407180e22a42125c52305f90486316853f0a7618c46e782bd03664612038c28900e2092c1d9846702410ece038824b02420f0c2008b96824335cc09042b18132025415841218512092c03881210766119e70784b1023a045c23383bf0cfd12c612285f9060a12c432d918689630914707830511a2196c7a144019246285a1d9c24b00e204842008a170cde36741d94401972e0f0e289931c865b136c6be41218f8e270c56a40718512092c0908071065a0f0c33780010d1e1f6c19a84df09621f6484987e10dba1edc1a084bf0b0610045094583a3522752200ca51145a10047418e21149112fe25f89d487871ddc196c66f00021a3c3ed824b02420cb44fd8b970f4e237c50b432d8cde01c4000868f0fb6048419687a70e9d0cb65778aed0cde1a3c3ed87a71a762ad2038c32d0496048426f866f000201c42588b9707662774261868d09860eac00087db0fc21e0c36e83c3097e464423c8c0c897f499c3c4407180e20484369824a89631424293869080e30cb4090866f00022bbc57684b115262f6c261868d0fc21b743bb88b5232201c48b08f5289632bbc33780010b250f0e6028bf517fa4674605432d824222ec1d3824b13f600048f58a930bee0f0425884111aba0f0c3ca800882430a241968583049604841a083350dbe273425f8b96824332dc0908b96865b160c370872d09920cb2370c5830dc213245ed47c7866e3c722c1c2890b061ddc22745838512160c1258001142e19bc0908a7e8b0719bc00085828da71b4c32b8d608da7199c2f9882b046e3584459811d0566117c05645558aaa159c8bc86d28f5b22ac11f865b1e611b7e1258121824220aa32cccc90565160e34687db0f4e2f6c4468a988497092c4048935068223d2125c6590496247c1a088e28497092c26785830cb31b7c32c881b0cb2239c36fc6590496133c467465984961a2c40486590dbe0d0470646df8496299432cc7ad049612ec36f8659048a383c6f487c706d60c0232cc6df101219bc00086590d1e1f6c3d388bb074e390c57046598dbe202433780010cb11b7e404824b0dbe0d0447784c911d1202612584cf07651eb63d68e988fcb0d0419e88e08f5b092c2678bda8e9f22ec1d38e4315691cb61a090868dc32bc44f146598cb224c236fc92f099224aa32cc8cb1b7d120e0f085fc88fb13a455f44779ee2277c496445f8be6031499b82ac8497092c4de824b0cb2092c23e847708be00042418b6116ca3f1c3f086dd258d196642189b089071a4c3f086dd06821d3c96389be88fb11dc22f824b000222bc54e869308fa1f6c3d38341136a237c4dc447d849611dc54e845f115e00041a08811137111de125882d1ed22b22125c24b150e092c4f4427da1fa413a125c2890002120c13e824b08ee196422f83410cde1a343f086dd047e1b7c50f92c7143511de32c827d0496)) (q (ReplayFast.packedGroup 6 0x35a440c850b0bff118426d8689028a46f22c9c4611a160c342c945dd90ba4a6c23084d70b272c7444c81248b130d742ff43a7874e0f4e2fb82ad056648cc9a143a780e617441d3845d07a615c41b08edd0b1218821e9c5d125d60e9c22e800100e61a241e9457195ca164c6dc875287a70f4c1b08aca88bb177c4a88450874f17440398001074e17bc2fb838306c20f4e1e985dd08b90e9e1d3857d0cc6194c9ba44798a1221d21d3c3a70bee186a1d3c3a70ae235a43c687f904ed0e9e2e892af00e60e9c00086630c2e38c43ed878308f2117230dc2b3194e0e222ffc293231e46021a9c35324ad11e6108834506860dac23c45ed868a0cdc4d7447988f2260a2f4c63f098608422eec76f068a0d0c1c1899106923d522e9cb1d110917461a385f705662efc74186cf114117360398ae4804b009426382108b8317044cd434780e61162012c347068a00921a3c8fd068e23822e4c63f0992163e2c785c5868e0d1452e45c1868e28922dfc3451425009e0138ab08b770aec1be874a8b6b01cc60f45b1841a08ac37145a9855a331406282928b4f228c62484c71291166689a84c70c721e022c9c5930d6627622c9c339067626422c3c7970aed11fe23f865e8b070da42da4197832e3ec42594117822e047401b4577a1aa2e32242c6a11be61d42180c3630c350a265c484cd0b89090e2f980c5059a165421982ae8467090c18082330b0d098e2818b62847b17cc9aa407380e619e4144420980b60aca039c289040a08f40398b4d047a01cc13182890cf615dc1044263843e0a2211ec2890cf61f2485a90c315fa1384242826325a20bbc2c1823d04ce1f340934583969a098e0588d670512430c2708afd090a4bcc33d826310360144136457784ce3ad216bc26505ae0ffa1d9cef71eb615da104c07305de0824192427d88da09f2131c26326060eca29ac86b0f2e158a144c28901620cd20e5d21d2256072c362428981620a2496880708a1b00dc44f80f509651216415828888f704047bb42d7a42a0c820e9c2d703a510de01783d11e21103e074826c88031ae417c43fd8cde1e021f1c5d105f10ef68b885d28247048c1de81e9146d0ef649c812313d90d062878d55061a1ed219ac341066a0cec4f6434193ae0d045d2438590ba0f2a1a7c513089d031e06388f8851f27cc14789f8860f24fc1de894285e73b9c183900085e302fc22842eb8cba16fa11bc59d0bc907960628624830f21045158cb48137327c2ff8ca080e70a240398d610cae2c1404d40cf8b9a09da04dc2891ac2194432b865d105608dc33386590136332411f409b818a2e42039c289105601cc11b8d6105e2194432e85c1030e026c0f2886924660a4c13680cf02e605948de4245886e0aca0f2c289046e061c5398456830f01cc14482371ac21704200844e82af055c0c38c9a8137026c207802b0f89061e1d583af1911055e1d683af1905048e0f181e11829031e4b481e5127101ce28680728117048c2c9407380e602c406380bf03fe0db41a782eb0116025c0c38157123a201440088251015061e0c38073003600ac058836d018e02fc0ff8817069d01ce03982450512358411b882b0cba1944179882d157e19fc869424580e6061c144854d030e36d44158d610cae09141fe80b1030e2c1425d838506da239443290770fad0e161a584cb211e2e5c23d89dc86d71a8c5bb41238ba2173c4b64073830e143c1448d6110561974328812306d6122c039930c86d7135c0c3430787d2400a0c3c0b104060dac05f8e1b060e0d3c175808b018e080c29a83e310ca3b241c2887f030e221a1f1c805067620021a7c08b012a025c76c891d069e20021b5c289046e0dac6b086570cba19441f183fd0bd2113a1b5c2891ac2195c11b865d0ca20f8c1fe82f11056169c242836b220a3f0432885c8890b0a244158d610cae08dc32e865107c60ff42428d610cae39d4227450d81d20c1a1b5c65b0cba0dac457447d90b224aa1fec2370d6a176493643e38cce0c1c0ed80c5047d0dd670384e886531e14499428981620a2204dc40f0a1a026c01b4323837a3fca117cf05201605547e940b1845e02c43c68d69060f1f9c1ff8051060d08fe93a82aa845f08bc1c480b121be217c183826b07f908be37480b084272da425a41fd8bba3ae20e4cc930756321a08dc3ad075e3202058c61f0236199c0e48d6907124b440fe88c50cce22cc34482ef0426188c104803308da0c949b180b08427135c45d8797065107f60e4868905de046c0fe8325071235a412f82130c4600cc236854d1131084e33388bb1bfa1e5c86941fd87060e240fe8d69169a0bbc6da8209063222ec3ad856f23da202446a41c98236084c1c481fd0cce07246b481f7168a16ec31a91ec83930c8c11b8323023620746b4838903ee1b7c0e483030cba194417982f1016236d411f879107c21d3a0e4c11b103a0c8c02e8d69071207dc36f8db5047e08bc44f874f0d0a0722191c11b0427218c18086510cba0c1c1c4886106b607262cc80b08237064c08d8e070b05046e19192d106461a2417792e1222a2d342f68667023640840e483890fd6432486388bf04260c9401788dd04ce434c1f141c982360c8c95c82ef25c244545a685ed0cce408411783751726188c2d8814506be0724700868912aa227c83f8ca926e246f21bac11b0646) (q (ReplayFast.packedGroup 6 0xbf20f3c66f158d077e2ec826082430004012822503be17b4337812083bf00044c9866f004a0894090c1210d1d07260128225244604863ed87a70ad60eb417c40878b520aca034c25f0ac500960398c1f074e021c034807303ce0c04012916708b20e0c1c48365076500960348025074e04844938016824301a40f3807308b208f40e480692572079c0398459047a0a54012837700e62b7c57281df066e0d144148827024237220efc07303be4244149cac70676264a0f3c069074e1a2c0f3834722ce0e0c17d83630be6181c3e8829283cf01cc01281e715be1334144c61f083d079e0008069004a0a240398adf0d020d320efc7e30e721f8436e87db0e8201cc20f86db081a373c21086310a7e0af40f181df03ce207c8a4434d95ca1a4c3f087e30dba1ce49b74289868e00941449322851f0cdc22e428981ca1142043c073140501a60348073074e280a034c08700d20a242648fa1051d0c1e0f985fe8513021c01280f380e62ccc51c408780d203cc26484bb010e00941d3830705f238e414442fb8bca0bea183c06901e6133430f828e81e70a3c0128377068a03ca17dc27704de2efc9a4428f80d201cc14784c915550a3e039802515bd0a261de85fe80d3000403485d300d201cc125c9ad06762ba2034c02506ee0a2419b834500d2092c4e3834506860cdc71887e30e721f6484987e10dba1f6c3a0866b06ee1734210851b0a7e18c431688270fda0af48af424b804a0ddc144834500d20d0c043824b12fe4b0427a8a06851301cc20682891c621f8436e87db00e61772144c08700e6009412585c105122c52125c24b0c0e118c991424b9c621f8c39c87e10e561f6c3a087a700e600941bb85c5049618fa144d2c10bd107262e585cc810f072401283a7010e0a2430d80250392021c1448377066e0d140348df90752271a043c5bd010e1142144c02500e61a2c58183a7051e2cb459d8e310fc61ce4675838883930a2417d80c103910bee0398129004a0e9c345830700e60a2406082fb0cd60ec2183c97d1cd613a47ca428f80e600942e8428980020c1c0e4c02506ee0d14034868b051201cc1d386930fb61e0c0e48e6b1432282c7b383ab051d07263458025068a0a2434987db06ee01a41a685bf0392288a1a6c3a7068a1a4c3f187390fc21cac3ed87410f4e0d34502824b13e50d3634987db1eea38bc1474307800201cc5698073004a0e9c34787e30e720c1c596897d122227f44d1430780e60ec2176c94d12a60eac4a142ab8d6e0c1a108cbc91a8a0d32012cd69004904f609e812c804b084417683a70d160aac01282ed169a0e9c4c34025804a0bb45a683a709ae15ea012c21105da03045a683a70d160094155c3830f1a0aac52b826c85572efc1ff82ab003e2f92108c2ed169a0d9c22c40258422009498c863e86cf181c1c183890f1a1c7a17dcb2b163626b42cc891a85db01cc17d8659074e0bb430d83e3166d0bee17683a706cd0bb66b482fb05da0e9c29742fb9ad20bea1d9c71f0c790ec61fc8adb0f02103217dc073074e280c17d8337068a17b42008df907fa271a17dc073081a107c3c58ada85db0ec46b48073074e0bb42aa83b30b121a3c3ed87b708ea0d1417d8a3d1476282c8a58a2685f70d142c4868f0fb61e9c3ec850f0976171c17d88528b8f291446587b288eb15540398ae305da19642c4868f0fc21b7420584748b13102c5c54555876235a403983f9080337e4263861e87f3107c2638ada85db01cc32c83a705da1a3c3ed8401128d0ec60398659074e0ec4461868d0fc21b744a383f9068a28ec9638a3c87f31a343f086dd166a4b1c57143b18cb20e9c1d880730d261f6c200840b0d261f8436e87db0f4e01cc2c4834507f20be217dc2fb0aa90fe61fc85c723f228321fcca4d07f229122c4c6930fc21b743ed87a715c64644311447588ea1622200c7a70cba0d145238401141d197659e8401162d0ec603983a7140601cc34987db0f0619741a283371bf20ec44e3465d95b61e0c1d8840c810f021c13b465b81d2114a32cc6590bb20d1c2f993231ad2076c3fe4659868e35a435a46518fa24aa2232c03312d50b8e23282e28a6314c437e463980e61fa231ac3770f09032e04b80ca8c472c6c5a086b905f9180e2a68e708b8b1714034460187d23a5a090c6931d6e1f843f186dd0e720484316853b0a7e180c30081b31509174e1a2833713b115c619b8bc488c70e241c180e30e3d0ece28784630ba60ecc2b841c98f4e072230fc3451e19186e19b89ce8bd313d458945dd8f4e2b8c8fc9191161517462068adb07522b7a23ad19115c9107e470833b120d10364cd833b15b10ec61d884750f01092e35c824a87f31814316424b899214ec1d691f90a32107c20683f883930ec4125411b823607222e4c68b247516269638b408a13118426d894488f3143c40c85dc88bb0d144e3434d8d12142423c834d16110f4e48788ec874f16d42e892b907a616241d384bb0ba201cc2e485e908c21a2422e85930a160e0c1c4835f21e246f4073831904d917a603985c90b12174422e85dc8b930e9c0398d690b9116262f485f7055a17442c483828bd30e9c03985e88ae3174c68e43a78ba20e9c22ec5d5254d0e9e1e983a70ba201cc30d857106c21a0c1c085dd10221174565457180e64a7c2b8461b8ba24ae42e88e39074e) (ReplayFast.packedGroup 6 0x39479d803b011a03ac7fd9025018602fc7018e05029a0584983815b090640c47bf80f5093e126c8168421206606cc0ec807d0dca1ef48c682c5099a25841eb9029204640ac1c5831d0446017c01b41d981d23bc40758ffb02c240c4983814d02b63dfc24f80f51c2a121c0398c2a832f03a477880e51e7600ec07580d3032e076481883dd206612ac70a84a100f6138e24d9306894312ac816844307ba40cc81282bd01d23bc403280e51e7602340758ffb01a61b94250873d035a3fa2255c1d920620f74252c49920650f760ec9031032e409415e85fb01d23bc403280e51e7600ec04680eb1ff6034c22281b3106e47dc3de83dd1c2a496c07480eb093e4c1a1eecef121464c1c24f83dd205907660cb902b204a0af40748ef100ca039479d803b011a03ac7fd80d307e604ec37281d9206611140d9873c83b3034c07480e51e7603ac7fd819720563bc401d83f302760764373858b204a03142508fe90342157c0509023052a3352250c6e5204a0af40748ef100ca039479d808d01d63fec06984a1058a1cf481481af1f8a03f46e844a1888610fc8168b53205d0b76903893c83b31bb48e086e70b161ef481282bd1de2019480b8613082e0a1c1518f7f083a068416e902f1fd2076407b88370a4211148194197a04a0af40748ef100ca039479d803b011a03ac7fd80d31c0638140cb902d0886128481883ed02761b9437386ed231a0b1439e858b238240a40d981ad035e40cc7f48fc5094a405c14382a30f75129607e80e901d602fc252886f0d120c542718876894b03f405f84ab094a0f5c1c5893c83c3023477880650e7a1d1491c858b0076409480b81e124b512860758ffb0942171e0d981af2066171624d8fc48943065c8168443204a0af40748ef100ca039479d803b011a03ac7fd80d3018602fc7018e05106e48e439e87bd0b161d1492d9361029a4c1c24181e11efe125c2508147202e121c86a887705fe30aa0cbd025057a03a477880e51e7600ec04680eb1ff6034c0cb8499093e40cc98384450366496a0cbc39321c2409415e80e91de2039479d803b011a03ac7fd903102c2065c2548fc50b8a10fc8be902e8b8b06bc069925a832f03a477880eb1ff640c40b09025057a01940728f3b011a034c06190330a7211140d9884b1a7a068427581971fd1120e7fd8ef1260e056c3eb8f7e869b19dc8778a8f0d810cd66ad8d590d5d09168c98382832b06545388728821f043c96e421b8cc617dc215823b0436091495643298906259a0f1c1e30651086e2e285c70436178419a421b8b8a157411d85f70562086c2e3834d00e1171e2ae88a117ca0e0a10dc23b0b8a157432687510435171611d842b0bee198c1229158899705440134245848a1aba215c5f70caa1a8432586530cae1a8c7418777047618742658185001210ac159457d97b20cdc0398b3e8997198c2be86a50cbd0d2e2658121069517062b983ca8b7f1bdc1a1860e85430e3c20e8da70542028a2d4c487185511ee57a891303d22cba080c10108f5166600f92988123024455645898c1a10222bdc4e923e90f764b083dd20c21644815456b81e213b42bf430f8ce60c3c3a69108848f00047924235848e08d401b45558f2a01ea29dc79500f1038e07190888a5f01ac049843b23f9078606f82a3050e078416e41e3829a39f431a81e31821120e2fe81e30906304a28dc0610411140e77f8f0309da3b9227ac2a51afd118e23183e707ea3baa10ac21500e60922271c4a509564352266c0d926bd10962128cd688eb070c0e28f1288c7403c1f78ee888bb1114221906684570ae41158cfe88b300941b44437806200741244421a05a1104819436f81820dba206c5971e821814479440199ea0aba1fecb1d1d090b9e1738594869b08ec2fb8e83069a0acc054882f230e00da1dec68907790f0628784e31046140c1e0848a820b0bdc08243c78a761fdc7d2434d803a00cc0a3846d069a219a1dfc3bf078e1e62080cf2102020a8c7c2431d892e0c721f1c98f021224121dec2f724a50ece0a481c522e634521d8cb1d0e110eae1d78b1087530bdc07a836686d33f94573834513ad0ce61b48a6706722b9a1b4c34315010d9e12f912086cb017412443639f062b8a082c46d02090d4e04c8095055d0d36486837124824d4a19dc36913cd0c8e12f868909be0514904909f09664534295894f11350c0613392330c0d0bf600d843685f701541e84293a3e21c7a0f2c1e508ad08f611e83231f6d08f60da81b91fa107263008eaa824304842e7856505f104860398121047a144c33281c908b217e487185d3049508f611e8ae3039215942f68df91296174a11ecae30aca08f456d866f1212092c0e4c073051e0d1c91187e1024217e479f8ae50392488c3ed87a7051e214c1128347024217e43db87e10aca181c2b482790bf6330c1fd82f91c8a0a4c44587ea85270d1456d41c9851e0d1c91187e1024217e479f87d921260a4c17d81c9161a26a20e4c5f9258215a42fd860924f217640e442fba4460a3c3ed87a70aca0be47228df913390a4e147834724461f8409085f91e7e111c572428f80e62b8a11ec5ed052504862b28120839328c44dd8a2906a62742090c0730392048414741c9881a04860008121068a07220f3c86b130907260e481210676009411281e70d1e1f6c3d3856b075a))))) (q (q (q (ReplayFast.packedGroup 6 0x3bc406d8421205a00541f4804100f61b948c68960802706bc97e80130e450be681b82bd20490b167f484bb008e01b429b801507e60a742f590a3083640bc375870d1bae3fec2a3835b0d124ad47a790ed095d0a7685180d5158107863148633204a40dc15e921282a301cc743411781ea01cc7e440cb856a034203fcef1002a01fa009d18d23620f5c009813480db01b40a880cb1ff605c403e837508ad032e03e8151265a3bc40658117205601b40f083f51c2a0b1481a85d721a6138441641e182a200540f080b1053a1384065429d88fa23a20f0c151019601b42708128823b01f420d841d245e412443e902e8197054408b902b00da005427490c902e6059c7fd8ef11f8a036c02080cb00f60be437291b103ea0c2408e812109e1047605881210539032e162815100da43247fd84e902ce3f140d781731de2036c08b902b002a01f47018e0507ea385481a84990c6611440699033206e409407c8445057a43647f481e1023a032a0f0cef101b63a1c7e481e11e750bfe17f8e8685f3010406d801500fa01ec37286e723621c0c3ac8013076e106c22842e988422582162c07d08ad054608b902b00da00548188d2f09820b14778804107e60ba4039807f16061b948d8834502a20be45004151802a29640a28bc102a10ba60368d2f058a40c40398b0306864a0422d42c5a06201b469784c1022e01f40b28457058a096c83e42c5871601b408b8d2f206213040b290df1ff60b1428b80731606005c63f83dd23ae2dc4174830f06a20e245ff43dd80da014403980f902590e2e03e806d022e40c422b807320560f941f8902d206a4d3c77e42c5a0621304815903321a218bc29c86e923ae41f40c3812118be0ebc64a41eb8a7236bc09d411780be01b40d3838b205a01b400a8031005600cc07d80f501ee43d47e28fe9036a1f548e490db0e4e0f7481884b50cf6130408b8b03058a3bc486f8ffb08623cec0d080d7067a07aa162c6eb002a0fb485182c487bb03d47e280f71fd200543ea87130b1601b487a841b05060f7427490c902e63fec77880db08622e9c79d43dd80fa380c70284e10cf61dcc903856d0ade09ca1d1c4b10c3a40da1c5c05f00da380c70287a9068203e485785591f010d060398fa2858b10c479d415182a23f12036c06d00fa11420e6d017002a3bc4812815f8546009a0acc0231de1054e0b2818c82333fec7e28015023205fc1359017204a105c37a86f123920b143ea83dd205105463ea8fe880db01b470286911af9008e1f68023214501b6289841b08e23814243834120564b9c778807d1c0638147fd806d07ea224c81a406d81b6010400a807b0dca1b9c8d8870300da0ed48168013093e1d647e240159c0a053400a8ffb02a63bc40a8903102b2057c7bf835b039a4444260873306831fac0c141cd802a3fec0a881531de20564818815f1efe01f40a681c101ea0732143c54b0a8e22ec230842f095e3be44368340839b07fc058935082a300547fd807d029a15341008e03040638140a98ef103823f140a88f7f01621a1c90c8a77245d054e00a8ffb029a01f40c6815325ce1f9c2a68201245e48648b1833282a705340c680151ff6054c2a582870926014403981cc850f054c818814d100e3dfc039810f099e36d448c4153829a054c4038f7e839b04a409280fb0915054e81880151ff6054c8678fc482c3380c70286ae82bb03d42d44015829a01f40b08ef1002a3f140a7838a802b0e8c81a81cd012e0584778814d00fa09ac40381db202e3dfc79d902502ba023406b81a50f0e0a1c81890290de2127c24d8957205a40cc210903700d606cc00a43a3829a01f42de91ec87171dcc7bf41cd82c23bc40a6807d07163dfc0ae903111f6126c8198f7f00fa1fe4815804b1fd2067c7018e050fce076c80b8f3b01ae0a8481790250f0e40a40e6814b07460c721c5c1611de2053403e877282c3075403a8161260e40c424f838a890701cc094438b80ea07540b0903109c61084816815b1efe4c1c07a80db029a01cc2d4902b1c2a0104651896085bb106c0124133834a04ca0ecd02f01260b120d3c073025904ce0998f7e832f12a47e2412fa2363fa2069c49d092a2c0205fd1f7251d02960d28abb101d01f607280e91e763bc403e8ab1032e40dc0748ef101d63fec0728f3b204a034c06280bf1c06381437286e70f7a162c09781a7054a40c40ec8f7f0716029416e902b07ea40d4319859d0c410b7624390af0726453c02f85ab0b4a4d9c24a82dc814b3bc4032803b011a40b470a842107de121c02f82c5099a40d48149023014a405c20b82870836068487a83dd9ba23fa2052c5c10ae6106c10a829501490e2e77882a5206200ec2a1838b205a38541f7805f206a18cc227841b082e029480b8295053615cc10a902287170a9424c9030854b0fcc1fb83ed205640d48a7902c834f06cc0d785c720663f1481883ed034d04be0758ffb025e06b40d78fe917c23f120d3c4a9205904ce0d08fe901ee04ca097d02501ca3cec0748ef1032e40dc03e86e70b160a9409790310dd61c340758ffb247e106c319844f0a6e069c1bd42a590e6105c14a829b202e088e7569022825f03ac7fd85c701a640940728f3b00fa07647bf86eb0e1a030c11181eb034204bc7f44223a04a03ac1bf8ffa83b31b9c2c582a50c1d01f60748ef100ca) (ReplayFast.packedGroup 6 0x14747fd419b9f8a06460098f7f01de06940218015101e1c4c86d91650b7e044208bc0131efe01f421481391e761bd437b858b011a035c0d2870b23921c340ac845703223fa408b849f0261064606b80131efe06940ac80150ebe11c43ea8fc502da0dd208bc0131efe045c24d8131901e3f1208bd02d00d6004c7bf801500fa40cc21081b32472203415a8fc5038e21f207dd02d00fa03ec0988ef1250a1144819811702cb2efc79d413181f640b40098f7f00ea036c09886e50dd646343868165034a3cec941932509fa40ac70a82e882cb01f42288159802a14dc2a181ed036640ca098c01326c23dfa07dd02d00263dfc00a8fe901e2067c0d680fb1de200f406d81590e4e1c943de919700f606440988e1482b340b407d8ef101b6004c7bf8fe9035a067c00a807d1baa07b207dcfe900fa4a14228903301f6308479d413380263dfc0cf80f1002a40c409987ef1de2054e09a902a8273004c7bf841b0852147479d408fa04a004c7bf80f1035a1c840c884eb00fa21f409c9037011e43ac816408f835a023c0358443124104e600a82d5204a02ec8144135872a015441e413380263dfc09780db25161514819902b0952429c81684eb07da11ba097c1ad00263dfc0788fc5025e3bc406d87a30a8a1c848158191026313ac853412f83aa004c25d817b1f8a3dfc0788015031a40ac3f7812791021c1a05dc0df0175045e29b807d022e3fec2a681bf109a0ad409381bd17ba3f12093d031011a049c06c9024824f110403591fd1a7a47dc2759291214e40aa08bc08d088201ac0098f7f002a01f40d980d7034a212c0f682b50e4e21f48e481c7101a3f1207dc0131efe010c046844100d614dc00a80f10372068c07d90310a9a3fec06b8dd7112a212c3928295056a465c0c8835909d609ec208828d204503ee0098f7f01e2110400a857f09d6429c815929123561fba07cc07d013214a481980131efe00544858ffb11a6037c0d98fe9033e13b40f68f9f251903d69498fc480ff004c7bf801500fa36541be85bb1e7607c414a91f303b21c8a036d0890049004e009806d01f222ec03f8fc501ea004c815830f2062233477883f3026903e608b902d00fe3f1407a801320560c3c818806d0a6e00547018e050dd61c4407d90e11176129c4668ef107e6135409390350fe203e2093c013061e01fc7e2806d022e40b445d84a7095203d47018e050eea0bfc012851100e604a40b1854e81f7045c8168013061e01b41ce8d5502c903e649e827280ff004c8158015024e03dc7f4812f01f23bc4020888f00fd03e6036830f0026049c07d8d55090604bc07c8033003a00ac0188117205a380c70290ab1b6a475c45b855909ed04be07d80f90066045c816801320560c3c8188e031c0a0fc41ad4127802640ac187903100da049c1f9812e824f04c4009806d02663fa409c8127025f04bc77841279ff6004c815830f206201b429b801500fa01d408c817f0dd61c346eb8f3b012a015c8db8cc5024e049417187b9046505460398124827304cc7f4830f206201b429b80150faa1c6c86d87170dd6134423881351de205bc241413580da005403e8e0521463cec8db8cc5160a3f22099cbc1117a40cc0de830f2062004c815806d0a6e00547fd812f1de2010408c81eb0dca1bac8d8870d02721cb4184837700e104be02888bb034d0466020813a822f01b408b80131175045e0978f3b0232045c7e24119861e04c408c807d025e3cec8db85f907aa01b47018e05217212da097c30f07aa01b429b8015025e3f1425b85270a5a151c88d8ffb02663fa2097c11900da004c04e84470a220c3c818902b07ca0054466812f1de240bc21c80d5087617d461280170b020e8a08cc30f2062005403e8cc51e76046481781351f8a23340ac4135823240bc21d807d198a3cec009902b083a0c3c81883e5002a2584557876d09d6436c3ea819b1fd1046603e8cc51e760f540368537002a04bc7e281190842151c7fd8133258a3fa2099d19b1bad04be1879031002640ac1f2806d002a233477890a30dca463494890330a8e073c9448ffb02660b1208cc30f2062004c81583e500da14dc00a89610eda436c38887d509aa3fa401280f702a1004e03680130a22122403990b080270c3c8188015026a40b49928f3b22fa40bc0ac8119026a40b48be902f08764c9479d830f00da14dc00a815321be3f147fd80d7002606845e484b70a5a04ba08cc135205a45f4817843b264a3cec046806b00be0c3c818806d0a6e00547018e0507da0fac778903502a6063486f826b1f8a01cc7fd9017204a06bc02282a3112a06847f48f0f0232106c43d865a82cb01cc9a7413584423bc402f807d07fe059409a834100da380c70283b70f1e10bc85c4221a64a3cec09a839300be0c3c00a8e031c0a01d48578685068212041db841b2576009c14a863904e6210c2d08099044200da1dbc05f00fa38143da886d08a504d609a838ba64a3cea09ac39301ea3f1407b8fe9036a03ec07c80ed061e40c40368537002a380c70281352392436c39386eb1bae3fec86f8ef121460fdc1adc77520690a860d082a0861f01b42a1830f09be127c3c78482861f01b4187902b09be4c9479d848700be01b42a190330a9a3fec2a480150a821c7409384231fd2140481781a109da23b2187c06d0a9a3fec2a1807d265a)) (q (ReplayFast.packedGroup 6 0x450c08c4081803240c4819808d205e004c7bf807d03a21b2c811808f2056012c239838f01023bc403283f301b6046437286e70f7a1cec38183b5083a3cec04a8529206e02442c681ad035e13ac7f48fb11f8902060098f7f003240c4047902b08e640cc046902f002a01f4040903701c214a479d8097083a1b1c0788fe88103023c81981d100fa1b2c00c808d205e408c2f3902b00263dfc81280a504d6405c107828505961d0c79d80811066106c5df40a5a04a408c046902f0bce17ec0098f7f206240ac239903507e218ac39a8b730926310a047d03303a201f43659023003240c40ea808d205e004c0478ef1031a05ec254902d0722029481a87f107d614a481b8e11204e161481283d90c561842052c1d100fa1b2c811826b202e409405290370c664caa052c0df041e023481780131efe01f42f387cf059618a41978f3a811f40cc0e8807d0d96408c00c9031011a40bc04980131efe005406d808f07da0a94816903709520b0c90d8fc4811f004c7bf803d2066074403e86cb20460064818813b0dce162c9928f3b034a157c8124019811e40cc046902f093240b421d806b0126004c7bf807d1c0638142a1845108ae106c056902b07ce029481a8633204a40dc06f82bd2472162c28e80191e7502b6819854300fa114422b808f093240b421684311e7602b43fc816d033502b67018e051de20fbc43d9034811f023c81940a5835e1712047c499205a023481780131efe126c94780d91f890236047808d014a1292046c0ad1e7602347fd80131efe0694057902b0096023c00a80fb0836045c7788e15053902960468ffb036602b479d80131efe035c047801500fa127c07a8fc50e2602942c585370272114206cd0dd101d0236047808d1e7610a4987408d815e023c009808d02ea15340c1930f01731f0c1ba408d813a0234057902b011e004c7bf801500fa3bc406a80d903463fa405c839b0932127c42690331f8a0ad407a80ef037a436c6c686eb088a45d481b883f206902e677880af2056023c0098f7f002a40b470a85550dca46348d889610172108440685c481b33bc406a80131efe02bc815804b011e00542a680d91c2a047414e40d980263dfc057902b0096023c9878499083640cc0ec80a2815f069c047c08f1e7602b603e8429015a0084209408fa062004c7bf8015008602bc7fd80d7034a0364819808f1fd213f4853902b08e64a247e280ef02261b1c29b841b0a4a1a041d0408f815e3fec06c903300263dfc0d2903101e206b409781cf011e1c2c97d813320561c9485391971111023e393808e815f0fec057903100263dfc00a8153026a40ac239815902c23f140818fe9024e1d7a081d1af073643840818b53096504d6009813482a7004c0a9902d2062079c7e280131efe03bc00a83e5030e063c81981a91d1a1b6481a84430c6640da0f3d03100263dfc00a807d02d20ffc02a902b1a1e34e20d4d02d071a004c7bf847300d6010c046801500fa03bc0c39033038a063c74683db0172161440686cd136e1c4c38d90230e061c5c10783b9225a134a0c7c76922ca06a43f74187a6524374948416182d240c40098f7f002a01f47018e051a8a0ffc3f384a700aa23fc34e848f20561304239893f12a61adc21390ba81b30fec05780131efe010c818801500fa380c06b81b3034a14e446b81ed083604d4393902b23ee4a4406c902c82b3004c7bf90311c0a380c03e80d9084640ac239842708360e6c8708d45002a11a40ac9033179a058422b85372176215c7fd40af9de203540574161a066004c7bf9031205611cc7b284470d2e45b42608187220e04846238c9507e614e477881691ff5056627580131efe005425484fd1f8a3fa40da8e8081b30e6c876845308a232941b540afa05e01f405784511c06381421240af8a6e40c40098f7f1de200f400a80790dd61c448be8d91205502267788089202e005403e8629088e18cc812903701ba0af46ed86ed2382484c1708f3b052a02ba044c57300260e140098f7f1c06381420d8431085e3cec04481a521763fea044c0d500263dfc01e80151b3d01de0098f7f008640d40448ef101aa09cc03b80d907ee106c81880a311820562044c08904dd04461e5886b04c502260c680891ada015481a8295204a0a6c81182150aea18dc81b862b0002293a044c29504de022481240d980c201dc1f783f7205a40c41c98d7a8143405c151902480ef004c7bf8043204a01dc81b82bd0c5613d203bd02501b2004c7bf804300ee1bc4050829501130a6c111407783d63bc43f88077011208ec812807d0222034442681c703363fea088c2cf1c52408a044c07d011204441e5842f02c1044603e8089031a004c9164089885a114428783ca80ef01dc0f58ef1204a03640c680131efe010c0c78295047608b405080170df204448e0862905c20adc81192370111063e8c681eb1de2380c70281e7085a20e2088c0131efe010c7f480f1002a1bd438581110dee1c3403e84570a6e375c7fd86d902d20cdc11e818e83cf01cc7b7818d00c21fc42de807d0cb6079c22885ef04620f041e688a9072640bc947902c83d716f403a827483b31bd48e480f580263dfc00a849f01e905662a681591ff5069e0d3842301f606e69878ffa834f108c83641a1811a004c7bf801500fa03bc0de8d8d101a0ad4389884d0b16) (q (ReplayFast.packedGroup 6 0x1ac814809126b23fa2048c2c106ee17ec2c080071ff6023481780131efe00540da84ef066206dc6c483570cea0c2c79d86b10f5e013c8a283170c3901ae35e9126809340b4046902f072210ec7e2800f011e0f7c03d87130e7e102438c80b300ee004c7bf80ef00d6024c81b85851c221834304903504d6405c0248379041602447f481b5012e2f941bb902906560d5a04bc007019a3fea048c08d205e001c7fd81c50e7e4394275819880f70234817902d1f8a003c047839108760f7c03b80131efe03bc03580071ff6024c00a807d15fe236c3ea828b061240cc7f49029012e14a42c2903504d6405c024807b08121de4364820f0e3e408a03dc07d012e14a40468e0300f5023e0098f7f01de023481783910876005403e8e030ed21db439f90db08122bfc46d87d505160c248198fe92052025c294807b9c22100c65986bb090901de7e2902d011a40bc0098f7f002a3bc401e807b00ee4a3a03dc07b00263dfc778800f1f8a03bc046902f205a0e4421d80071ff6024c00a83ed07de40c481a819d206e01fc81981bd11b61c4c38d873f0ee210241ef860d0103363406e902480ff001c7fd807d1c06381400c913d0db101ee0098f7f1de23f14046902f205a10ec00a807b2055003e0098f7f1f8a0234817902d0876005420d800f2056107479d8bbf1de201ee70a804b12c201de3b6877121b61bbc05a880c801f106c81680071ff601f49928f3b001e3bc436a84b70033151c228400f811a40bc00a800f004640c2007c1b9000f01ec00c902b000e023481780131efe003c79d841d0a3a1bd42c591c9010203d4816400f80f601dc00c80070366023481780131efe003c81680ad0a5e023c8e4807f1c29003e03d8077011a40bc0098f7f000e10f40498015093e3f14077800f2049023e03b80070366023481780ad017e14ba040c077011a40bc003843d0366024c03580ad247101fe5e5813080f701dc046902f003240ac003843d0366024c0098f7f2062023c778807b1fd201fc2758fb1014901fe818808d205e001c00c902b012610f40d98077011e3bc41c7851f0f261cfc048840680f703c40cf84ed25f62364946407780ee3f14812807d05760adc15e9029204640dc04c895680ef064479d9025056e01dc811802d04de0a9c9124077811a40bc03e82bb056e0af48149023206e03e429b8456805b18cc17c401981420064778802d1fd2071c04b80db00263dfc01e808d205e001c21e81b30126005403e80cb24b500b677880131efe0234817885b000d006600c808d205e001c21e80131efe06340b690310a7200b42b58fe8805b01540038517011a380c7028097038e03f403b902d072642bc870803724fa129c9378ebd005901de003818d02da40c429c807700320234817843d0366024c00a807d00d60fac81a826b202e409406f807f109640a415e8957206d01de03b903101023fa404b80a1038e01ec5e98ef080f70234817800700263dfc00a807d00ca00f406d807b0dca032c80340a183360e2a040c0772062001c046902f00263dfc276846f251a3bc4390818d239205b409840778032001c0d980150a7201dc0f680d7071501de392858b264a004c7bf80070366006429c80811de23cec307851d0836063402a8013106227dc03b811104d617841d38a00810300f409d8c8d06f500660098f7f034a0e2a003c1d5011a40bc0098f7f206600648188007087610fc816903701420204778803d02761b948d884a9026102060ea9033003202348178007087640b40098081205612a4052c0131efe40c423981d5011a40bc00a8fc502f603bc0ed80d91e750286818801300fa0a94778808120560fc481a883f095200840bd83fe81034b4c0c64007800e40dc00c903101420a9477880ad010240a40d8903303aa02348178093002601f4052902b031a05ec0e784a9136e40b4811934700d60fac9109035238209ac80b876b204902960039037003240c405082a51de240cc1f2902d015e3cec254819a8143020481481b1003240c4046902f0126004c7bf80a11de200f406d80bb01c102860409029015a029405080bb85764092052d03300d640b403381968143020481481b1011a40bc049807d24421cf48e0872301423cec02780ab052a07bc81240a18362004c7bf8015034a02ea003c081205206c400c903120660754046902f0126004c7bf80150592001c81580a51e76010c06b81a501420384778818d02f612a4816806b195a1c8c05dc0bb2049038603280e08143004c7bf80a51e76035c0409029059206c400c903120660234817809301423bc403283ed23fa40b43d181968143029479d80131efe035c003902b010240a416481b1003240c481981d5011a40bc049807d00aa0ffc0bd84a9205a01ac1f59239206a162c13580a10c1d03868a1813a814b001c815903300fa380c70287b108622e4485c8450800f020481482c903620064818808d205e024c0098f7f002a11cc0478ef1014a001c035902d01b202bc79d40d9883a1b1a052c08d205e024c00c9031010240a40d882c9011e3bc40098f7f014a0f9481680af1e76035c20e8879247102be00c903303aa004c96981da814b0064818808120520294056c0df20490296046902f012606c4164808f1de20e3c0098f7f08e6012c8fe8761076a024620d841d02c9023e03283f301b6) (ReplayFast.packedGroup 6 0x1a9407c840480d301a42fc85f301ee118404386a50cca03ec6c28b99089d03ee07b808700d21a943ad807325f101a607b80870d12118433281110eb6045407d821d00d103ee08a811101f2045c07d80870eb603dc2b184610cca168413840fb81f6021c088875b022a19942b08ecd23c1045e07d8689022211843328ecd09690456043811101f61a243328ecd015d044e06d857881170ac407b80870d12118424384b514b60e4c86983cf01161a843518b79055a0b340a081d10f3d022e23086650116117a088c0f90325042e1cb875681f703ec02b82b2820700947d540fb828e054207bc42b1a4203dc1e4918925360d3a07bc5f704760ac4043842b0eb6156c2ae8467028e34445f282ac8153022c0924087810e0e2405440bd9db202e2054c2ef183d021e05e808708c217e40548f630b71021e17a80bd01ee018404384d905de116207bc0bd25360bd404384d905de136c23080f701f6124207bc6ad0205021e010801b08c20c34356851b0a12343c37d8086817b195c3448665017a135c28782870d5d02f605e85f30cae13cc22a40bd817a195c27986c301ed02f632b84f3257202f486083070207204407bd33705cd02f608192b905ea0bdc01b82ef0cae118435689410e624bdc09280f7264202d405e88c68207195c27981030d361152081c02f0cae13cc42e88bb0a1e348473c40fb80ba116207cc1db056503de18a8382818f048c063408b81ee01cc094848709120ea42c9407d811601f207bc031005600cc08f90f5050603ec2fa80f9029a03dc0a3830917c611947e18fe702e205cc7fc8eef01b61bfc01d93251e7103ee17b801d005600c407a91d704ca064a07cc22501f2051c1de868925424a5c2d7827681f308940198dcb02e6198c0c98c970ada09da07ac663077e15bc4aa40f187120e0c71d80e705a2070c06840e19aa2354c35740d98de60e22065c751055d0326062845681571f4c0554047808e0a8205fc475040d02ee060868e817301cc144407d924a01f205bce6b075a0ebc1558a0502122c4203fc46300fd02d60e183b2803303ac00c405380a60b5a059c20d04a102be2358212815b2d7426040a5898a042a050c4dd218502669158b72812f08ec10d83a6812715340c1409186ba279a047c07315bd023675983e91d3d022648c81211cd5020623b899680ff405480983e91dd901f6039841e80f738fc60f406d80da05e4706407792be323c2628c5480db23e450084c5144101ae0648626809f059c0ae40498a620e2201ac02b01a100b60a580ff04f900a630c833b1cfd008e01a8021049100560e192bc802701cc2b88b1e801f053425d8d2f0981001e0118ef1001e001c7fd808d205e024c0098f7f002a01f4014902b009240cc21e804f07ea0fcc81a9031093e15347e2845701de06f40168080809f012481980131efe008c778803d001e005402782db01e9013e014902b0046003c0038ffb011a40bc0098f7f002a01f48188d0f08e624fc0be84ad009e106c20e8f3b08a2106c2738c4701c60092027c015002600a46878f7f205640c4239893f004605f409f9117011a40bc0249033087a0e3c778803d076a1d7439d84071b4e13ac8958fe8809300a481580231de2003c0098f7f002a12a424c84a302fa40c4247847307e624fa014c049004601f401484510112114a014c07d001e1dec79d8049000e3fec009841b009e3f1424f80290f56008c0e6404f80fa003c3bd8f3b011a40bc024914f206e10fc027807f2065013e0118ef101aa004c7bf803d002a06f40d0880d1fd21c4c0d18700809309d4011c0071ff6004c011854d02ea1b5498780b90dd1008e00780071ff6004c7018e05004642bc02a818d07261a140b48029079a1ea4217825b0baa40d42d9916f0fe222dc31781c50ff61b62014cf6510ba1cca011d031000e3fec04680131efe0054815847300463f140b490cf03b6483c5e48f3b11d63ec40d18fe8804740c481580071ff6380c702802304d6405c0248f3b009e00a413f404980263dfc0778067011a40bc1c7804b000e3fec049806b0da20de48e08713009101ae046902f071e10740098f7f08e6012c03683bb01de001c7fd8015044e0454383806b0e1d01b60098f7f000e3fec3b2875d00d747048d88049a65240cc0f086d88047004c7bf9031205611cc046902f071e012c0038ffb002a01f481a869f07e2008c79d841d076a1d743b191b103164ca43af90331fd2006436c85f109f210e2011cbbf254a0004623400f801e40b40038ffb011a40bc0098f7f002a012429b854d0a8e152c818903300d601b40b48ef100460fb479d928f264a1db481587111b1d01b60038ffb0382023481780131efe00540a5921f1a162f2407f8fe9060613b41e9406b800e3fec024854700fa003c0e0806b03fe38fc00991150a9a44442a58f7f1f72342c603868910063d0448c834906ba1a641b7909b081901ae0a2800e8093001c7fd800f03820234817902d0722004c7bf801500fa433c1008ef102d600f4818802307da3cec94780b7264a1db4381902b0e22471c239841b00da134a007c00f011a40bc816807b0e261cfc87284eb009240cc2768fe9000e3fec0df8198809340b4046902f072210ec7e2800f011e0f7c03d87130e7e10242ab90e509d61c64059858100ee001c7fd807d038a01244db9023012e)))) (q (q (ReplayFast.packedGroup 6 0xcc2da40a99e120d9479040338066025e04b834680f71b0422587dc806701cc95c8032805318cc01440778bbe0982028c6510b2900d601a8051081603049118073002a185a028c035002a0144039858e80a3030434984c9006a0054382403581821a4c028803500e61722028c0510a5601cc03d40138992004a028c035017619b4060922300ee308c19e805080ef00d40608693244602a419185a680a303040398b30806b00d4060869324461a2c95c8c7e806b030491192af0d26169c0608693097602ec33481fb028a352452c8051015a01dc1328b4d01d238e401a812c815b4b6c09e40a981821a4c9118c60806f195c01b8de6814b19143318b50804300848d6409f80423a4204cc0210c75022e010925a811300841bc4083804247f203fc0210ecd010e0218e7080ef0b441c0406d875a0eaa024c049053e0a8c71140499bba0a6c6f0404380063542018c15b034a010c0d984fb067e0d52006d0d301d20032016cb191356027c533402180e6208200fc02d029a012400f8389006201b401080770f861cca03bc5d9215e02d43d0406d806201242ec8479005900c60a68e07009216f42ec801f0712008401685df006215ec03f8083097601b4771821117c201dc7b0818917a22ee45e380a517bd020e0a680830af501fe0a6857b00fe020e2a68f9480ff053426783f9098e0cdc5d54031803e01242ec85df0b7a381c0a6891911e6043c48a8e6b0cda133c34687db0f4e214c7218225016e09b42239233060213a49088902805b05347038049003e0e2401085df005a19940448d50805b381c02485df09ee053400f83890042176401681f70062153477140318326052c42e90fd08da03fc141865f212e12b4291402d829a012400f8389004217642ef881100623b8c0e0802d0c2900c60a683891c0e007c27481930fd64c3a010c1930bb2177c0108031070501ae33284e9098239c2018c59902521b845f287eb00d20d92010c03100420e0a018c665025100860e181930bbe008403586af0be60d940188219042e1d6c6d2406b8d5a2292010c1930bb2177c136831b0626008497c847f025100860c9887a803f0e240248269000e05340ed826b1c0e039c86f87f907fe008477e801f21e6111c056863306663d2c80f906520a216c4839401f809209ac0a681db2646039c1ff801f05221fe486f8e070bbe01ac27b802500fe020c5338aa515720f8c1d68f8e8107382c0808109168501fe525898f1c32275a035c26b03b64c8c06c801f0522020c71d826900d601fc043c35d13e101fe1c081d3063d01ae2ec838306c2449a024cb45029a01ac03f804905b2094a024c06b009205343f9407f80d609d4424825d168a012430a406b84c201fc13b874704ea095c95c8087003601ac69f8248810f01fc13a874725960e0c18c831b029a095c13b82611c0e021c69f802306ca0e240758a3f21a63b8c5b38f86810f01fc3a392cb2572189a03fc14d05b20534078826e80d317cc173838880a73eac0908a98806704845014017a24e061200ac033011601a407b8a6f010e1a242308665002a014c3ad90d50aee161c2a8907f073e22ec03992f907620ff4248801701d21f9a00bc203044a1a2414a801704ce179419280070c52126c03f80af0c661afa03fc2f320023b9c7b68ffd0096262200bc203002e402c782906920de044c82f4017840603043ab80c7013201fc00b40538d1200de350805303250056019808b016211e401b8389070600540c94037811601a407b80870d121184332875b0b0e4be4034846109221f0c35680a8806701a411c803309e61184043866500663614344806901ee2e641e7803709220ea4178893c815f031c1c382470e2900de04580370752054201bc461010e19940198d850d12142c03490d5015e025484480370186066408240af80d21ab40548461010e19940198d8501ee0f3c6878461010e19940198d8501ee2e6412f868906ce0c840a4849b0802396422740a98712038c122403380d211843539169015202bc0178033032609ac1328258815f194c3448b7901f202bc6fe40f98d46194c350868916f205045b380af8632064c13585b681531a9c03480870d1211841f080a901f2122a054c08b015238ec0c940a980e601a45bc86a30d42021c34480a9028202bc07cc49f0482064a057c46100d21a9c8b48653010e1a24246822d0a1902a623080690d4e45a404580a910b9022e07b808708c24acc26d8cfd01160f8405786a10d461a9c5bc8141091646542188b98815f4acc230866504aa475a045d2b30cca206486986a71d2901a6045806909b60514043868908c21994687848b0d5a1a9c15882ad015e37cc08f408b811601a495980f710d63d6c9008393128200dc3568208811701a426d814508c217e41968891078a022a034c069254e03e2034c0690d4a0442034c0f900d203dc043868908c219946c280fb0d5a17e424883cf00b6040c1c1835d047d040e0348087060a29bc08140fb855a03e4043875b0b361184332913917ca0c9a07cc08700d203dc53780f90bca17cc15682b303b6064c34484610cca1d6c6f9856300421c2484240f981f613cc07b8a6f01f103ee034885d0d12118433280fb0be6042c24886a7209249d4156410b81ee29bc043811501f3042c07c41158d12199429a875a81f701a442e844e81f3) (q (ReplayFast.packedGroup 6 0x199401383cb01ee004401481570a863d6408d40298cc619945084027815e00a408480af00220234332800f001619847238e8f0a86037431984e91d46126c0a682bd088635c486c8d991ae2391c00586331d460af40a6800f0c52009c0268deb05ca01fc1bb80cd1b85009e723800b0c663a8c15e814d01ba003c31486650cce009c694805905020a541708f0f0e92355c3de8812804f106c35586630d52199c04e802708720a5429284fd086e072a014c41b001e198c33086650cce00a47558e4b0a8610c42748d2b029a009c14a82a3109e37ba014c00b088e198433286630d521aac17e8283015e0fbc01484e9029a003c24d800b0896108c218805300be18dc72d80f11b023b0c294803b08763a2415d81bb0115017e21880530846002c225800f0cc2199433186a90d560bf414180af07de00a4274814d09361904333863300be01ec76a8d8b0a660b4492c82b500de03347d1843b0f2a14ec04586e51f763e648c68df080bf003c330866509d2126c33182830cce017c8568fa302ed01be7278ec71af2368415e844321b1017e21186650cc60a0c35586470a0900a6007800b0d5619043238ecb088e108c01484b50a0a27ba014c00b0c663b3c00786410cc202b403d80290d824bc42ec8e130b2215f2008c3110391003e0078dbd1ce6020c674800b0cc61994057801100be111c1e58e6707d2127c734405f815e06cc72080dd00ca1aac33186610cca1aa40358167093e050c45880e11cd20fa473383cb0846106c08089e71cda147415a8ddf0de10046057800f19d21aac33186610cca39c42a783f307da01ac7338e6901760602007c00b19d2020c02f8e410cc619940088e71015e0fcc1f683f71cce39a403083cb0f56106c22381011bca003c0af405f8712198c3308665015e017c03584470a9a0f2c0378e7080bf0e2435586a900be05ac07080031ce1020e3208647096602bc674808307ea01040058e730cc219946b58e411cee06f43198e7b057a111404a814d1f0e036204ace4101ba022a041c06319d21aac33186650d5235ac7208e671ef20e4c1e58f6b1a4622ac20d8de501c20a8c265406f87e6399a02fc1630711002e00585bd021d012633186610eae097c01140138092347c68982971a35002e07d800b0d56198c33080af018a033c2f2858100be339467d8cd9002633bc1f28cf30b3a168c6838cdd15860264369872f199a1cfc04a80e50832114c67b841b10663384166871f147e153a009ccd919f6339405786ab0cc6198433286a9079610c420d82fd0566333400982a3082e112445a86f50c8632bc0688ac305a2337202fc00b018a02bc075806f1bea0fcc6f58e9300be350a037c6630cc2002c06280cf0bca160407585a30b3a03ec041806f1d263de402f800301aa3532037c0af01f6031433186610016033c2f2858101d616742d1808307e602640738e09018e2b0c04a91990dca01bc04d408380ca394c7678e1301ba0af405986d30e5e32bc698873f01ca10647bc84531d763a5c20d8833087e38cc04181ab0d9503ae05780eb01f239c2067cd031bf63b2c03080f8818b002c33186611f82033c08880c50a2e03ec67480930016044c1c4826d1bca36f4720867f1cf62f54168803f01b606cc15e845d0ffe036404541139cb637ec6e9913f1db6127c15e844500fe3602067c11101f6002c06788448223031428b800b0cc6190433086bf04ee033c2f240c581f633a400586610cca199c08980c5022202b408a8d750a8613a422b916714e62be208ac0af0cc6190433086651da637dc35f8e570bca040c2cf85811d5e385c1f486d31d361dfc69940c581f6002c3318661018a0b5416682d108ae09c42a185e51bee395c70b8ed71c6e160436987551a66179c20c8ebe8227002c13b8bd504d9044604983891ce607441b940fb81f6043e00582768217198433284e90a86018a084c3e91cd103ee005826d17aa0e0c3308663004503e605786630cc2199435483f307da3a3c72583cb0862106c1598d2b0546009c0a688b481d733646f783ed1be9039e67283f31c8d03566a386d31e41031e70486d31a51026e330866507e6376c75184cf098a026c64e409988ae113c53980e50026394c70986d31a61004e0578665002608a2030c6ab0d5202bc07d8e9300be000c19a405381ba035468f404d81f233bc0268cd88047199c029400b801633a473380610046099c73b8e9301cd008e0058e6719d2019472080dd0cc619943338007057209d43d585c1021202bc7b58e690836108c08083ed004639b401d8e71052a10ec0ce802705be36f40eb81dd0ef9002e674800b1cee0fd4057400b99d2010406380eb0cc619841338007021202bc2f283f31ce216046748e4101ba39ec32086490932127c35f8e7306ce35ac22281bd0016026415f8e6301b20a4c71340eb871203ac67480af08ae0fcc30141098cc61914320866126d5031e0638ce91cd204161f480ae818f198c330810304ea16b406341038cc6198411b41019cce10c4691408d80ea03dc04640fb87ee0fcc74f40f9808200fc6f540f781ee1efc67940f787ce0fbc67740f19a6e34ac1f78ccc81b303646b540e79cd2038e1f780ae816f198c33080b681b333a40aa8dbc818f1d5c73b40c38cca233424f80428177017c3d440b78696398a057c0731541004e2618012815b) (ReplayFast.packedGroup 6 0x2360318afa8117018c499408980c630a2043c0631839021627280568107018c5ce407f80164c4a00cc5a925ea015c34a856d003101f68018ee7020a4002025c0630b2e012a031c057071234bc2a6818300ae017c697837502ea018a03dd01d203604147774077801612fa038c5e100ad01be75c805680db451c23680fd097101ae102805680d319e402b406380ae43dc02b86790bc61d1a025c07304060ca40948f6c803f25c428c89648007015c03183ca8003000c281804b020a000483190671e8e007c7f740019dce0414000900280cf176c02b406383fa113a030c0531f1d015e039805680bf01cc10f805680b301cc6da805680ab4184082906a802b005417640539dbe04147c84051806e014a026c07316fd011e25e80ae8007141c001403788d2000a012c64b006d007e06b8046802b15941554009a1ee0022007d31b001301cc02f80590012111c2f98009089a16541c1871f0711002600f8015001e0e0c1c481c322ce002434d85f3121606140098243111a279c0348515112e22e200ad16707061a6c2f98529030a28fc1218012801f459c1c1869b010d002600a92c1016217cc0078a7b1ad200243e58185088e0142004c009082a0ec45bc400f870617cc1c4800f030a004c27989a4801f007c0ef8061062e0e240f981f907060d249608003015e01dc012869b0be617ec3e0828f001e15a404780690fea19c413c8055075a40ea00fc0b1003e02e2012c02500990186012857c80bf00947d54059804a0ce202bc02506d101560128c8a806b170c0574025812e01cc5018121004a00541a34025804a0482019c0731c99009605780350fb603040198073004a0894428806d066e2052019c0551b9200ca02ac033068a048401a87db068e1e9c05790f900aa00544e44055866e00ce0398c1f00e62b8c090834700e6030402a8ae5006617e4453824a80ab17e41a9838306be0242029c4ff000501365e8833700e62ce2025d05d20b213b47f640018002034a024c00108490116000831c8087000484b402d800221da014c001117d008e0008c9680330004903401780020aa2009c0010d5d003e2fc838303be005c5c0400b875e02ba001c07300060cdc7ec400393960d1456e4001815e004c00080030cc6199473d8e41057a002c73483eb07ca39dc733800f04d60f2c3148de50836472c080400b800603a400c80af0026002c73383f11cee09ac7208de50006004c1f88e7704d2001c106814d0976198c32086490cc21994354864723ae030c0218d6b096605bc12783891cc6074436582ad1c4e01c414b8ab9075e2aa200cc0130976000c40380428027000400186a90026008c31b826b1ce205b41348e7b000e127c00c85911cd1008e00980030cc6198401185e504d209ac2c0801902da39c2011c0130002000c35586630cc2199435486671ce205b42748789093e44fc3ab8edb25ce103419a40139ce2008c00080030d52004c31b802781d236da009c0290046000c324800f0c5209ac942810b02ea09a4042838923ae004c0138429005a3792013c6650cc60f4400186a90d560bf413580010d521aac21c800301d202ac013836d016d009e76a82cd0a65004e35486450cce191c0388013074a009c1598a5480271984354842905664ba40098928801f000400740298932008e0148023000601141c480010d5218dc33186450c82198473b8757009216ca014c0010d52008c31b80030d56198c3308e711cee35ac973809300fa03840a78dbc8047000c0148023001a018a011c003004601160ba8e7080470e2400186630cc219243208269064a008a016c6a9056639046918001005a0af41638e1e805b0a8c02286610cce472c6bf841b05ba0d1401640298b02000c135800104d200640428e711bca39ec6b58e731c82001c8668445037a027c6de40198006076c6f28e41000e1b4c691400f800619043308269014900060008003001e39dc008c0e91bfd003e000866100d602bc00186ab0cc61994354800f1cd20fac1f38e711cce4b9c36a816d079603846de8d6b083604044078c570a39003e000866100d602bc72080030d561aa40058e6707e239c4973849902ea05b407486e901c239cc6de8d6b08a218a402580df0366019c077880f08361c4c38c91c90b16470428e8d23085239b4305838f087a398c044935f04162f94713400b8006198c33292d88003000c07480011c82198c3308453001609ac08185e51bca39a41348581000e1b4c5618d2302021cdc20c838d0ee2371c736400b8cca198c35486ab000603a4000845305fa106c05785370c8a19043308e770eae002c733810100aa0634749814d1cd216dc1f582d31ce203449738093035603841268dbc8017198400086631cee1d5c00180e9015e0f9c1f88e691ce216b426f91ec8003198c33086650c66111c0578e770796399c00081568007000c00880af19d20fcc96b800a8007004425d86650cc2003c0578ce907da01342608003003205fa001c011015e33a41fb864109761994323800f07da013425a806100060fcc0148d571a9a10c485787ab252e160406a8ffe805300440578ce9001e0fb402683f30c8212ec33286610c8e12d43338b030686116c01492d4809b12a473440298d52015c7b14011802233a2013c6630cca1dfa008c00f002212647384011815e003c28b86630cc2))) (q (ReplayFast.packedGroup 6 0x9c02f83d0800302cc058805f00060284007800d000e041c004800b006a07540648001000a0c6405e4005800602dc0078ed50b3e1882000c003001a0004062831e8003000c050800d077a003c004800b1c02115c072803503aa001c08380b70b7a01cc0008dd10dae165c047803300c60cfc0238903018e17dc11a82b28003000c050800f089e1a8402480b30006028400683bd000a003c004800b08ae039401a81d5016e1a8482082eb1ba249fc24d80008017002400381070166000c24f80bf0179002605980030142004405b40078166000c05080b7002202cc001800f0906018424c800701861f7c1f08620800f000c05b80b321a6167424c87de800701640014005801a02cc24b864e800701a400680070086015c00180b30162017c039800500123b7a002c0b3016200340038225004a017c0398ff51b4a01740158023028e11b4433890d000a34540e880a4800f003406780b30162017c0398129000d002620681e51e0d001e00180071dbe01c405980b100be0022003c00d019e02cc058805f00e6003401b83bd0256001c0ed807100160026004801c801700341848f891e4208ac7bd400980ae037c05980b100be01cc735840d0532002c0194005873e434a001c00d0012000c05990d300be01cc0588ff5093e01d404980bc8007000c00680ad019a00ec020803f007a00e400280b30162017c039844f002610c43ca8f391c0246fc07a92f48027001403a80b30162017c03980dd00c201ec0268071237e21c400b80a8800701d405980b100be01cc00980e3002a007c0ad800302520182001c0670166017c00680730006108c2168019093605240a3804f00a23e4c7cb9147196100660028075016602c40398ed9003208ba00fc067000a01d405980b100be0034056807300fa402c0018423085a00648028ed909360524804805109da01b47ef40158166004c03380e3020a001403a80b100be00340568073019a113c0648625006201e437286e72362162c00a8053003e01f4806804f081a3db200fc00d000a02cc009810501c6019c05680cd089e00c403c86e70b161b948d8801500a6126c0648625003e015482e81b30042413200fc00d000a02cc009810501c6019c05680b1019a113c01880790dce162c37291b1002a014c24d841b00e6107c032801f068a028a00fc0b3089e10b4211805108621cec0648625083602c47a68f4900963d440d9801f072216246564053883602cc05880731f7e3f4c7e5801908623d5c28e8f28806301d442a80db086201f200ac075016602c402f800d061201cc57f81f5026e01f47b680ed1855004e00683090166004c24d8fcd00ce400c06d81f502aa1e6a009c013001a3df406a844f1c020362009c00d1efa419c03a80b30162017c0398067200601ac82b8015009a46ec0098060802b02cc03a80b100be01cc018812900a5004e82b80050062056c0268013002901ae0339003016602c402f807325ea0f2c2188f9100623d1a033c0b30162003405a80ba809b3d140828f468097117422b80e51ea1010e13580ce802710cc21a8012806f003413480ce803b027c03988f3006d003602b80b300de009c00680b1003a019c025814b01fe064c87e8042809702cc0579218803b0034059816d015e4864854801d00d500d60c1807c801b0034013c07100dd003605980b100be00cc00680ab019a009c03480350116027403f809a806b01cc3f2800d80b2023c025803500b2009c05580cd00be01a405984bb00e607a4006853d0f3a1e0c03b83c716f62e140268ace80ef02cc25d807316fa2b445c3804d80163f82025c03500b2017c0138069016612ec3398351009607a40068d6280970164047403580b2023c02f803300b2009c05580cd00d200d4086800d016612ec03980df013e04a41e3803781ae3db2006c0730156145c28c809f006e368c00684b8806b01cc04b8091012a002c1b18298804f017c02c8035016e003c05980730022060c05881291db202cc05880b88023003c01380110fbd00d6025833d009a012c02c80b300e62cec01a80b1083d00d601a855301e602cc25d807300be2cac0058567239a33c2026c04b00d2016403b804d001e02dc2de833d016612ec039808f167a2cd420f80851646002c692879d008e14fa026c04b00d2013203bc04b00d201cc5bf805f00e6012c0348059107601cc54f80b70b7a01cc0a680b30976002c19e808f01a214fc692879c809701a402c807301560334060805f006602cc05884bb00e60264025808d010e02240868076809701cc02f80b30162012c04883370105012e01980730016012c0698094809700cc03980b30976043403b804a813300cc04c809b013a002c069c299019217ec06940df816601cc02f80b10095037682f905701c63bea023c047001634941bf8e2c80d701ac0a540d980e20652040c40f08ad018e031808080af381c02b40a18142015a06bc06303c50096031802481ab07f402b40bf80c602fc02b40d380c60d3402b40d180c611ea067ceb500ad03368878056818f018c1c340c5a616015a061d26900ad030603189788177018c10340b7a16a015a059cd2f00ad02c62708056815f137402b40ad8cfa015a055c67b00ad02960318370813f018c101409d80c624c204dc063126d0266031893a812f018c57a409580c62bda048c06315e5) (q (ReplayFast.packedGroup 2 0x1a8400680b305f603141cc8044800f000c050800f0012020400380030002003405680050b06017c44183cb00e626142fc80a701950026000805f001a02b400186a1000e0c4c014805b016e099c9a48346800f000c00680b7015a336c18f83c304ce000402f83cb000a000c2998a73068d0016000801b005e) (ReplayFast.packedGroup 1 0xc05b8071000200240038003001a09b418c80c48003000c00680ad000e000402f82831106001435080b3005a0c5424d8cda8013001c000805f0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37636 : (runProg 6 (evenMask 217) (s37636,get4 s37636 0) p37636).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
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
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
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
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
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
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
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
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 54] [57] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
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
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h64 h78 h84 h88 h92 h93 h100 h103 h104 h107 h117 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s37636 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3976 u78 78),(R (R Z7445 u28 28) u92 92),(R u1 Z5 1)⟩,⟨(R Z806 u78 78),(R (R Z5000 u78 78) u100 100),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1879,Z5611,Z1879,Z1879⟩,⟨Z2828,(R Z6408 u88 88),Z2828,Z2828⟩⟩,⟨⟨(R Z166 u20 20),(R (R Z4405 u93 93) u117 117),Z7812,(R Z166 u20 20)⟩,⟨Z1041,(R Z5233 u93 93),Z1041,Z1041⟩,⟨Z2171,Z5710,Z2171,Z2171⟩,⟨(R u121 (R u107 Z3056 107) 121),Z6576,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4772 u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z5355 u100 100),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2344,Z6020,Z2344,Z2344⟩,⟨Z3386,(R (R Z6844 u28 28) u92 92),Z3386,Z3386⟩⟩,⟨⟨(R Z598 u92 92),(R Z4927 u78 78),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R (R (R Z1653 u88 88) u92 92) u94 94),Z5487,(R (R (R Z1653 u88 88) u92 92) u94 94),(R (R (R Z1653 u88 88) u92 92) u94 94)⟩,⟨Z2613,Z6226,Z2613,Z2613⟩,⟨Z3707,Z7099,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4059 u78 78),(R (R Z7529 u28 28) u92 92),(R u65 Z23 65)⟩,⟨(R u65 Z854 65),(R Z5019 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z5644,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R (R Z2874 u103 103) u117 117),Z6448,(R (R Z2874 u103 103) u117 117),(R (R Z2874 u103 103) u117 117)⟩⟩,⟨⟨Z268,(R Z4486 u100 100),Z268,Z268⟩,⟨(R u30 Z1087 30),(R Z5256 u100 100),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u107 Z2225 107),Z5788,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6624,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z482,Z4812,Z482,Z482⟩,⟨(R Z1389 u92 92),Z5376,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2425,(R Z6060 u88 88),Z2425,Z2425⟩,⟨Z3445,(R (R Z6891 u28 28) u92 92),Z3445,Z3445⟩⟩,⟨⟨Z654,(R Z4945 u78 78),Z654,Z654⟩,⟨(R u65 Z1703 65),(R (R Z5517 u93 93) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2647,Z6270,Z2647,Z2647⟩,⟨Z3762,Z7149,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4116 u78 78),(R (R (R Z7633 u28 28) u88 88) u92 92),(R u1 Z39 1)⟩,⟨(R u84 Z906 84),(R Z5045 u78 78),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u7 Z1995 7),(R Z5667 u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2949 121),(R (R (R Z6494 u28 28) u88 88) u92 92),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4648,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1143 7),(R Z5307 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2255,(R Z5858 u117 117),Z2255,Z2255⟩,⟨(R Z3259 u128 128),Z6664,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z525,(R Z4842 u100 100),Z525,Z525⟩,⟨(R u62 (R u30 Z1516 30) 62),Z5411,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R u104 Z2482 104),Z6112,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3524,(R (R (R Z6982 u28 28) u88 88) u92 92),Z3524,Z3524⟩⟩,⟨⟨(R u71 Z736 71),(R Z4965 u78 78),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1746,(R (R Z5538 u93 93) u117 117),Z1746,Z1746⟩,⟨Z2668,Z6316,Z2668,Z2668⟩,⟨Z3823,Z7201,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4306,(R (R Z7747 u28 28) u92 92),(R u65 Z71 65)⟩,⟨Z958,Z5203,Z958,Z958⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5692 u100 100),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6532 u88 88),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4735 u78 78),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1205 u20 20),(R Z5334 u93 93),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u107 Z2278 107),Z5982,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3339,Z6741,Z3339,Z3339⟩⟩,⟨⟨Z564,Z4882,Z564,Z564⟩,⟨Z1586,Z5438,Z1586,Z1586⟩,⟨(R u121 Z2548 121),Z6176,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3635,(R (R Z7058 u28 28) u92 92),Z3635,Z3635⟩⟩,⟨⟨Z770,(R Z4983 u78 78),Z770,Z770⟩,⟨(R u107 Z1805 107),(R (R Z5583 u93 93) u117 117),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u84 Z2707 84),(R Z6358 u88 88),(R u84 Z2707 84),(R u84 Z2707 84)⟩,⟨Z3862,Z7298,Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4012,(R (R Z7450 u28 28) u92 92),(R u1 Z10 1)⟩,⟨(R Z810 u78 78),(R Z5005 u78 78),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨Z1894,Z5626,Z1894,Z1894⟩,⟨Z2836,Z6418,Z2836,Z2836⟩⟩,⟨⟨(R Z189 u100 100),(R Z4422 u100 100),Z7830,(R Z189 u100 100)⟩,⟨Z1049,(R Z5243 u117 117),Z1049,Z1049⟩,⟨Z2180,Z5741,Z2180,Z2180⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6594,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z452,Z4786,Z452,Z452⟩,⟨Z1341,(R (R Z5359 u100 100) u117 117),Z1341,Z1341⟩,⟨(R u126 Z2377 126),Z6028,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3413,Z6856,Z3413,Z3413⟩⟩,⟨⟨Z609,(R Z4932 u78 78),Z609,Z609⟩,⟨(R (R (R (R Z1658 u88 88) u92 92) u94 94) u128 128),Z5498,(R (R (R (R Z1658 u88 88) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u88 88) u92 92) u94 94) u128 128)⟩,⟨Z2623,Z6240,Z2623,Z2623⟩,⟨Z3732,(R (R (R Z7118 u28 28) u88 88) u92 92),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4067 u78 78) u93 93),(R (R Z7588 u28 28) u92 92),(R u65 Z27 65)⟩,⟨Z882,(R Z5031 u78 78),Z882,Z882⟩,⟨(R u104 Z1954 104),Z5651,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2878,(R (R Z6456 u28 28) u92 92),Z2878,Z2878⟩⟩,⟨⟨Z292,(R Z4504 u100 100),Z292,Z292⟩,⟨Z1121,Z5275,Z1121,Z1121⟩,⟨(R u107 Z2233 107),Z5829,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u126 Z3204 126),Z6632,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z489 u78 78),(R Z4825 u93 93),(R Z489 u78 78),(R Z489 u78 78)⟩,⟨Z1393,Z5380,Z1393,Z1393⟩,⟨Z2430,Z6070,Z2430,Z2430⟩,⟨Z3472,(R (R Z6907 u28 28) u92 92),Z3472,Z3472⟩⟩,⟨⟨(R u30 Z669 30),(R Z4949 u78 78),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1718,(R (R Z5521 u93 93) u100 100),Z1718,Z1718⟩,⟨Z2655,Z6286,Z2655,Z2655⟩,⟨Z3778,Z7155,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4208 u100 100),(R (R Z7650 u28 28) u92 92),(R u1 Z43 1)⟩,⟨Z915,(R Z5050 u78 78),Z915,Z915⟩,⟨(R u104 Z2071 104),(R Z5671 u100 100),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u121 Z2953 121),(R Z6504 u88 88),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4662,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1149 7),Z5314,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2259,Z5866,Z2259,Z2259⟩,⟨Z3319,Z6672,Z3319,Z3319⟩⟩,⟨⟨(R u107 Z538 107),(R Z4848 u100 100),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1553,(R (R Z5419 u93 93) u100 100),Z1553,Z1553⟩,⟨(R u104 Z2491 104),Z6120,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3547,(R (R Z6995 u28 28) u92 92),Z3547,Z3547⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4969 u78 78) u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1758,(R Z5561 u93 93),Z1758,Z1758⟩,⟨Z2674,Z6324,Z2674,Z2674⟩,⟨Z3828,(R (R Z7248 u28 28) u92 92),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4320,(R (R Z7752 u28 28) u92 92),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1006 84),Z5207,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5696 u100 100),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3018,(R (R Z6542 u28 28) u92 92),Z3018,Z3018⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z4739 u78 78) u100 100),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u57 Z1239 57),(R Z5339 u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2294 u100 100),(R (R Z5990 u28 28) u92 92),(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3353,Z6785,Z3353,Z3353⟩⟩,⟨⟨Z577,Z4887,Z577,Z577⟩,⟨Z1598,Z5442,Z1598,Z1598⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6192 u88 88),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3644,Z7064,Z3644,Z3644⟩⟩,⟨⟨Z777,(R (R Z4987 u78 78) u117 117),Z777,Z777⟩,⟨Z1822,(R Z5588 u100 100),Z1822,Z1822⟩,⟨(R (R Z2740 u54 54) u61 61),Z6368,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3868,(R (R Z7322 u28 28) u92 92),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4028,Z7464,(R u1 Z15 1)⟩,⟨(R u1 Z823 1),(R Z5010 u78 78),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1919 u103 103),Z5633,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨Z2848,Z6428,Z2848,Z2848⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4457,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5247 u100 100),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2187,Z5767,Z2187,Z2187⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6604,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z461,Z4793,Z461,Z461⟩,⟨(R Z1364 u28 28),Z5363,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u126 Z2388 126),Z6044,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3422,Z6865,Z3422,Z3422⟩⟩,⟨⟨Z621,(R Z4936 u78 78),Z621,Z621⟩,⟨(R u1 Z1672 1),Z5508,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2632,(R Z6252 u88 88),Z2632,Z2632⟩,⟨Z3738,(R (R Z7130 u28 28) u92 92),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4076 u78 78) u100 100),(R (R Z7593 u28 28) u92 92),(R u65 Z31 65)⟩,⟨(R u84 Z894 84),(R Z5037 u78 78),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u104 Z1963 104),(R Z5657 u100 100),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R (R (R Z2904 u40 40) u54 54) u64 64),Z6472,(R (R (R Z2904 u40 40) u54 54) u64 64),(R (R (R Z2904 u40 40) u54 54) u64 64)⟩⟩,⟨⟨(R Z297 u78 78),Z4560,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R Z1127 u94 94),Z5293,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u107 Z2237 107),(R Z5834 u117 117),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3211,Z6644,Z3211,Z3211⟩⟩,⟨⟨Z493,Z4832,Z493,Z493⟩,⟨Z1461,Z5401,Z1461,Z1461⟩,⟨(R u107 Z2439 107),Z6086,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3501,Z6925,Z3501,Z3501⟩⟩,⟨⟨(R u7 Z713 7),(R Z4953 u78 78),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1729,(R (R Z5526 u93 93) u100 100),Z1729,Z1729⟩,⟨Z2660,Z6296,Z2660,Z2660⟩,⟨Z3787,Z7168,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4252,(R (R (R Z7693 u28 28) u88 88) u92 92),(R u65 Z63 65)⟩,⟨(R Z940 u20 20),(R Z5055 u78 78),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u104 (R (R Z2078 u100 100) u103 103) 104),(R (R Z5683 u100 100) u117 117),(R u104 (R (R Z2078 u100 100) u103 103) 104),(R u104 (R (R Z2078 u100 100) u103 103) 104)⟩,⟨(R u121 Z2957 121),(R Z6512 u88 88),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R u71 Z333 71) u103 103),Z4684,(R (R u71 Z333 71) u103 103),(R (R u71 Z333 71) u103 103)⟩,⟨(R u71 Z1172 71),Z5324,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2264 u43 43),Z5960,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3323,Z6700,Z3323,Z3323⟩⟩,⟨⟨Z548,Z4861,Z548,Z548⟩,⟨Z1560,(R Z5426 u93 93),Z1560,Z1560⟩,⟨Z2507,(R (R Z6130 u28 28) u92 92),Z2507,Z2507⟩,⟨Z3575,(R (R Z7000 u28 28) u92 92),Z3575,Z3575⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4974 u78 78) u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1762 u100 100),(R Z5575 u93 93),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2683,Z6340,Z2683,Z2683⟩,⟨Z3835,(R (R Z7254 u28 28) u92 92),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4371 u93 93),(R (R Z7764 u28 28) u92 92),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R u84 Z1019 84) u88 88),(R Z5222 u93 93),(R (R u84 Z1019 84) u88 88),(R (R u84 Z1019 84) u88 88)⟩,⟨Z2136,(R Z5700 u100 100),Z2136,Z2136⟩,⟨(R u57 Z3029 57),(R (R Z6554 u28 28) u92 92),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4745 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1270 121),Z5345,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6000,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3372,(R (R Z6808 u28 28) u92 92),Z3372,Z3372⟩⟩,⟨⟨Z585,Z4897,Z585,Z585⟩,⟨(R Z1603 u93 93),(R Z5447 u100 100),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨Z2598,Z6202,Z2598,Z2598⟩,⟨Z3651,Z7075,Z3651,Z3651⟩⟩,⟨⟨Z783,(R (R Z4991 u78 78) u100 100),Z783,Z783⟩,⟨Z1832,(R Z5593 u100 100),Z1832,Z1832⟩,⟨(R u126 Z2812 126),Z6376,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3882,(R (R Z7358 u28 28) u92 92),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4046,(R (R Z7502 u28 28) u92 92),(R u65 Z19 65)⟩,⟨(R u65 Z847 65),(R Z5015 u78 78),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1923 u103 103) u117 117),Z5638,(R (R Z1923 u103 103) u117 117),(R (R Z1923 u103 103) u117 117)⟩,⟨Z2860,Z6440,Z2860,Z2860⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4474 u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u30 Z1078 30),(R Z5252 u100 100),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u107 Z2220 107),Z5776,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R (R Z3119 u92 92) u128 128),Z6616,(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨Z470,Z4797,Z470,Z470⟩,⟨Z1384,Z5371,Z1384,Z1384⟩,⟨Z2404,Z6052,Z2404,Z2404⟩,⟨Z3428,Z6878,Z3428,Z3428⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R (R Z4940 u78 78) u100 100),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨(R u65 Z1695 65),(R Z5513 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2642,Z6262,Z2642,Z2642⟩,⟨Z3756,(R (R Z7135 u28 28) u92 92),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z35,(R Z4094 u78 78),Z7605,Z35⟩,⟨(R u84 Z902 84),(R Z5041 u78 78),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1975,(R Z5661 u100 100),Z1975,Z1975⟩,⟨(R u57 Z2939 57),Z6484,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z315 7),Z4584,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1135 7),Z5301,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u107 Z2241 107),Z5854,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6652,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R Z518 u43 43),Z4836,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u62 (R u30 Z1509 30) 62),Z5406,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2461,Z6096,Z2461,Z2461⟩,⟨Z3517,(R (R Z6949 u28 28) u92 92),Z3517,Z3517⟩⟩,⟨⟨(R u7 Z720 7),(R Z4960 u78 78),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1736,(R (R Z5530 u93 93) u100 100),Z1736,Z1736⟩,⟨Z2664,Z6304,Z2664,Z2664⟩,⟨Z3805,Z7181,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4266 u100 100),(R (R Z7742 u28 28) u92 92),(R u65 Z67 65)⟩,⟨(R u84 Z947 84),Z5197,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z2083,(R Z5687 u100 100),Z2083,Z2083⟩,⟨(R u121 Z2961 121),(R Z6524 u88 88),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4702,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1197,(R Z5329 u93 93),Z1197,Z1197⟩,⟨(R u107 Z2271 107),Z5974,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3328,Z6708,Z3328,Z3328⟩⟩,⟨⟨Z555,Z4865,Z555,Z555⟩,⟨Z1578,(R Z5430 u93 93),Z1578,Z1578⟩,⟨(R u121 Z2535 121),Z6162,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3611,Z7045,Z3611,Z3611⟩⟩,⟨⟨Z761,(R (R Z4978 u78 78) u93 93),Z761,Z761⟩,⟨Z1788,(R Z5579 u93 93),Z1788,Z1788⟩,⟨(R u84 Z2699 84),Z6348,(R u84 Z2699 84),(R u84 Z2699 84)⟩,⟨Z3858,Z7275,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4384 u93 93),Z7774,(R Z162 u20 20)⟩,⟨Z1023,(R Z5229 u93 93),Z1023,Z1023⟩,⟨(R Z2160 u58 58),(R (R Z5704 u100 100) u117 117),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u121 Z3046 121),(R (R Z6564 u28 28) u92 92),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4749 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1288,Z5350,Z1288,Z1288⟩,⟨Z2325,Z6008,Z2325,Z2325⟩,⟨Z3378,(R (R Z6839 u28 28) u92 92),Z3378,Z3378⟩⟩,⟨⟨Z594,(R (R Z4923 u78 78) u93 93),Z594,Z594⟩,⟨(R u30 Z1608 30),Z5466,(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨Z2608,Z6210,Z2608,Z2608⟩,⟨Z3665,(R Z7084 u88 88),Z3665,Z3665⟩⟩,⟨⟨Z801,(R (R Z4996 u78 78) u100 100),Z801,Z801⟩,⟨(R Z1839 u40 40),(R Z5597 u100 100),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u126 Z2818 126),Z6392,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3895,(R (R Z7401 u28 28) u92 92),Z3895,Z3895⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3988,(R (R Z7446 u28 28) u92 92),(R u1 Z6 1)⟩,⟨(R Z807 u78 78),(R (R Z5001 u78 78) u100 100),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨Z1885,Z5612,Z1885,Z1885⟩,⟨Z2829,(R (R Z6410 u28 28) u92 92),Z2829,Z2829⟩⟩,⟨⟨(R u84 Z179 84),(R Z4412 u93 93),Z7813,(R u84 Z179 84)⟩,⟨Z1044,(R Z5234 u93 93),Z1044,Z1044⟩,⟨Z2173,Z5715,Z2173,Z2173⟩,⟨(R u121 Z3057 121),Z6580,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4774,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5356 u100 100),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2345,Z6022,Z2345,Z2345⟩,⟨Z3388,(R (R Z6845 u28 28) u92 92),Z3388,Z3388⟩⟩,⟨⟨Z599,(R Z4929 u78 78),Z599,Z599⟩,⟨(R (R (R (R Z1654 u88 88) u92 92) u94 94) u128 128),Z5492,(R (R (R (R Z1654 u88 88) u92 92) u94 94) u128 128),(R (R (R (R Z1654 u88 88) u92 92) u94 94) u128 128)⟩,⟨Z2618,Z6228,Z2618,Z2618⟩,⟨Z3708,Z7104,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4060 u78 78),(R (R Z7568 u28 28) u92 92),(R u65 Z24 65)⟩,⟨(R u65 Z856 65),(R Z5020 u78 78),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u104 Z1951 104),Z5646,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R (R Z2875 u103 103) u117 117),(R Z6450 u88 88),(R (R Z2875 u103 103) u117 117),(R (R Z2875 u103 103) u117 117)⟩⟩,⟨⟨Z269,(R Z4492 u100 100),Z269,Z269⟩,⟨Z1088,(R Z5257 u100 100),Z1088,Z1088⟩,⟨(R u107 Z2226 107),(R Z5824 u117 117),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6626,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z486,(R Z4813 u93 93),Z486,Z486⟩,⟨(R Z1390 u92 92),Z5377,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R Z2426 u43 43),(R (R Z6062 u28 28) u92 92),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3469,Z6892,Z3469,Z3469⟩⟩,⟨⟨Z657,(R Z4946 u78 78),Z657,Z657⟩,⟨(R u65 Z1704 65),(R Z5518 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2649,Z6272,Z2649,Z2649⟩,⟨Z3763,Z7150,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4120 u78 78),(R (R Z7644 u28 28) u92 92),(R u1 Z40 1)⟩,⟨Z907,(R Z5046 u78 78),Z907,Z907⟩,⟨(R u7 Z1996 7),(R (R Z5668 u100 100) u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2950 121),(R (R (R Z6496 u28 28) u88 88) u92 92),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4650,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1145 7),(R Z5309 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2256,(R Z5859 u117 117),Z2256,Z2256⟩,⟨(R Z3260 u128 128),Z6666,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u107 Z526 107),(R Z4843 u100 100),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5413 u117 117),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u104 Z2485 104),Z6114,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3525,(R (R Z6992 u28 28) u92 92),Z3525,Z3525⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4966 u78 78) u93 93),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1755,(R Z5541 u93 93),Z1755,Z1755⟩,⟨Z2669,Z6318,Z2669,Z2669⟩,⟨Z3824,(R (R Z7205 u28 28) u92 92),Z3824,Z3824⟩⟩⟩,⟨⟨⟨Z88,Z4308,(R (R Z7748 u28 28) u92 92),Z88⟩,⟨Z969,(R Z5204 u117 117),Z969,Z969⟩,⟨(R u121 Z2115 121),(R Z5693 u100 100),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z6534 u28 28) u92 92),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4736 u78 78),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1206,(R (R Z5336 u93 93) u117 117),Z1206,Z1206⟩,⟨Z2281,Z5984,Z2281,Z2281⟩,⟨Z3341,(R (R Z6754 u28 28) u92 92),Z3341,Z3341⟩⟩,⟨⟨Z573,Z4883,Z573,Z573⟩,⟨Z1588,(R Z5439 u117 117),Z1588,Z1588⟩,⟨(R Z2556 u117 117),Z6180,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3637,Z7059,Z3637,Z3637⟩⟩,⟨⟨Z771,(R Z4984 u78 78),Z771,Z771⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5585 u93 93),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u84 Z2710 84),(R Z6360 u88 88),(R u84 Z2710 84),(R u84 Z2710 84)⟩,⟨Z3863,Z7300,Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4020,(R (R Z7451 u28 28) u92 92),(R u1 Z12 1)⟩,⟨Z811,(R Z5006 u78 78),Z811,Z811⟩,⟨Z1895,Z5629,Z1895,Z1895⟩,⟨Z2837,Z6420,Z2837,Z2837⟩⟩,⟨⟨Z194,Z4445,Z194,Z194⟩,⟨(R Z1070 u93 93),Z5244,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2183,Z5752,Z2183,Z2183⟩,⟨Z3071,Z6596,Z3071,Z3071⟩⟩,⟨⟨Z453,(R Z4787 u100 100),Z453,Z453⟩,⟨Z1353,(R Z5360 u100 100),Z1353,Z1353⟩,⟨(R u126 Z2380 126),Z6032,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3415,Z6859,Z3415,Z3415⟩⟩,⟨⟨Z615,(R (R Z4933 u78 78) u117 117),Z615,Z615⟩,⟨Z1659,Z5502,Z1659,Z1659⟩,⟨Z2625,Z6242,Z2625,Z2625⟩,⟨Z3733,(R Z7120 u88 88),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4068 u78 78) u93 93),(R (R Z7589 u28 28) u92 92),(R u65 Z28 65)⟩,⟨(R Z885 u20 20),(R Z5034 u78 78),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1957,Z5652,Z1957,Z1957⟩,⟨Z2885,Z6460,Z2885,Z2885⟩⟩,⟨⟨(R Z294 u78 78),(R Z4506 u100 100),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R (R Z1123 u88 88) u94 94),Z5287,(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨(R u107 Z2234 107),Z5831,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u126 Z3205 126),Z6638,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z490,(R Z4826 u100 100),Z490,Z490⟩,⟨(R u30 Z1450 30),Z5381,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R u107 Z2433 107),Z6074,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3489,Z6910,Z3489,Z3489⟩⟩,⟨⟨Z705,(R Z4950 u78 78),Z705,Z705⟩,⟨Z1723,(R (R Z5522 u93 93) u100 100),Z1723,Z1723⟩,⟨Z2656,Z6288,Z2656,Z2656⟩,⟨Z3780,Z7156,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4236,Z7661,(R u1 Z44 1)⟩,⟨Z917,(R (R Z5052 u78 78) u117 117),Z917,Z917⟩,⟨(R u104 Z2072 104),(R Z5680 u100 100),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u121 Z2954 121),(R Z6506 u88 88),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z327 71),Z4666,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1167 71),(R Z5315 u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2260,(R Z5869 u117 117),Z2260,Z2260⟩,⟨Z3320,Z6694,Z3320,Z3320⟩⟩,⟨⟨Z540,Z4849,Z540,Z540⟩,⟨Z1554,(R Z5423 u93 93),Z1554,Z1554⟩,⟨(R u104 Z2495 104),Z6124,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3548,(R (R Z6997 u28 28) u92 92),Z3548,Z3548⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4971 u78 78) u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1759 u100 100),(R (R Z5562 u93 93) u117 117),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2677,Z6326,Z2677,Z2677⟩,⟨Z3829,(R (R Z7249 u28 28) u92 92),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4367,(R (R Z7753 u28 28) u92 92),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1012 84),(R Z5208 u93 93),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5697 u100 100),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u57 Z3019 57),(R (R Z6544 u28 28) u92 92),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z4741 u78 78),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u57 Z1242 57),(R Z5340 u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2295,(R (R Z5992 u28 28) u92 92),Z2295,Z2295⟩,⟨Z3355,Z6786,Z3355,Z3355⟩⟩,⟨⟨Z579,Z4888,Z579,Z579⟩,⟨(R Z1600 u93 93),(R Z5443 u100 100),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R (R Z2586 u54 54) u58 58),(R (R Z6194 u28 28) u92 92),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3645,Z7065,Z3645,Z3645⟩⟩,⟨⟨Z779,(R Z4988 u78 78),Z779,Z779⟩,⟨Z1826,(R Z5590 u100 100),Z1826,Z1826⟩,⟨(R (R Z2741 u54 54) u61 61),Z6370,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3875,(R (R Z7353 u28 28) u92 92),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4030,Z7466,(R u1 Z16 1)⟩,⟨(R u65 Z840 65),(R Z5011 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1920 u103 103) u117 117),Z5635,(R (R Z1920 u103 103) u117 117),(R (R Z1920 u103 103) u117 117)⟩,⟨Z2850,Z6434,Z2850,Z2850⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4467,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5248 u100 100),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2188,Z5768,Z2188,Z2188⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6606,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z462,Z4794,Z462,Z462⟩,⟨Z1378,Z5365,Z1378,Z1378⟩,⟨(R u126 Z2391 126),Z6046,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3424,Z6866,Z3424,Z3424⟩⟩,⟨⟨Z625,(R Z4937 u78 78),Z625,Z625⟩,⟨(R u65 Z1689 65),(R (R Z5509 u93 93) u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2633,(R (R Z6254 u28 28) u92 92),Z2633,Z2633⟩,⟨Z3752,(R (R Z7131 u28 28) u92 92),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4082 u78 78),(R (R Z7594 u28 28) u92 92),(R u65 Z32 65)⟩,⟨Z895,(R (R Z5038 u78 78) u117 117),Z895,Z895⟩,⟨(R u104 Z1965 104),(R Z5658 u100 100),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u104 Z2910 104),Z6478,(R u104 Z2910 104),(R u104 Z2910 104)⟩⟩,⟨⟨(R Z298 u78 78),Z4562,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R (R Z1128 u88 88) u94 94),Z5296,(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨(R u107 Z2238 107),Z5836,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3231,Z6646,Z3231,Z3231⟩⟩,⟨⟨Z514,Z4833,Z514,Z514⟩,⟨Z1464,Z5402,Z1464,Z1464⟩,⟨(R u107 Z2446 107),Z6090,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3503,(R (R Z6936 u28 28) u92 92),Z3503,Z3503⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4954 u78 78) u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1731,(R (R Z5527 u93 93) u100 100),Z1731,Z1731⟩,⟨Z2661,Z6298,Z2661,Z2661⟩,⟨Z3789,Z7170,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4256,(R Z7729 u88 88),(R u65 Z64 65)⟩,⟨(R Z942 u20 20),(R Z5194 u93 93),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u104 (R (R Z2079 u100 100) u103 103) 104),(R Z5684 u100 100),(R u104 (R (R Z2079 u100 100) u103 103) 104),(R u104 (R (R Z2079 u100 100) u103 103) 104)⟩,⟨(R u121 Z2958 121),(R Z6518 u88 88),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z334,Z4686,Z334,Z334⟩,⟨(R u71 Z1174 71),Z5326,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2266 u43 43),Z5964,(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3325,Z6702,Z3325,Z3325⟩⟩,⟨⟨Z550,Z4862,Z550,Z550⟩,⟨Z1566,(R (R Z5427 u93 93) u117 117),Z1566,Z1566⟩,⟨(R u57 Z2509 57),(R (R Z6132 u28 28) u92 92),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3579,Z7009,Z3579,Z3579⟩⟩,⟨⟨Z754,(R (R (R Z4975 u78 78) u93 93) u117 117),Z754,Z754⟩,⟨(R Z1764 u100 100),(R Z5576 u93 93),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2693,Z6342,Z2693,Z2693⟩,⟨Z3837,(R (R Z7255 u28 28) u92 92),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4372 u93 93),(R (R Z7765 u28 28) u92 92),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R u84 Z1020 84) u92 92),(R (R Z5223 u93 93) u100 100),(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨Z2151,(R Z5701 u100 100),Z2151,Z2151⟩,⟨(R u57 Z3031 57),(R (R Z6558 u28 28) u92 92),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4746 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1271 121),Z5346,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6002,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3373,Z6814,Z3373,Z3373⟩⟩,⟨⟨Z587,Z4901,Z587,Z587⟩,⟨Z1604,(R Z5448 u100 100),Z1604,Z1604⟩,⟨Z2602,Z6204,Z2602,Z2602⟩,⟨Z3656,Z7078,Z3656,Z3656⟩⟩,⟨⟨Z790,(R (R Z4992 u78 78) u100 100),Z790,Z790⟩,⟨Z1833,(R (R Z5594 u100 100) u117 117),Z1833,Z1833⟩,⟨(R u126 Z2813 126),Z6380,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3883,(R (R Z7359 u28 28) u92 92),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4048,(R (R Z7523 u28 28) u92 92),(R u65 Z20 65)⟩,⟨(R u65 Z849 65),(R Z5016 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1924,Z5640,Z1924,Z1924⟩,⟨Z2869,Z6442,Z2869,Z2869⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4475 u100 100),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1079,(R Z5253 u100 100),Z1079,Z1079⟩,⟨(R u107 Z2222 107),Z5777,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R (R Z3120 u92 92) u128 128),Z6618,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨Z476,Z4798,Z476,Z476⟩,⟨Z1385,Z5372,Z1385,Z1385⟩,⟨Z2409,Z6054,Z2409,Z2409⟩,⟨Z3430,Z6879,Z3430,Z3430⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R Z4941 u78 78),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨(R u65 Z1698 65),(R Z5514 u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2643,Z6264,Z2643,Z2643⟩,⟨Z3757,Z7145,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4096 u78 78),Z7616,(R u1 Z36 1)⟩,⟨(R u84 Z903 84),(R Z5042 u78 78),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u7 Z1990 7),(R Z5664 u100 100),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2940 57),Z6486,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z316 7),Z4624,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1137 7),(R Z5303 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2242,Z5855,Z2242,Z2242⟩,⟨Z3256,Z6658,Z3256,Z3256⟩⟩,⟨⟨(R Z519 u43 43),Z4837,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u62 (R u30 Z1510 30) 62),Z5407,(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z6098,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3519,(R (R Z6961 u28 28) u92 92),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z722 7),(R Z4961 u78 78),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1737,(R (R Z5531 u93 93) u100 100),Z1737,Z1737⟩,⟨Z2665,(R Z6308 u88 88),Z2665,Z2665⟩,⟨Z3806,Z7187,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4276,(R (R Z7744 u28 28) u92 92),(R u65 Z68 65)⟩,⟨(R u84 Z948 84),Z5198,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u57 Z2089 57),(R (R Z5689 u100 100) u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2962 121),(R Z6526 u88 88),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4709 u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1198,(R Z5330 u93 93),Z1198,Z1198⟩,⟨(R u107 Z2272 107),Z5976,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3333,Z6710,Z3333,Z3333⟩⟩,⟨⟨Z557,Z4866,Z557,Z557⟩,⟨Z1579,(R Z5431 u100 100),Z1579,Z1579⟩,⟨(R u121 Z2541 121),Z6164,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3613,Z7046,Z3613,Z3613⟩⟩,⟨⟨Z762,(R (R Z4979 u78 78) u100 100),Z762,Z762⟩,⟨(R Z1789 u43 43),(R Z5580 u93 93),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u84 Z2701 84),Z6352,(R u84 Z2701 84),(R u84 Z2701 84)⟩,⟨Z3859,Z7276,Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z163,(R Z4390 u93 93),Z7799,Z163⟩,⟨Z1025,(R Z5230 u93 93),Z1025,Z1025⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5705 u100 100),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R (R Z6566 u28 28) u92 92),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4750 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u30 Z1293 30),Z5351,(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2334,Z6014,Z2334,Z2334⟩,⟨Z3382,(R (R Z6840 u28 28) u92 92),Z3382,Z3382⟩⟩,⟨⟨(R Z595 u92 92),(R Z4924 u78 78),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u30 Z1609 30),Z5468,(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨Z2610,Z6212,Z2610,Z2610⟩,⟨Z3668,(R (R Z7085 u28 28) u92 92),Z3668,Z3668⟩⟩,⟨⟨Z803,(R (R Z4997 u78 78) u100 100),Z803,Z803⟩,⟨Z1871,Z5602,Z1871,Z1871⟩,⟨Z2825,Z6394,Z2825,Z2825⟩,⟨(R Z3918 u93 93),(R (R Z7413 u28 28) u92 92),(R Z3918 u93 93),(R Z3918 u93 93)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3996 u93 93),(R (R Z7447 u28 28) u92 92),(R u1 Z7 1)⟩,⟨(R Z808 u78 78),(R Z5002 u78 78),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1888,Z5614,Z1888,Z1888⟩,⟨Z2830,(R (R Z6412 u28 28) u92 92),Z2830,Z2830⟩⟩,⟨⟨(R u84 Z181 84),(R Z4416 u93 93),Z7827,(R u84 Z181 84)⟩,⟨Z1046,(R Z5235 u100 100),Z1046,Z1046⟩,⟨Z2175,Z5726,Z2175,Z2175⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6588,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z436,Z4782,Z436,Z436⟩,⟨(R Z1339 u94 94),(R Z5357 u100 100),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2346,Z6024,Z2346,Z2346⟩,⟨Z3390,(R (R Z6846 u28 28) u92 92),Z3390,Z3390⟩⟩,⟨⟨Z602,(R Z4930 u78 78),Z602,Z602⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z5494,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨Z2619,Z6232,Z2619,Z2619⟩,⟨Z3713,(R Z7107 u88 88),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4064 u78 78),(R (R (R Z7578 u28 28) u88 88) u92 92),(R u65 Z25 65)⟩,⟨Z864,(R Z5029 u78 78),Z864,Z864⟩,⟨(R u104 Z1952 104),(R Z5647 u117 117),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R Z2876 u103 103),(R Z6452 u88 88),(R Z2876 u103 103),(R Z2876 u103 103)⟩⟩,⟨⟨Z270,(R Z4494 u100 100),Z270,Z270⟩,⟨(R u30 Z1090 30),Z5266,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u107 Z2228 107),Z5827,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u126 Z3197 126),Z6628,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4814 u93 93) u100 100),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R Z1391 u92 92),(R Z5378 u117 117),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R Z2427 u43 43),(R (R Z6064 u28 28) u92 92),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3470,Z6894,Z3470,Z3470⟩⟩,⟨⟨Z663,(R Z4947 u78 78),Z663,Z663⟩,⟨Z1706,(R Z5519 u93 93),Z1706,Z1706⟩,⟨Z2651,Z6280,Z2651,Z2651⟩,⟨Z3775,Z7151,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4197 u93 93),(R (R Z7645 u28 28) u92 92),(R u1 Z41 1)⟩,⟨Z908,(R (R Z5047 u78 78) u117 117),Z908,Z908⟩,⟨(R u7 Z1997 7),(R Z5669 u100 100),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2951 121),(R Z6500 u88 88),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4654,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1146 7),Z5311,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2257,Z5860,Z2257,Z2257⟩,⟨(R Z3261 u128 128),Z6668,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u107 Z529 107),(R Z4846 u100 100),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R u62 (R u30 Z1519 30) 62),Z5415,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2487,Z6116,Z2487,Z2487⟩,⟨Z3545,(R (R Z6993 u28 28) u92 92),Z3545,Z3545⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R Z4967 u78 78) u93 93) u100 100),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1756,(R Z5544 u93 93),Z1756,Z1756⟩,⟨Z2671,Z6320,Z2671,Z2671⟩,⟨Z3826,(R (R Z7217 u28 28) u92 92),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4316 u93 93),(R (R Z7750 u28 28) u92 92),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z999 84),Z5205,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u121 Z2117 121),(R (R Z5694 u100 100) u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z6536 u28 28) u92 92),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z4737 u78 78) u93 93),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R Z1207 u20 20),(R Z5337 u93 93),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2284,(R Z5986 u88 88),Z2284,Z2284⟩,⟨Z3351,(R (R Z6769 u28 28) u92 92),Z3351,Z3351⟩⟩,⟨⟨Z574,Z4884,Z574,Z574⟩,⟨Z1589,Z5440,Z1589,Z1589⟩,⟨Z2560,Z6184,Z2560,Z2560⟩,⟨Z3639,Z7060,Z3639,Z3639⟩⟩,⟨⟨Z774,(R Z4985 u78 78),Z774,Z774⟩,⟨Z1820,(R Z5586 u93 93),Z1820,Z1820⟩,⟨(R Z2713 u100 100),(R (R Z6362 u28 28) u92 92),(R Z2713 u100 100),(R Z2713 u100 100)⟩,⟨Z3864,Z7306,Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4022,(R (R Z7452 u28 28) u92 92),(R u1 Z13 1)⟩,⟨(R u1 Z814 1),(R Z5007 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1897,Z5631,Z1897,Z1897⟩,⟨Z2838,Z6422,Z2838,Z2838⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4447,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1072 u117 117),Z5245,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2185,(R Z5764 u117 117),Z2185,Z2185⟩,⟨(R (R Z3092 u58 58) u64 64),Z6600,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z456,Z4789,Z456,Z456⟩,⟨Z1358,(R Z5361 u100 100),Z1358,Z1358⟩,⟨(R u126 Z2382 126),Z6036,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3417,Z6860,Z3417,Z3417⟩⟩,⟨⟨Z618,(R Z4934 u78 78),Z618,Z618⟩,⟨(R u1 Z1663 1),(R Z5505 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2626,Z6244,Z2626,Z2626⟩,⟨Z3735,(R (R Z7128 u28 28) u92 92),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4069 u78 78),(R (R Z7590 u28 28) u92 92),(R u65 Z29 65)⟩,⟨(R u84 Z891 84),(R Z5035 u78 78),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u104 Z1961 104),(R Z5653 u100 100),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R (R (R Z2899 u40 40) u54 54) u64 64),Z6464,(R (R (R Z2899 u40 40) u54 54) u64 64),(R (R (R Z2899 u40 40) u54 54) u64 64)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4508 u100 100),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R (R Z1124 u88 88) u94 94),(R Z5288 u117 117),(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨(R u107 Z2235 107),(R Z5832 u117 117),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u126 Z3207 126),Z6640,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z491 u78 78),Z4828,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R u30 Z1453 30),Z5397,(R u30 Z1453 30),(R u30 Z1453 30)⟩,⟨(R u107 Z2434 107),Z6076,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3498,(R (R Z6922 u28 28) u92 92),Z3498,Z3498⟩⟩,⟨⟨(R u7 Z707 7),(R Z4951 u78 78),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1724,(R (R Z5524 u93 93) u100 100),Z1724,Z1724⟩,⟨Z2658,Z6290,Z2658,Z2658⟩,⟨Z3782,Z7160,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4240 u117 117),(R (R (R Z7689 u28 28) u88 88) u92 92),(R u1 Z45 1)⟩,⟨Z928,(R (R Z5053 u78 78) u117 117),Z928,Z928⟩,⟨(R u104 Z2076 104),(R Z5681 u100 100),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u121 Z2955 121),(R Z6508 u88 88),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z328 71),Z4670,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1169 71),Z5321,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2261,Z5954,Z2261,Z2261⟩,⟨Z3321,Z6696,Z3321,Z3321⟩⟩,⟨⟨Z546,Z4853,Z546,Z546⟩,⟨Z1557,(R Z5424 u93 93),Z1557,Z1557⟩,⟨(R u104 Z2498 104),(R Z6126 u88 88),(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3550,(R (R Z6998 u28 28) u92 92),Z3550,Z3550⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4972 u78 78) u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1760 u100 100),(R Z5565 u93 93),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2678,Z6328,Z2678,Z2678⟩,⟨Z3830,(R (R Z7250 u28 28) u92 92),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4368,(R (R Z7755 u28 28) u92 92),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R (R u84 Z1017 84) u88 88) u92 92),Z5209,(R (R (R u84 Z1017 84) u88 88) u92 92),(R (R (R u84 Z1017 84) u88 88) u92 92)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R (R Z5698 u100 100) u117 117),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u57 Z3020 57),(R (R Z6546 u28 28) u92 92),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z387,(R Z4743 u78 78),Z387,Z387⟩,⟨(R u57 Z1248 57),Z5341,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2310,Z5996,Z2310,Z2310⟩,⟨Z3357,Z6791,Z3357,Z3357⟩⟩,⟨⟨Z581,Z4891,Z581,Z581⟩,⟨(R Z1601 u93 93),(R Z5444 u100 100),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨Z2589,(R (R Z6196 u28 28) u92 92),Z2589,Z2589⟩,⟨Z3647,(R (R Z7072 u28 28) u92 92),Z3647,Z3647⟩⟩,⟨⟨Z780,(R Z4989 u78 78),Z780,Z780⟩,⟨Z1827,(R Z5591 u100 100),Z1827,Z1827⟩,⟨(R (R Z2744 u54 54) u61 61),Z6372,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3880,(R (R Z7354 u28 28) u92 92),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4036 u117 117),Z7472,(R u1 Z17 1)⟩,⟨(R u65 Z843 65),(R Z5013 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1921 u103 103) u117 117),Z5636,(R (R Z1921 u103 103) u117 117),(R (R Z1921 u103 103) u117 117)⟩,⟨Z2856,Z6436,Z2856,Z2856⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4468,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1076,(R Z5250 u100 100),Z1076,Z1076⟩,⟨(R u107 Z2217 107),Z5772,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨Z3105,Z6608,Z3105,Z3105⟩⟩,⟨⟨Z464,(R Z4795 u117 117),Z464,Z464⟩,⟨Z1379,Z5366,Z1379,Z1379⟩,⟨(R Z2396 u78 78),Z6048,(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3425,Z6867,Z3425,Z3425⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R (R Z4938 u78 78) u93 93),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨(R u65 Z1692 65),(R Z5510 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2634,(R (R Z6256 u28 28) u92 92),Z2634,Z2634⟩,⟨Z3753,(R (R Z7133 u28 28) u92 92),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4084 u78 78),(R (R Z7595 u28 28) u92 92),(R u65 Z33 65)⟩,⟨Z897,(R Z5039 u78 78),Z897,Z897⟩,⟨(R u104 Z1966 104),(R (R Z5659 u100 100) u117 117),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u104 Z2916 104),Z6480,(R u104 Z2916 104),(R u104 Z2916 104)⟩⟩,⟨⟨(R u7 Z304 7),Z4570,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1129,Z5298,Z1129,Z1129⟩,⟨(R u107 Z2239 107),Z5841,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6648,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4834 u117 117),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u62 (R u30 Z1504 30) 62),Z5403,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R Z2451 u103 103),Z6092,(R Z2451 u103 103),(R Z2451 u103 103)⟩,⟨Z3505,Z6937,Z3505,Z3505⟩⟩,⟨⟨(R u7 Z716 7),(R Z4956 u78 78),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1734,(R (R (R Z5528 u93 93) u100 100) u117 117),Z1734,Z1734⟩,⟨Z2662,Z6300,Z2662,Z2662⟩,⟨Z3801,Z7175,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4259 u93 93),(R (R Z7737 u28 28) u92 92),(R u65 Z65 65)⟩,⟨Z943,Z5195,Z943,Z943⟩,⟨(R u104 (R Z2080 u103 103) 104),(R Z5685 u100 100),(R u104 (R Z2080 u103 103) 104),(R u104 (R Z2080 u103 103) 104)⟩,⟨(R u121 Z2959 121),(R Z6520 u88 88),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4688,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1175 71),(R Z5327 u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2267 u43 43),Z5968,(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3326,Z6704,Z3326,Z3326⟩⟩,⟨⟨Z551,Z4863,Z551,Z551⟩,⟨Z1574,(R Z5428 u93 93),Z1574,Z1574⟩,⟨(R u57 Z2512 57),Z6136,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3609,Z7020,Z3609,Z3609⟩⟩,⟨⟨Z758,(R (R Z4976 u78 78) u93 93),Z758,Z758⟩,⟨Z1765,(R (R Z5577 u93 93) u117 117),Z1765,Z1765⟩,⟨(R u84 Z2696 84),Z6344,(R u84 Z2696 84),(R u84 Z2696 84)⟩,⟨Z3839,Z7265,Z3839,Z3839⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4374 u93 93) u100 100),(R (R Z7768 u28 28) u92 92),Z141⟩,⟨(R (R (R u84 Z1021 84) u88 88) u92 92),(R Z5225 u93 93),(R (R (R u84 Z1021 84) u88 88) u92 92),(R (R (R u84 Z1021 84) u88 88) u92 92)⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z5702 u100 100) u117 117),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u57 Z3033 57),(R (R Z6560 u28 28) u92 92),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4747 u78 78) u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1276 121),Z5347,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6004,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3375,(R (R Z6819 u28 28) u92 92),Z3375,Z3375⟩⟩,⟨⟨Z590,(R Z4921 u78 78),Z590,Z590⟩,⟨(R Z1605 u93 93),(R (R Z5450 u100 100) u117 117),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2605,Z6206,Z2605,Z2605⟩,⟨Z3661,Z7079,Z3661,Z3661⟩⟩,⟨⟨Z791,(R (R Z4994 u78 78) u100 100),Z791,Z791⟩,⟨Z1834,(R Z5595 u100 100),Z1834,Z1834⟩,⟨(R u126 Z2815 126),Z6386,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3884,Z7370,Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4056 u78 78),(R (R Z7524 u28 28) u92 92),(R u65 Z21 65)⟩,⟨(R u65 Z851 65),(R (R Z5017 u78 78) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1931,Z5642,Z1931,Z1931⟩,⟨(R (R Z2872 u103 103) u117 117),Z6444,(R (R Z2872 u103 103) u117 117),(R (R Z2872 u103 103) u117 117)⟩⟩,⟨⟨Z247,(R Z4476 u100 100),Z247,Z247⟩,⟨(R u30 Z1081 30),(R (R Z5254 u100 100) u117 117),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u107 Z2223 107),(R Z5784 u117 117),(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R Z3121 u92 92),Z6620,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨Z480,(R Z4799 u93 93),Z480,Z480⟩,⟨Z1386,Z5374,Z1386,Z1386⟩,⟨Z2415,Z6056,Z2415,Z2415⟩,⟨Z3441,Z6880,Z3441,Z3441⟩⟩,⟨⟨(R Z651 u93 93),(R Z4942 u78 78),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u65 Z1700 65),(R Z5515 u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2645,Z6266,Z2645,Z2645⟩,⟨Z3759,Z7146,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4098 u78 78),Z7628,(R u1 Z37 1)⟩,⟨(R u84 Z904 84),(R (R Z5043 u78 78) u117 117),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u7 Z1992 7),(R Z5665 u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2945 57),Z6488,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4633 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1139 7),Z5304,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2253,Z5856,Z2253,Z2253⟩,⟨Z3257,Z6660,Z3257,Z3257⟩⟩,⟨⟨Z522,(R Z4838 u100 100),Z522,Z522⟩,⟨(R u62 (R u30 Z1513 30) 62),Z5409,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6100,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3521,Z6964,Z3521,Z3521⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4962 u78 78) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1743,(R Z5532 u93 93),Z1743,Z1743⟩,⟨Z2666,(R (R Z6310 u28 28) u92 92),Z2666,Z2666⟩,⟨Z3818,Z7189,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4284,(R (R Z7745 u28 28) u92 92),(R u65 Z69 65)⟩,⟨(R u84 Z950 84),Z5201,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u57 Z2093 57),(R Z5690 u100 100),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2963 121),(R Z6528 u88 88),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4724,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1203 u20 20),(R Z5332 u93 93),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u107 Z2274 107),Z5978,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3335,(R (R Z6721 u28 28) u92 92),Z3335,Z3335⟩⟩,⟨⟨Z559,Z4867,Z559,Z559⟩,⟨Z1584,Z5435,Z1584,Z1584⟩,⟨(R u121 Z2542 121),Z6168,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3632,Z7049,Z3632,Z3632⟩⟩,⟨⟨Z764,(R Z4980 u78 78),Z764,Z764⟩,⟨(R Z1790 u43 43),(R (R Z5581 u93 93) u117 117),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2703,Z6354,Z2703,Z2703⟩,⟨Z3860,Z7294,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4392 u93 93),Z7800,(R Z164 u20 20)⟩,⟨Z1032,(R (R Z5231 u93 93) u117 117),Z1032,Z1032⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5706 u100 100),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z3048 121),(R (R Z6568 u28 28) u92 92),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4768,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u30 Z1305 30),(R Z5352 u100 100),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2336,Z6016,Z2336,Z2336⟩,⟨Z3384,(R (R Z6841 u28 28) u92 92),Z3384,Z3384⟩⟩,⟨⟨(R Z596 u92 92),(R (R Z4925 u78 78) u100 100),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1614,Z5470,Z1614,Z1614⟩,⟨Z2611,Z6220,Z2611,Z2611⟩,⟨Z3670,Z7092,Z3670,Z3670⟩⟩,⟨⟨Z804,(R (R (R Z4998 u78 78) u100 100) u117 117),Z804,Z804⟩,⟨Z1873,Z5605,Z1873,Z1873⟩,⟨Z2826,Z6400,Z2826,Z2826⟩,⟨Z3947,(R (R (R Z7434 u28 28) u88 88) u92 92),Z3947,Z3947⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4010,(R (R Z7449 u28 28) u92 92),(R u1 Z9 1)⟩,⟨Z809,(R Z5004 u78 78),Z809,Z809⟩,⟨Z1893,Z5615,Z1893,Z1893⟩,⟨Z2833,Z6416,Z2833,Z2833⟩⟩,⟨⟨(R u84 Z184 84),(R Z4420 u93 93),Z7828,(R u84 Z184 84)⟩,⟨Z1047,Z5241,Z1047,Z1047⟩,⟨Z2177,Z5732,Z2177,Z2177⟩,⟨(R u121 Z3059 121),Z6592,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z440,(R Z4785 u93 93),Z440,Z440⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z5358 u100 100),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2347,Z6026,Z2347,Z2347⟩,⟨Z3412,(R (R Z6847 u28 28) u92 92),Z3412,Z3412⟩⟩,⟨⟨Z603,(R Z4931 u78 78),Z603,Z603⟩,⟨(R (R (R Z1656 u88 88) u94 94) u128 128),Z5496,(R (R (R Z1656 u88 88) u94 94) u128 128),(R (R (R Z1656 u88 88) u94 94) u128 128)⟩,⟨Z2620,Z6236,Z2620,Z2620⟩,⟨Z3729,Z7110,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4065 u78 78) u93 93),(R Z7587 u88 88),(R u65 Z26 65)⟩,⟨Z873,(R Z5030 u78 78),Z873,Z873⟩,⟨(R u104 Z1953 104),(R Z5649 u117 117),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R (R Z2877 u103 103) u117 117),(R (R Z6454 u28 28) u92 92),(R (R Z2877 u103 103) u117 117),(R (R Z2877 u103 103) u117 117)⟩⟩,⟨⟨Z289,(R (R Z4500 u100 100) u117 117),Z289,Z289⟩,⟨Z1108,Z5270,Z1108,Z1108⟩,⟨(R u107 Z2230 107),(R Z5828 u117 117),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u126 Z3198 126),Z6630,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z488 u78 78),(R Z4819 u93 93),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R Z1392 u92 92),Z5379,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u107 Z2428 107),Z6068,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3471,Z6897,Z3471,Z3471⟩⟩,⟨⟨(R u30 Z666 30),(R (R Z4948 u78 78) u117 117),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨Z1712,(R Z5520 u93 93),Z1712,Z1712⟩,⟨Z2652,Z6284,Z2652,Z2652⟩,⟨Z3776,Z7154,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4200 u93 93),(R (R Z7648 u28 28) u92 92),(R u1 Z42 1)⟩,⟨Z909,(R Z5048 u78 78),Z909,Z909⟩,⟨(R u104 Z2070 104),(R Z5670 u100 100),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u121 Z2952 121),(R Z6502 u88 88),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4658 u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1148 7),(R Z5313 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2258,Z5861,Z2258,Z2258⟩,⟨Z3318,Z6670,Z3318,Z3318⟩⟩,⟨⟨(R u107 Z535 107),(R Z4847 u100 100),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5418 u93 93),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u104 Z2489 104),Z6118,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3546,(R (R Z6994 u28 28) u92 92),Z3546,Z3546⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4968 u78 78) u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1757,(R Z5549 u93 93),Z1757,Z1757⟩,⟨Z2672,Z6322,Z2672,Z2672⟩,⟨Z3827,Z7220,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4319,(R (R Z7751 u28 28) u92 92),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1000 84),Z5206,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u121 Z2119 121),(R Z5695 u100 100),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z6538 u28 28) u92 92),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4738 u78 78),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1235,(R Z5338 u93 93),Z1235,Z1235⟩,⟨Z2287,(R Z5988 u88 88),Z2287,Z2287⟩,⟨Z3352,(R (R Z6783 u28 28) u92 92),Z3352,Z3352⟩⟩,⟨⟨Z576,Z4886,Z576,Z576⟩,⟨Z1597,Z5441,Z1597,Z1597⟩,⟨(R (R Z2581 u54 54) u58 58),Z6188,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3642,Z7061,Z3642,Z3642⟩⟩,⟨⟨Z776,(R Z4986 u78 78),Z776,Z776⟩,⟨Z1821,(R Z5587 u100 100),Z1821,Z1821⟩,⟨Z2735,(R (R Z6364 u28 28) u92 92),Z2735,Z2735⟩,⟨Z3866,(R (R Z7310 u28 28) u92 92),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4026,Z7461,(R u1 Z14 1)⟩,⟨(R u1 Z817 1),(R Z5009 u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1902,Z5632,Z1902,Z1902⟩,⟨Z2839,Z6424,Z2839,Z2839⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4453 u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1073 u93 93) u117 117),Z5246,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2186,Z5766,Z2186,Z2186⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6602,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z459,Z4791,Z459,Z459⟩,⟨(R Z1363 u28 28),(R Z5362 u100 100),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u126 Z2386 126),Z6040,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3418,Z6861,Z3418,Z3418⟩⟩,⟨⟨Z620,(R Z4935 u78 78),Z620,Z620⟩,⟨(R u1 Z1666 1),Z5507,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2631,Z6248,Z2631,Z2631⟩,⟨Z3737,(R (R Z7129 u28 28) u92 92),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4072 u78 78),(R (R Z7591 u28 28) u92 92),(R u65 Z30 65)⟩,⟨(R u84 Z892 84),(R Z5036 u78 78),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u104 Z1962 104),(R Z5655 u100 100),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R (R Z2900 u54 54) u64 64),Z6468,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z296,(R Z4512 u100 100),Z296,Z296⟩,⟨(R (R Z1126 u88 88) u94 94),Z5291,(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨(R u107 Z2236 107),(R Z5833 u117 117),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z6642,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R Z492 u78 78),Z4831,(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R u30 Z1455 30),Z5398,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2437,Z6080,Z2437,Z2437⟩,⟨Z3500,Z6923,Z3500,Z3500⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4952 u78 78) u93 93),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1726,(R (R Z5525 u93 93) u100 100),Z1726,Z1726⟩,⟨Z2659,Z6292,Z2659,Z2659⟩,⟨Z3786,Z7167,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4244,(R (R (R Z7690 u28 28) u88 88) u92 92),(R u65 Z62 65)⟩,⟨(R Z938 u20 20),(R Z5054 u78 78),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u104 (R (R Z2077 u100 100) u103 103) 104),(R Z5682 u100 100),(R u104 (R (R Z2077 u100 100) u103 103) 104),(R u104 (R (R Z2077 u100 100) u103 103) 104)⟩,⟨(R u121 Z2956 121),(R Z6510 u88 88),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z330 71),Z4674,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1171 71),Z5322,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2262,Z5956,Z2262,Z2262⟩,⟨Z3322,Z6698,Z3322,Z3322⟩⟩,⟨⟨Z547,Z4860,Z547,Z547⟩,⟨Z1558,(R Z5425 u93 93),Z1558,Z1558⟩,⟨(R Z2503 u128 128),(R Z6128 u88 88),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3572,(R (R Z6999 u28 28) u92 92),Z3572,Z3572⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4973 u78 78) u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1761 u100 100),(R Z5574 u93 93),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2680,Z6336,Z2680,Z2680⟩,⟨Z3833,(R (R Z7253 u28 28) u92 92),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4369 u93 93),(R (R Z7757 u28 28) u92 92),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R (R u84 Z1018 84) u88 88) u92 92),(R Z5210 u100 100),(R (R (R u84 Z1018 84) u88 88) u92 92),(R (R (R u84 Z1018 84) u88 88) u92 92)⟩,⟨(R u121 Z2126 121),(R Z5699 u100 100),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3022 57),(R (R Z6548 u28 28) u92 92),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4744 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1265 121),Z5342,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2313,Z5998,Z2313,Z2313⟩,⟨Z3359,(R (R Z6796 u28 28) u92 92),Z3359,Z3359⟩⟩,⟨⟨Z583,Z4892,Z583,Z583⟩,⟨(R Z1602 u93 93),(R Z5446 u100 100),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨Z2596,Z6200,Z2596,Z2596⟩,⟨Z3649,Z7073,Z3649,Z3649⟩⟩,⟨⟨Z782,(R Z4990 u78 78),Z782,Z782⟩,⟨Z1828,(R Z5592 u100 100),Z1828,Z1828⟩,⟨(R u126 Z2809 126),Z6374,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3881,(R (R Z7355 u28 28) u92 92),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4042,(R (R Z7491 u28 28) u92 92),(R u1 Z18 1)⟩,⟨(R u65 Z845 65),(R Z5014 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1922 u117 117),Z5637,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2858,Z6438,Z2858,Z2858⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4473 u100 100),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1077,(R Z5251 u100 100),Z1077,Z1077⟩,⟨(R u107 Z2219 107),Z5773,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R Z3118 u128 128),Z6614,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨Z469,Z4796,Z469,Z469⟩,⟨Z1381,Z5370,Z1381,Z1381⟩,⟨Z2401,Z6050,Z2401,Z2401⟩,⟨Z3427,Z6870,Z3427,Z3427⟩⟩,⟨⟨(R Z647 u78 78),(R Z4939 u78 78),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u65 Z1694 65),(R Z5511 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2635,Z6260,Z2635,Z2635⟩,⟨Z3754,(R (R Z7134 u28 28) u92 92),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4092 u78 78),(R (R Z7596 u28 28) u92 92),(R u65 Z34 65)⟩,⟨(R u84 Z901 84),(R Z5040 u78 78),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1968,(R Z5660 u100 100),Z1968,Z1968⟩,⟨(R (R Z2926 u88 88) u128 128),Z6482,(R (R Z2926 u88 88) u128 128),(R (R Z2926 u88 88) u128 128)⟩⟩,⟨⟨(R u7 Z306 7),Z4582,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1132 7),Z5300,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u107 Z2240 107),Z5852,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6650,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R Z517 u43 43),Z4835,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R u62 (R u30 Z1507 30) 62),Z5405,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2454,Z6094,Z2454,Z2454⟩,⟨Z3506,Z6939,Z3506,Z3506⟩⟩,⟨⟨(R u7 Z719 7),(R Z4959 u78 78),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1735,(R (R Z5529 u93 93) u100 100),Z1735,Z1735⟩,⟨Z2663,Z6302,Z2663,Z2663⟩,⟨Z3803,(R (R Z7178 u28 28) u92 92),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4260 u93 93),(R (R Z7741 u28 28) u92 92),(R u65 Z66 65)⟩,⟨(R u84 Z945 84),(R Z5196 u100 100),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u104 (R (R Z2081 u100 100) u103 103) 104),(R Z5686 u100 100),(R u104 (R (R Z2081 u100 100) u103 103) 104),(R u104 (R (R Z2081 u100 100) u103 103) 104)⟩,⟨(R u121 Z2960 121),(R Z6522 u88 88),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4693 u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1177 u88 88),(R (R Z5328 u93 93) u100 100),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u107 Z2269 107),Z5972,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3327,Z6706,Z3327,Z3327⟩⟩,⟨⟨Z553,(R Z4864 u117 117),Z553,Z553⟩,⟨Z1577,(R Z5429 u93 93),Z1577,Z1577⟩,⟨(R u57 Z2518 57),Z6138,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3610,(R (R Z7043 u28 28) u92 92),Z3610,Z3610⟩⟩,⟨⟨Z759,(R (R Z4977 u78 78) u93 93),Z759,Z759⟩,⟨(R Z1787 u43 43),(R Z5578 u93 93),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2697,Z6346,Z2697,Z2697⟩,⟨Z3854,Z7270,Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z159,(R (R Z4376 u93 93) u100 100),Z7769,Z159⟩,⟨(R (R (R u84 Z1022 84) u88 88) u92 92),(R Z5227 u93 93),(R (R (R u84 Z1022 84) u88 88) u92 92),(R (R (R u84 Z1022 84) u88 88) u92 92)⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R Z5703 u100 100) u117 117),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z3045 121),(R (R Z6562 u28 28) u92 92),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4748 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1277 121),Z5349,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6006,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3376,(R (R (R Z6829 u28 28) u88 88) u92 92),Z3376,Z3376⟩⟩,⟨⟨(R Z593 u92 92),(R Z4922 u78 78),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1606,(R Z5452 u100 100),Z1606,Z1606⟩,⟨Z2607,Z6208,Z2607,Z2607⟩,⟨Z3663,Z7083,Z3663,Z3663⟩⟩,⟨⟨Z794,(R (R Z4995 u78 78) u100 100),Z794,Z794⟩,⟨Z1838,(R Z5596 u100 100),Z1838,Z1838⟩,⟨(R u126 Z2816 126),Z6390,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3885,Z7375,Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4057 u78 78),(R (R Z7527 u28 28) u92 92),(R u65 Z22 65)⟩,⟨(R u65 Z853 65),(R Z5018 u78 78),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R Z5643 u117 117),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R Z2873 u117 117),Z6446,(R Z2873 u117 117),(R Z2873 u117 117)⟩⟩,⟨⟨Z267,(R Z4484 u100 100),Z267,Z267⟩,⟨Z1082,(R Z5255 u100 100),Z1082,Z1082⟩,⟨(R u107 Z2224 107),Z5786,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R (R Z3123 u92 92) u128 128),Z6622,(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩⟩,⟨⟨Z481,Z4800,Z481,Z481⟩,⟨(R Z1388 u92 92),Z5375,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R Z2423 u43 43),(R Z6058 u88 88),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3443,Z6881,Z3443,Z3443⟩⟩,⟨⟨Z653,(R Z4944 u78 78),Z653,Z653⟩,⟨(R u65 Z1701 65),(R Z5516 u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2646,Z6268,Z2646,Z2646⟩,⟨Z3760,Z7148,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4114 u78 78),Z7629,(R u1 Z38 1)⟩,⟨(R u84 Z905 84),(R Z5044 u78 78),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u7 Z1993 7),(R Z5666 u100 100),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6492,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4636 u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1141 7),Z5306,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2254,(R Z5857 u117 117),Z2254,Z2254⟩,⟨(R Z3258 u128 128),Z6662,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u107 Z523 107),(R Z4839 u100 100),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5410,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z6108,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3522,(R (R Z6972 u28 28) u92 92),Z3522,Z3522⟩⟩,⟨⟨(R u71 Z733 71),(R Z4963 u78 78),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1744,(R Z5534 u93 93),Z1744,Z1744⟩,⟨Z2667,(R (R Z6312 u28 28) u92 92),Z2667,Z2667⟩,⟨Z3821,(R (R Z7192 u28 28) u92 92),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4286,(R (R Z7746 u28 28) u92 92),(R u65 Z70 65)⟩,⟨(R u84 Z952 84),Z5202,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u57 Z2102 57),(R Z5691 u100 100),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2964 121),(R Z6530 u88 88),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4734 u78 78),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1204 u20 20),(R Z5333 u93 93),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R u107 Z2275 107),Z5980,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3337,(R (R Z6738 u28 28) u92 92),Z3337,Z3337⟩⟩,⟨⟨Z561,Z4881,Z561,Z561⟩,⟨Z1585,Z5437,Z1585,Z1585⟩,⟨(R u121 Z2547 121),Z6172,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3633,Z7050,Z3633,Z3633⟩⟩,⟨⟨Z765,(R Z4981 u78 78),Z765,Z765⟩,⟨(R Z1791 u43 43),(R (R Z5582 u93 93) u117 117),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u84 Z2705 84),Z6356,(R u84 Z2705 84),(R u84 Z2705 84)⟩,⟨Z3861,(R (R Z7297 u28 28) u92 92),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4396 u93 93),Z7801,(R Z165 u20 20)⟩,⟨Z1034,(R Z5232 u93 93),Z1034,Z1034⟩,⟨Z2169,(R Z5707 u100 100),Z2169,Z2169⟩,⟨(R u121 Z3055 121),Z6572,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4771,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1322,(R Z5353 u100 100),Z1322,Z1322⟩,⟨Z2342,Z6018,Z2342,Z2342⟩,⟨Z3385,(R (R Z6842 u28 28) u92 92),Z3385,Z3385⟩⟩,⟨⟨(R Z597 u92 92),(R Z4926 u78 78),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u30 Z1620 30),Z5471,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2612,Z6224,Z2612,Z2612⟩,⟨Z3672,(R (R Z7097 u28 28) u92 92),Z3672,Z3672⟩⟩,⟨⟨(R Z805 u78 78),(R (R Z4999 u78 78) u100 100),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨Z1874,Z5610,Z1874,Z1874⟩,⟨Z2827,Z6404,Z2827,Z2827⟩,⟨(R Z3974 u78 78),(R (R Z7444 u28 28) u92 92),(R Z3974 u78 78),(R Z3974 u78 78)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37636 ok37636)
