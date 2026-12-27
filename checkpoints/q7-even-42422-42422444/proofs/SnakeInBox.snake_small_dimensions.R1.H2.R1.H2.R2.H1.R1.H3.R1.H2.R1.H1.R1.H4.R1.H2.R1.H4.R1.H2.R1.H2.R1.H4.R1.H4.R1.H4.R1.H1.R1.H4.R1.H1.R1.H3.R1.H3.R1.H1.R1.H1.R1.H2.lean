import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s11925 : Store4 := (node (node (node (node (node (lf 155653) (lf 1531272257522401300) (lf 819754096684089396) (lf 155653)) (node (lf 7822122132367603810436) (lf 137454725906634) (lf 954875276826345536) (lf 7822122132367603810436)) (node (lf 3959857203) (lf 3244303) (lf 137998105427980) (lf 3959857203)) (node (lf 12027736546106405347394) (lf 3359091) (lf 138003608223800) (lf 12027736546106405347394))) (node (node (lf 1409359877) (lf 66526426882133) (lf 1053942375476838454) (lf 1409359877)) (node (lf 10404368996933625331722) (lf 2023603) (lf 8456536128) (lf 10404368996933625331722)) (node (lf 34638441930791) (lf 3195173) (lf 1130525562327777302) (lf 34638441930791)) (node (lf 48933703852041) (lf 10201686080) (lf 138002265931850) (lf 48933703852041))) (node (node (lf 1269899) (lf 12913288357932669026382) (lf 100064014680118) (lf 1269899)) (node (lf 14966841503) (lf 8121147449) (lf 117655797973078) (lf 14966841503)) (node (lf 35738356244535) (lf 3162439) (lf 138000118136864) (lf 35738356244535)) (node (lf 44535388921869) (lf 10201530426) (lf 108857020432392) (lf 44535388921869))) (node (node (lf 1204243) (lf 1843420) (lf 117656200593466) (lf 1204243)) (node (lf 32438747504683) (lf 794689) (lf 16844619784) (lf 32438747504683)) (node (lf 15235326147) (lf 3359067) (lf 138002265882662) (lf 15235326147)) (node (lf 14966972619) (lf 85770363420700) (lf 891820484265033796) (lf 14966972619)))) (node (node (node (lf 548883) (lf 1098999269653250196) (lf 963869282075672628) (lf 548883)) (node (lf 152837888065559) (lf 69826438324327) (lf 963886874261880896) (lf 152837888065559)) (node (lf 12148170899) (lf 3162391) (lf 1130507970007253012) (lf 12148170899)) (node (lf 117661100425350) (lf 3408249) (lf 138001460625470) (lf 117661100425350))) (node (node (lf 13221601413) (lf 1558297154224275530) (lf 100062269538358) (lf 13221601413)) (node (lf 1286173) (lf 1728691) (lf 128651317035072) (lf 1286173)) (node (lf 1107989974220161174) (lf 3309863) (lf 137999044362266) (lf 1107989974220161174)) (node (lf 58829979639883) (lf 9329115200) (lf 138003608223824) (lf 58829979639883))) (node (node (lf 9887797112474035109892) (lf 123160269340830) (lf 116553870213178) (lf 9887797112474035109892)) (node (lf 158336117121052) (lf 2056413) (lf 8456552538) (lf 158336117121052)) (node (lf 11732696719620923932718) (lf 3490121) (lf 16844980256) (lf 11732696719620923932718)) (node (lf 1695823) (lf 112160387563596) (lf 855768595756941338) (lf 1695823))) (node (node (lf 10403094675) (lf 15772442819) (lf 8456536122) (lf 10403094675)) (node (lf 11476942986) (lf 3318163) (lf 138001997414408) (lf 11476942986)) (node (lf 55530505183301) (lf 3514795) (lf 16845226022) (lf 55530505183301)) (node (lf 12396644407632502292552) (lf 117653516058668) (lf 12396644407632502292552) (lf 12396644407632502292552)))) (node (node (node (lf 1597573) (lf 103367511432038939215151174) (lf 954862085102796852) (lf 1597573)) (node (lf 7895918115861830975622) (lf 811091) (lf 117654455763008) (lf 7895918115861830975622)) (node (lf 1387137825643986964) (lf 3162395) (lf 137998775926806) (lf 1387137825643986964)) (node (lf 48933166964805) (lf 3539321) (lf 1130512371275055172) (lf 48933166964805))) (node (node (lf 17716813828) (lf 15101304989) (lf 100064014368822) (lf 17716813828)) (node (lf 86322065875085) (lf 8523817079) (lf 8053882952) (lf 86322065875085)) (node (lf 66524279136309) (lf 3391797) (lf 1130511268944838682) (lf 66524279136309)) (node (lf 99740291233317385788735498) (lf 9329164408) (lf 138003608354910) (lf 99740291233317385788735498))) (node (node (lf 918820095354028164) (lf 53332690018385) (lf 8053588026) (lf 918820095354028164)) (node (lf 2886000675) (lf 8523735135) (lf 123153759010912) (lf 2886000675)) (node (lf 12819284126) (lf 3211601) (lf 138001460477988) (lf 12819284126)) (node (lf 7449747535) (lf 128653061980266) (lf 108857557303332) (lf 7449747535))) (node (node (lf 46732801187861) (lf 1603336999258325028) (lf 128651317035066) (lf 46732801187861)) (node (lf 24741897609229) (lf 3227913) (lf 1130485979237498892) (lf 24741897609229)) (node (lf 117111747289221) (lf 3506533) (lf 1130514568553513002) (lf 117111747289221)) (node (lf 5839167571) (lf 8456241196) (lf 5839167571) (lf 5839167571)))) (node (node (node (lf 1597587) (lf 1108003719927611542) (lf 954863182198292534) (lf 1597587)) (node (lf 1253524) (lf 2056437) (lf 8456454208) (lf 1253524)) (node (lf 1098981675319574676) (lf 3211553) (lf 1130511268676403222) (lf 1098981675319574676)) (node (lf 48933166964745) (lf 3383707) (lf 138001997496390) (lf 48933166964745))) (node (node (lf 221195) (lf 53332690034775) (lf 1053942375477100598) (lf 221195)) (node (lf 12819095707) (lf 8523800663) (lf 112158239916108) (lf 12819095707)) (node (lf 1414162721943142426) (lf 3391803) (lf 1130525562596212762) (lf 1414162721943142426)) (node (lf 1053954476615417994) (lf 100065759150134) (lf 104458973855752) (lf 1053954476615417994))) (node (node (lf 1302663) (lf 15101313244) (lf 112157031759930) (lf 1302663)) (node (lf 1324087980348203042) (lf 1040481) (lf 137998104625160) (lf 1324087980348203042)) (node (lf 5033746499) (lf 3473749) (lf 16845226020) (lf 5033746499)) (node (lf 6375989319) (lf 85770363158556) (lf 7305793463174249873470) (lf 6375989319))) (node (node (lf 117108525703317) (lf 13208400238163494748198) (lf 117653516124224) (lf 117108525703317)) (node (lf 4228243495) (lf 3195149) (lf 1130496974353940492) (lf 4228243495)) (node (lf 116561924366468) (lf 3457387) (lf 138000118693930) (lf 116561924366468)) (node (lf 1744981) (lf 128651317035052) (lf 1744981) (lf 1744981))))) (node (node (node (node (lf 286725) (lf 1098999269653364932) (lf 98960341942324) (lf 286725)) (node (lf 1237015) (lf 137454725906602) (lf 112156897542208) (lf 1237015)) (node (lf 3959873587) (lf 3260687) (lf 1130485979774369812) (lf 3959873587)) (node (lf 12027736550504854519879) (lf 3506547) (lf 16845226040) (lf 12027736550504854519879))) (node (node (lf 2483101701) (lf 66526426882121) (lf 100063611666486) (lf 2483101701)) (node (lf 10404369013426299748362) (lf 2056403) (lf 8053899328) (lf 10404369013426299748362)) (node (lf 31339772698647) (lf 3162407) (lf 137998776516630) (lf 31339772698647)) (node (lf 12101460469257547055112) (lf 10201686106) (lf 138002265997386) (lf 12101460469257547055112))) (node (node (lf 1400971) (lf 12913288357382577635406) (lf 1053942376416755766) (lf 1400971)) (node (lf 999903581552459926) (lf 8120901689) (lf 117656200626262) (lf 999903581552459926)) (node (lf 69823350956091) (lf 3227975) (lf 138001460477984) (lf 69823350956091)) (node (lf 1495237412451287052) (lf 10201579578) (lf 108857557303304) (lf 1495237412451287052))) (node (node (lf 1543675923) (lf 6913040483) (lf 128649974726714) (lf 1543675923)) (node (lf 58827026571307) (lf 3187075) (lf 16844636168) (lf 58827026571307)) (node (lf 13624729795) (lf 3473755) (lf 16844980262) (lf 13624729795)) (node (lf 14966972615) (lf 85770363666460) (lf 107758045757508) (lf 14966972615)))) (node (node (node (lf 548899) (lf 1761367) (lf 98962757910580) (lf 548899)) (node (lf 1252047979033059346) (lf 69826438324303) (lf 116554944118848) (lf 1252047979033059346)) (node (lf 1482805) (lf 3227927) (lf 137998642298900) (lf 1482805)) (node (lf 117661570228358) (lf 3449251) (lf 138001460691006) (lf 117661570228358))) (node (node (lf 13221666949) (lf 1558295504352788506) (lf 100062403756086) (lf 13221666949)) (node (lf 18143888236565) (lf 9224480056518695862450) (lf 8456699968) (lf 18143888236565)) (node (lf 135252212596886) (lf 3195179) (lf 1130496975293464602) (lf 135252212596886)) (node (lf 58829979607107) (lf 9060728896) (lf 16845226064) (lf 58829979607107))) (node (node (lf 85771370446980) (lf 123160269275294) (lf 123151745286202) (lf 85771370446980)) (node (lf 158336117375009) (lf 2056381) (lf 128651317035098) (lf 158336117375009)) (node (lf 11732696719070832541742) (lf 3195211) (lf 16845226016) (lf 11732696719070832541742)) (node (lf 5436465227) (lf 117657945702486) (lf 7231979445490303877146) (lf 5436465227))) (node (node (lf 10403111059) (lf 15772442787) (lf 128649974825018) (lf 10403111059)) (node (lf 15704875146) (lf 3350935) (lf 138002265882632) (lf 15704875146)) (node (lf 55531042054213) (lf 3375461) (lf 1130507971483648042) (lf 55531042054213)) (node (lf 1513254010252525640) (lf 6040322092) (lf 1513254010252525640) (lf 1513254010252525640)))) (node (node (node (lf 1204359) (lf 122609976533143) (lf 1008905281033994292) (lf 1204359)) (node (lf 7896026205551422750854) (lf 811059) (lf 117655797940288) (lf 7896026205551422750854)) (node (lf 1387139475112755220) (lf 3195163) (lf 1130496975025029142) (lf 1387139475112755220)) (node (lf 40136939708425) (lf 3187075) (lf 138001863344196) (lf 40136939708425))) (node (node (lf 145140366778372) (lf 14832804045) (lf 7822338321638029361206) (lf 145140366778372)) (node (lf 990895282651873428) (lf 8121147495) (lf 8456699976) (lf 990895282651873428)) (node (lf 66524816023607) (lf 3473717) (lf 1130512368456482842) (lf 66524816023607)) (node (lf 129206375243971) (lf 85772108496924) (lf 5905874952) (lf 129206375243971))) (node (node (lf 148439304617994) (lf 53332690018337) (lf 8456241210) (lf 148439304617994)) (node (lf 15235113123) (lf 8523735103) (lf 8456700004) (lf 15235113123)) (node (lf 35738356228129) (lf 3375445) (lf 138002265882660) (lf 35738356228129)) (node (lf 5302214727) (lf 10201579640) (lf 5906235428) (lf 5302214727))) (node (node (lf 99516071190675) (lf 195719848296484) (lf 8456699962) (lf 99516071190675)) (node (lf 3154468903) (lf 3260681) (lf 1130488178260787212) (lf 3154468903)) (node (lf 116561924366530) (lf 3539301) (lf 138000118448170) (lf 116561924366530)) (node (lf 6107603027) (lf 1008923970718318636) (lf 6107603027) (lf 6107603027)))) (node (node (node (lf 1597603) (lf 9076798001593970114710) (lf 100061598400566) (lf 1597603)) (node (lf 1269787) (lf 2056439) (lf 123153356161088) (lf 1269787)) (node (lf 134152566751380) (lf 3244321) (lf 1130512368188047382) (lf 134152566751380)) (node (lf 48933703852101) (lf 85772108652572) (lf 138001997561926) (lf 48933703852101))) (node (node (lf 352267) (lf 69825498701915) (lf 100064014581814) (lf 352267)) (node (lf 14966579355) (lf 7986798679) (lf 112158642733132) (lf 14966579355)) (node (lf 12685058205) (lf 3244351) (lf 137999044952090) (lf 12685058205)) (node (lf 1053955576127045770) (lf 100065759199286) (lf 891820483057057800) (lf 1053955576127045770))) (node (node (lf 1695879) (lf 15101313244) (lf 1053954470104891450) (lf 1695879)) (node (lf 1324114368627269666) (lf 1040449) (lf 137998775795720) (lf 1324114368627269666)) (node (lf 13356277955) (lf 3490133) (lf 138000118136870) (lf 13356277955)) (node (lf 7449731143) (lf 85768618377244) (lf 882809985938522174) (lf 7449731143))) (node (node (lf 99516071190661) (lf 61030076604459) (lf 6711476288) (lf 99516071190661)) (node (lf 7449468967) (lf 3244301) (lf 1130507969470382092) (lf 7449468967)) (node (lf 1630279) (lf 3285391) (lf 138001460478008) (lf 1630279)) (node (lf 1531272257522516036) (lf 8456699948) (lf 1531272257522516036) (lf 1531272257522516036))))) (node (node (node (node (lf 548869) (lf 1098999269653364884) (lf 98960878862388) (lf 548869)) (node (lf 152835740327954) (lf 137454725709994) (lf 112158239719488) (lf 152835740327954)) (node (lf 12282405043) (lf 3293455) (lf 1130488178797658132) (lf 12282405043)) (node (lf 12027736550504854511682) (lf 3252619) (lf 1130512370872401982) (lf 12027736550504854511682))) (node (node (lf 2483134469) (lf 66526426865737) (lf 100064014319670) (lf 2483134469)) (node (lf 85772310036618) (lf 2056371) (lf 8456552512) (lf 85772310036618)) (node (lf 34638307581975) (lf 3227943) (lf 137999044313114) (lf 34638307581975)) (node (lf 1663051) (lf 10201686136) (lf 1130525565817438282) (lf 1663051))) (node (node (lf 1663115) (lf 123710025162911) (lf 1053942376819408950) (lf 1663115)) (node (lf 53330676293661) (lf 1693419988264353848) (lf 117656200724566) (lf 53330676293661)) (node (lf 69823350956087) (lf 3293511) (lf 138001997414432) (lf 69823350956087)) (node (lf 120960038027460) (lf 10201530432) (lf 5906235400) (lf 120960038027460))) (node (node (lf 1812127763) (lf 7181475939) (lf 8456454202) (lf 1812127763)) (node (lf 58827831877675) (lf 3219847) (lf 138000118136840) (lf 58827831877675)) (node (lf 1613893) (lf 3277151) (lf 16845045798) (lf 1613893)) (node (lf 122059683872966) (lf 128649974464556) (lf 108857557385286) (lf 122059683872966)))) (node (node (node (lf 1204357) (lf 52232775720983) (lf 98964100087860) (lf 1204357)) (node (lf 118209782161559) (lf 69826438291535) (lf 116556286296128) (lf 118209782161559)) (node (lf 1387139475112869924) (lf 3277079) (lf 1130488178931875862) (lf 1387139475112869924)) (node (lf 963883583311200390) (lf 3473785) (lf 1130525565012131902) (lf 963883583311200390))) (node (node (lf 1237127) (lf 15101305045) (lf 1053942375476887606) (lf 1237127)) (node (lf 18143888236557) (lf 2007253) (lf 112158239719496) (lf 18143888236557)) (node (lf 1107989974220161174) (lf 3244331) (lf 137999044509722) (lf 1107989974220161174)) (node (lf 99739700883462732043010058) (lf 8456552459) (lf 138003608223832) (lf 99739700883462732043010058))) (node (node (lf 112159649513604) (lf 122609909481630) (lf 6711410746) (lf 112159649513604)) (node (lf 1335331) (lf 1810621) (lf 8456699994) (lf 1335331)) (node (lf 1564854) (lf 3490125) (lf 16844636196) (lf 1564854)) (node (lf 5436465223) (lf 10201530458) (lf 882809985133166624) (lf 5436465223))) (node (node (lf 14161207443) (lf 195719848542276) (lf 8456552506) (lf 14161207443)) (node (lf 128654337392778) (lf 3178761) (lf 138003608223752) (lf 128654337392778)) (node (lf 55531042086981) (lf 3391845) (lf 1130511270018580522) (lf 55531042086981)) (node (lf 1513262256791076936) (lf 128649974513708) (lf 1513262256791076936) (lf 1513262256791076936)))) (node (node (node (lf 1597579) (lf 1108007568553951430) (lf 98964503052340) (lf 1597579)) (node (lf 10268885140) (lf 679987) (lf 117656200593472) (lf 10268885140)) (node (lf 103915996995733) (lf 3244315) (lf 137998776074262) (lf 103915996995733)) (node (lf 48933703852103) (lf 3219847) (lf 1130525565414785092) (lf 48933703852103))) (node (node (lf 145140366778372) (lf 14832803997) (lf 954863184614424630) (lf 145140366778372)) (node (lf 990895282651873420) (lf 8121147479) (lf 954875279242330188) (lf 990895282651873420)) (node (lf 66524816023605) (lf 3506485) (lf 1130514567479771162) (lf 66524816023605)) (node (lf 927853687049044106) (lf 10201530412) (lf 882809985133166600) (lf 927853687049044106))) (node (node (lf 1302667) (lf 6510338129) (lf 8456306746) (lf 1302667)) (node (lf 55528894341157) (lf 69826438225983) (lf 8456700006) (lf 55528894341157)) (node (lf 4362592289) (lf 3391829) (lf 16844980260) (lf 4362592289)) (node (lf 6375989323) (lf 819740900128636956) (lf 882809985133166630) (lf 6375989323))) (node (node (lf 117110136283283) (lf 61029808136231) (lf 112155286896704) (lf 117110136283283)) (node (lf 4228243499) (lf 3293449) (lf 137998104821772) (lf 4228243499)) (node (lf 112163408068740) (lf 3359079) (lf 138000118513706) (lf 112163408068740)) (node (lf 6107619411) (lf 8456454188) (lf 6107619411) (lf 6107619411)))) (node (node (node (lf 7158066364012550996100) (lf 53332287348821) (lf 100062269489206) (lf 7158066364012550996100)) (node (lf 50031738724379) (lf 2023651) (lf 123153758814272) (lf 50031738724379)) (node (lf 134153036538004) (lf 3277089) (lf 1130514567211335702) (lf 134153036538004)) (node (lf 44535120437257) (lf 100065759813686) (lf 1130525565549002822) (lf 44535120437257))) (node (node (lf 614411) (lf 69825498701911) (lf 1008906380545622070) (lf 614411)) (node (lf 12819095703) (lf 16577650871) (lf 116556286427220) (lf 12819095703)) (node (lf 12685050012) (lf 3277119) (lf 16844619808) (lf 12685050012)) (node (lf 1679437) (lf 100065759707190) (lf 107757508788232) (lf 1679437))) (node (node (lf 1695903) (lf 15101313244) (lf 112158642372666) (lf 1695903)) (node (lf 1324114369164197927) (lf 991329) (lf 137999044263944) (lf 1324114369164197927)) (node (lf 13624713411) (lf 3539285) (lf 138001460477990) (lf 13624713411)) (node (lf 7449862223) (lf 85769960554524) (lf 891817185193279550) (lf 7449862223))) (node (node (lf 117110136316053) (lf 1630363545429098570) (lf 8053653568) (lf 117110136316053)) (node (lf 7449600047) (lf 3162383) (lf 1130512367516958732) (lf 7449600047)) (node (lf 56630687899719) (lf 3309935) (lf 138001997414456) (lf 56630687899719)) (node (lf 1531272257522515988) (lf 7822239241346715402292) (lf 1531272257522515988) (lf 1531272257522515988))))) (node (node (node (node (lf 286739) (lf 9003002017000365523092) (lf 954862082686713908) (lf 286739)) (node (lf 152837887811602) (lf 1126029114627145898) (lf 112158642372672) (lf 152837887811602)) (node (lf 12148170915) (lf 3326223) (lf 137998641709076) (lf 12148170915)) (node (lf 113263053914246) (lf 3375481) (lf 1130514569895690302) (lf 113263053914246))) (node (node (lf 10000375941) (lf 52232909840411) (lf 954863182198341686) (lf 10000375941)) (node (lf 86871821664394) (lf 1859763) (lf 128650914381888) (lf 86871821664394)) (node (lf 135252682399922) (lf 3260711) (lf 137999044345882) (lf 135252682399922)) (node (lf 58829979623499) (lf 9060679744) (lf 138002266177610) (lf 58829979623499))) (node (node (lf 1155085) (lf 123160269340878) (lf 100064014827574) (lf 1155085)) (node (lf 158333969637404) (lf 2056427) (lf 117656200872022) (lf 158333969637404)) (node (lf 69823216705591) (lf 3342663) (lf 138002265882656) (lf 69823216705591)) (node (lf 120960038027404) (lf 10201579584) (lf 7231979437793722482700) (lf 120960038027404))) (node (node (lf 10134659219) (lf 7181492323) (lf 123153758814266) (lf 10134659219)) (node (lf 90068884532267569981440010) (lf 3252619) (lf 138001460477960) (lf 90068884532267569981440010)) (node (lf 46734412161093) (lf 3318163) (lf 138003608223782) (lf 46734412161093)) (node (lf 53331750395977) (lf 116553870213164) (lf 53331750395977) (lf 53331750395977)))) (node (node (node (lf 1335429) (lf 52232641372183) (lf 98964502741044) (lf 1335429)) (node (lf 6715326495144419672198) (lf 13503584176538181550126) (lf 116556688949312) (lf 6715326495144419672198)) (node (lf 1387139475112869908) (lf 3293463) (lf 137998775877654) (lf 1387139475112869908)) (node (lf 44535120453701) (lf 3506553) (lf 138001460871230) (lf 44535120453701))) (node (node (lf 1630343) (lf 15101305037) (lf 100063611715638) (lf 1630343)) (node (lf 15944730714125) (lf 2007221) (lf 116556286296136) (lf 15944730714125)) (node (lf 35737953558581) (lf 3375413) (lf 1130507970409906202) (lf 35737953558581)) (node (lf 99740291233317385855918090) (lf 9060728952) (lf 16845226072) (lf 99740291233317385855918090))) (node (node (lf 112160656171146) (lf 1843297) (lf 6845628474) (lf 112160656171146)) (node (lf 2617548835) (lf 137455329837244) (lf 123153758863456) (lf 2617548835)) (node (lf 1564830) (lf 3178833) (lf 16844783652) (lf 1564830)) (node (lf 6376005711) (lf 10201530468) (lf 882809985133166628) (lf 6376005711))) (node (node (lf 1220629) (lf 195719848542244) (lf 128650914381882) (lf 1220629)) (node (lf 128654337392778) (lf 3211529) (lf 16845225992) (lf 128654337392778)) (node (lf 117111747289283) (lf 3457381) (lf 1130512369530224682) (lf 117111747289283)) (node (lf 1728595) (lf 8053588012) (lf 1728595) (lf 1728595)))) (node (node (node (lf 1335443) (lf 1108007568553951382) (lf 98964503199796) (lf 1335443)) (node (lf 10268885140) (lf 1666396739890462770) (lf 8053801024) (lf 10268885140)) (node (lf 134153036538034) (lf 3178785) (lf 1130507970141470742) (lf 134153036538034)) (node (lf 44535120453641) (lf 3416479) (lf 1130514570432561222) (lf 44535120453641))) (node (node (lf 106507) (lf 1826911) (lf 954863185017077814) (lf 106507)) (node (lf 10671579287) (lf 8121147447) (lf 112158642487372) (lf 10671579287)) (node (lf 34638576050203) (lf 3522869) (lf 137999044706330) (lf 34638576050203)) (node (lf 1053955576194228362) (lf 98966248079412) (lf 891817184522125320) (lf 1053955576194228362))) (node (node (lf 1695883) (lf 53332689952801) (lf 954875276826345530) (lf 1695883)) (node (lf 10773132750418740527108) (lf 1040505) (lf 128651317149802) (lf 10773132750418740527108)) (node (lf 1597507) (lf 3424597) (lf 138003608223780) (lf 1597507)) (node (lf 7449731147) (lf 8633895967397272535068) (lf 7231979454286396899370) (lf 7449731147))) (node (node (lf 99516339658901) (lf 13208400242012121219142) (lf 116553870278720) (lf 99516339658901)) (node (lf 7449468971) (lf 3178765) (lf 137998104838156) (lf 7449468971)) (node (lf 116561454579844) (lf 3441003) (lf 1130525563669954602) (lf 116561454579844)) (node (lf 14430150867) (lf 123153758814252) (lf 14430150867) (lf 14430150867)))) (node (node (node (lf 872488965) (lf 48934106603593) (lf 100062403706934) (lf 872488965)) (node (lf 10404224881745549475850) (lf 2023635) (lf 8053882944) (lf 10404224881745549475850)) (node (lf 1499191) (lf 3293473) (lf 137998776270870) (lf 1499191)) (node (lf 48933166948361) (lf 10201686074) (lf 138001997742150) (lf 48933166948361))) (node (node (lf 1155211) (lf 69825364451415) (lf 100064014663734) (lf 1155211)) (node (lf 14966579351) (lf 16577642678) (lf 116556689244244) (lf 14966579351)) (node (lf 1564735) (lf 3547567) (lf 16844636192) (lf 1564735)) (node (lf 44535388921925) (lf 10201071674) (lf 107758045659144) (lf 44535388921925))) (node (node (lf 113260301992070) (lf 1843422) (lf 116556688949306) (lf 113260301992070)) (node (lf 10847144912193109418018) (lf 991297) (lf 16844587016) (lf 10847144912193109418018)) (node (lf 14161584323) (lf 3359063) (lf 138001997414438) (lf 14161584323)) (node (lf 13893198023) (lf 85770363207708) (lf 891820483728162884) (lf 13893198023))) (node (node (lf 117110136283269) (lf 1630361895557480490) (lf 8456306752) (lf 117110136283269)) (node (lf 3691421747) (lf 3211535) (lf 1130525561656688652) (lf 3691421747)) (node (lf 12027664488512367419458) (lf 3482023) (lf 16845045816) (lf 12027664488512367419458)) (node (lf 1531270608053633044) (lf 8633895980591412068404) (lf 1531270608053633044) (lf 1531270608053633044))))))
set_option maxRecDepth 524288 in
private def p11925 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x14a402a82c7015a027e04f813701d6156a04fc0650072032404f40b9824604942bd40b18162047c0a680b9024a091e10e824705eb008c2a84247804214bc032808301860b2401982ed07260c24043820b04c2091a10ec5890342162a064c31506260e141ca830b0632021c06480c58416093c12340b98162047c0a6802105960b24294855d007201940a08145078602e405480b3013e01e418a831308be15941c2839506160c64043821d019102e616483d9018a098423340b1804200c4294839706120e4c17682e50a9900c60188021000603ec29d4031872e0c241c982ed000600c407d806380461562010c0630176159c03180210c9a156a010c06300420bd405c855d007603d41f54021803e008427b80b10a0d0bd6163860085e703f42bc41d983260602044c25703d9018e05d80b90c0a018c04485170a4203e40ea81d900a60c041c2832500aa0b1c30380d90c56144a044c06301120bc607c8002800f0154163860701b218ac2a0400385e20d9c19480d9000e000c1fa42f185ea0c3c30e423d83ba17fa044c0630c0a02e4152829b025a02ec02a86330a86163401882ed05e20bcc1c9838506f60c2418d831d010a022421d8061047a0fe21ffc43b0286106a18ec31d061a0154042808900c208e41fcc0a501520322031c0630c0a0fe4278801f017614840ea80b90a2e03e40ec83ea87f3181405d852103aa02e428b80f903b2014c17e839305da02c430b850283b300ec01b851307ca13c20eac2c703aa076428e85f50a35018e05c81250c6600c4176839305fa0c2403180f30c9a15aa031c0b90176163416383f90a12018c043820f0b0a17d42c3803d03aa014a1fcc0b90176163405884fb006e014c0ea81cf03b218bc2c343ed817a049a1f2c03f0c110e5e032808486730e5c19c40c7818e021430d831a86ab0a6c1518214863f014c188c31100650a661cb835481c30404087404b858e0f9407085ec804f009c14c814d004e012c14cc2990a5e0c7c16383f902860fb21f2c2c70c8a0b1c222814308590a6630282a5053604a418f82c7053210b4254814707ca145a14cc2a5053604a418f82c70532050c0a0844485330a9414d81290a2e0f94163857b05960a64152811707fe04d422143e58af6048c2ae431f858e0f92070c1450841009e01382c708de17b2013c2a50536190401386050256192a013c2c7004e1924222864100970a9414d86470255009e32086130a560384324852701e213cc323802706ce0ca43038528804f1494286803f061e0c7c2828027009602a416c80c88c8f02f40a7464382020432320c6470c9214bc302864105b6190a324c647023e1924325855d023e192c3028517024615ea326c0410c11192e05c81508c93047c323814d0a5d191e09f86470c92050c152829b024e0b1c2164649827e0b1c22282a50536049a323c2c70c8b051c0a084a88c871814152829b058e04a42164641854a0a6c16381290889181605b86048163010405846338082007c01084fb0a1202c603480b1014917a6295827b0a6913762f484dc8c0307640ea86328be30154300428d8be20a32282c08500ca018c282428d86060c9c029828d01bd18fe16f83f08c7b0b1c2b885f50add037630380dd04ea15ba31dc0530646181a31cc0850a2518de13d85608c6b0b1c0eb81db0c6715842fa855e8c63014c30c808a8b4706642d1462f858e18b62fa8598894f129c16b84a88c2f008401846158ac209d42cb450b858e14a429a82750bea14ca265c2db05be135a237c2d708dd0d1e14b861506d50b4616884ca8647185c192421383c6084a17bc0ad00a6012417e839305ed0ba60cc857485c7007c174803501b60bb400582e306820602183c1d703b6165a175c34700a60bac18342e986460ca417182e905da0d1428542e780a60bf418082e305ce0bb41a1850b8a1600d2315c0cd01dd18a606880da8c4f055c0c3460f823e183a312c2750301188e2fd801701dd084e109824c8c43007c018461f8bea167230ec03100020212301c60300a5186e1c2830a8c330c2c30bc3850601180e18185f18be20212285c0050301140601c803b0a550fce01183eb8062014c188c60305d90b96011803081c70fcc19140a187d6184c2bc854b029e030405e80b90b62148c29d85ff05ca019401d82c70142014c07080e308e2027c231831104760b8c18b80c88143019405042e58a1602b401f850081430bf417f830105c60b94173831706260c2c06480a10472021a1fac08500620c241f9c39305d90fae1f983f505b60faa1f9c3f307e20b7c1fd461587320e02309c2c70c23010c075460f8c160362306c2e70602014a1f9c14f05920b1c151829b018202f405c85b10a7608fc11d82270b4e17d410d825d07e5182e194805305d20c12304c2c701d5181602086048c0f034406c460580d6029a301c39305f9142e05480ab015a142c2808601804e012a2ffc2c703b207542fec59f0bea169a2fdc041014d0cc60f1825885770e5c1984211857605f4108438b855a07dc11a807904090d5e1c5835686c30e641b0435f87320d7a2fcc21f0bef07c40fd45f5808a077c0b181ba8be700bc0c345f186f60c322f7c05700b600722f6c2c708e117ae16482608bd313ac11384ec849300bc0ad8186848f092402e824686db0e5c1b645e7845e0b3a115c1a70455) (ReplayFast.packedGroup 6 0x78c0318512809709d40d58572806b033409f8007054a0a6c16385a70ad200d401081a9042604b4291804b00ca04942a58421013a031a01ac569027e00c401c800700a60bf41c982ed006a167c10981e30a46018e1268065024a082c3184035806a06642d7403580c600d2001c125000500ce03281250c6100160028032819b03cc2d882c7019a17d42ce81db0072159c07d827503060b1c2fa82e70b39060e16385f50b3a065c2d4414b84ea11aa066c0f30b6216940eb814b0b1a159c07985b1019a15dc07b8039000e054408f863a819b00e400382c70086159c077815101f60334307414b81e616c40eb803901fa014c17f83950656159c309857704f604dc06880e68193065c02282c70191048602982fd07260d3c180838506860114163819703da07ac11c81bd02fe055c0dc40c9830e060c0ab8239019206e2079c23d007203cc09080a101ee014c1808385064a0d0c17e8393069e0b1c0d885f503ba052c0e94089811214fa0e9c03901ee014c0ea821c82970b1c2fa800703a6052a0eec1dd0b31075600381d502950876003814f0ab90756182836706fa03dc0ea420d823e05420eec0f7000e158c2c480d104ea054408f80de8297053c2c24121836203cc01c813701ea077416a823d00a60bf4181839306f60d3c19e814b05aa0b1c2fa846d047a048413a820d0ac504862af81210af908360cb81ed04720d5423041dd8ad203d411e805305fa0c041818393070a0dec1a78343067a0b1c2fa859f047a07742d581d3832e074a0eec14b0242160a0e9c045058e08fc11d817f03d2055c0de81b881e703cc0d880450c110286050858e81e703cc16381b10bea08f401c85790ab615ac07d860d064a03ec0038151023e0372079c2c7036201140e980eb01e5076613a82e681e70b5411e8039027e00c4029830506ce0df4079855b03ab09d414741d3808a0b1c07585788363089c2d3823d0072158407d83f30aa506ae0e58159030f065c0c040f98ace03e40c38556831b0e4c1a781ea80030004019418780a6008c188415585460a6c0bd821b0ad6144c2bb8579041e0b54261400b826e0b1c00541538a46075c28e41498c7a075c2bc40db80ba036a091c2c70bf903ce31e82270aed036e2b580f70b1d03260de81e88183009c2f4853a816309ec0d840a985aa089c1f0405d81ea0bca005c27b05a611c2004c0f5026e002400580a30356039a01bc5f50b490086183859f03a6169a003c007017a0084018c03101f603f42ae40318ad203e42c740218062008401b853b0b6217fc01c805300b30bf41c982ed05ca156201bc007017a00c401082c7006e159c2c6853900b215dc09b805d03ae076c04fc61f0b49017602c857701a2008429c803900ba0154163805305fe0c041ca838506560d0c073827b0b4a17d40dd859d02ae057413a81d90b29016601085390072017402c8055058e03bc00d80cd037616940eb80b904ea061c2ce403783ba008402e8055058e027c0138529006e140429585e900a609ec2fa81bb0602142c299815702ba0e14298834303b100de010805d00b2015416380ef07ca006c06684f3006e02e413a81870a65027e0ee803900a60bf41c982ed013e0b9429e409f83ba00e40298301070a0d0c04f80a906060dec1b282fd07260bb400380bd00aa0b1c06082d50162089c061c0eb0ae1030602a82c701d615aa058c24104a615d401082cb05920f9405a83e1015a0b9427a40a980ba015416381a50376006c0ab815d01de15b42ad863d04ea076204fc05500ba0b1c00380bd03ba00e4029830306f60cf404f81bb02ae17d41808385068602a429f85490a8a065c31240a98062001c164825d058e015402e80bd03ba00e4029830306f60cf404f81b7037a17d417e8393069e02a416a813708da119c12b862f04ea158a054c5890b0a095c0cb81e8813f0b1c04f80a90162161a054c2d5026e05540a4409f858e150c2a3813704f6089c23140078062001c0108055058e14342888521007202a40ea809f0a2603bc00d852301f602e402e805905360a8c13a851b042e063205cc60b01b5027e0038523000e144407980310a420754010850d058e027c28e80b1844e02ae13d82d0813f02a402e8055058e17d40dd851b02ae057413a8519032606041a283670652036a018c007017e030428b850f0062054c28a4031800e02fc28880a90042143401c80c10a2e03e4163809f01b6148c13a851b0bea14740eb805305fe0e5419580310a2604dc13d80e68153015416380cd01a203bc289409f817e001c010850d00721444060851701f20ca41b3830500a60c941c2833b065a00c428980d1026e0524073828b0a4500c602a8608800f00c404f80a9048e00c40108525013e00c40a6811f000e03cc309854081530084292812501f2001e1cb830d06f60c9c003409f806214fa041c3ff028205142324031810600c408f814c806302c404180310182159c0108529072e0c241c983170196095c2b140318062048c06080210a5a1604032854f05ca0bb41c98309010e08342bf40838042027c041852f072e0c241c9821d05da0bd40194083813e0bc404f80830042030c05885290aba019406480c7015213da04fc0830042030c05c85290aba032427b809f015302a405585f10a0d0c5622982d708a1027e010852900aa0b1c04f40c98042)) (q (ReplayFast.packedGroup 6 0x180a01ec1c90002009c01e803b00a60c041c2830b009209ec2b080630a39012629180630ad100f60e480570096156c289803d024a014c30c8638808f015c0008027058e14cc29d85f501d617a201ac049058e015c00380a7002e03bc0308605054a0a6c096804703c200d202cc27b0a2500d602e81c90002009c02c805b0076014c1808385061600d413a852300c7049404240598392015c01b85a70ac2012c28e80d10076018a023c605054a0a6c096817b058e015c00380a7002e03bc02e80610032065c0e481e5037206f4041805902aa00ec023408380ba16c42bb85670a4200ec13a80d100c70494146844080b3017402c805b0076048202dc57904ea156a02cc05d00b600ec02c405b8af2156c28982d5024a1102024c0010a7603f40cb81c9004e14a413a80630bd2078429c805b0091018e00083e505c613ca02dc0010a7614a413a817b01fa07240f2853905aa0eb402cc05305fa0c041c98385069e0d0c06440138082029c009805e809b000400382c70a5e15ac02086228097000400382c70a6a188c2b8404780a6063417e4037807a0bac0d540358c6e15a2002c13705aa1192000c0010007001c0a74001800216240008003000e0a9414d82c7000a072401b824b049e011c2cc85f5042604b40a98083006a18d4092843b051610e201ac0870612152c1c98034808f076c2d54037858e08f42d881db03ae00dc0554029815a02a2002c001007200c402982fd07260bb41728554800300040e681d10396048a000c001000e0b2400282610495001600080030072078c0f0803100a60bf417f830107260e541c2834f06960d0c002855f0ac215a40ac804b00c5001601c805305fe0e541a581e103c6015c00182c7000a065c0628597005206bc13d804c800b00e402982ff072a0d2c17e839305da078c0f08003008e165c01480050359011e01c805303b20162000c00300720b1c023805b013e00042c2802f0bea161c01880a100a60bfc1ca834b0c4e022204fc2c7039e072c04f400180b6011c001803101560b1c2fa803900a60bfc1ca834b000600040d080a3017204dc23280b10b5d02e6181837b06ca0bfc1ca834b000600e40658058814700bc313400185fe0e5418982fd07260bb400180390172030c09b8001014502c605880cc81870b1c2fa830306f60d9417f83950696000c01c805901860b5412082510c2615d2055c59d0b3e0b5423281370c2615ba02dc04700060b1c02b805b0b1a16142fa858701421824055856a811302c40d6856b03820f9427d405b8392011c0018039058e00c402982ff06060e541bd834b06ca02242fa80c700b2016c065813701621194066c2d50b49032e16480c305aa09040f381ad096e18f41f281c6818716942bb81ad07ca070427f405b808e000c0e480390062014c02c808906060dec1b280c70342016c0ab80c304160622061c1c9018616b2063c30306f60d940e4800300b2031c16a82550481031e0e4803901f1030e16a824281730bf41c982ed0009022602b8003058e16742cf82d508ca04dc026c0eb0add00a602b81bd037e07042c884fd00520132023c031039a00e40238052809702c40e0855b07ca13da024c2d50991011e180838506860bf41c9834f05da01640cb81cd000a061c13a80890acd00d618b80ca8007033400380030bd6092a00fc2c7008a06ea001c0cd03c6007c0018585000e054408f80a1039200e42af80fb0c26014c19180dc803f007c00180a1039200e42b180fb04ea184c05c80d10ae5007e00180cd0142007c07b81e1039200e4003805306020e141a18325043a034413a81ab01be08342c3401f8006033405081e10392015c01c801f018600d402483e50ab603ec175804a806b0b2402381c1038e00d2061c2c7018500d6163845b08ba0a2422c401f800603340e48039000e027401a801f00920f940a7856a8093184c27c4035819a07843098570803f007c0ac81c100920bec17c8385072a0d0c1a880628013049413d84208007000c0048035058e17d40d2812303a2166201ac00903b607342d540098006011416380cd03c206ec0ae85f5000e092c0db81bd02ae0934105803501ea00e402982fd07260d3c180838506860024127862f0b3606840f4400982fe06640c98592800700d406680070012039c06385970426147407a80030ac1031e06680350012039c09b81d703520b1c003813f054a0a6c01080c70ad2084c092812d0841039e0bd8020801300d407a80cd0072001c0298301070a0c2c00480e70016165c10981e301e61472073c009006a03d401c805306020e1418580cd010f001c062824d0416031c0328086818f167c1098522806700e401940c583c6167a004c035026e002400585a305a61152004c5a7006a03d401c805306020e141a182ff072a0cac18982fd07260d3c09b80cd001216ac03181a701ce03442b44063832e05fc06281e8806b03341638035008a07840dd801b00c603bc0d2863d03b615e2031c1e1008a0b1c0dd801b01de001c0f0824b049e011416381bb02ba055c0db81bd034a18f42b6818303260d041c9834f03d215ca01ac0cd000e00d403181db004205240178043018d060e003824d04160ba40bf4063806a0334309806281e70934032820b010d031e0f1805e80c703f401c805306020e141a180070ae2156c025856f0426) (ReplayFast.packedGroup 6 0xb7c1e3415d808a057400e41d78256049c05e803683ab078c2f941d183aa0fea0e3c4730282111a04ac1c703a100b6016809480db04ac03682aa83ab135c072847283a7041c084801c83a311440a3842e839f01dc00941cd878e0f4c09a83b6839705041e141c98892051c21341c7828a050c21141c384620b3a0d2c1a50262062a0e0c47704461222047c219011e08520dfc1bd07e106c60d8822a837b03fc06d41b582da06d20ddc3ef05b60fea0dcc4b3036f0b6c23e41b582d612b2030c0610455046e08d80d6836306c405b418583de061206dc0d501b5039e0ff811b01cd05ce06a817283630d841b541af82da035c0d6c11b04e506ae0b385f8835307cc11541a5826a109a0c6c49508fe0844252418b8822101c09983fc83130ac415b82b30881061e116825c830b059401940d983e205ac07480d906e1060e0f981f10981038e071814a8303134c16d849e82ff0b7c243417b815e070a0bcc259024105560aa837082e703fc086416381d2101206ec1c301ba09c20afc267051209f207cc2dd01f10446042811082b305b4073414b8296046616f811882af0dc41b980850106044414a81fe82ab020c1004153856a12520a8c16d04d9052e1f182db07b9052624282db097504fe0b685f6826f04dc16d82d7092d04de24c82df0999043e09b82db021d04de24782df097d04b6117825c824b132c25341218242048e16e82df05ae1272090c12105b60b84268412189560b6424d411d823a02fe16f80be823b105c16d840c8237020c1b8411985ae0f7a08bc2db05be11ca089c16b0bf1043e16b848c81fb0b5c25040f985ae104a075c40d017f0b5c207402d817e00b2063c2ad01d5008e01180c681ef08b401e4031846600c206bc1f303f5032606a811301ae09ca061c2bd019102ae05580c281eb07dc10c40f38bde17ca077c15d00a10186030836281db02141c882c481d707dc15e82aa81d305ac073c26504d9038e118825c81bf05a413640a982d602a206ec06506e1036e132826f015702ac1b9403f845e00fa02bc05701b3020c0fd40d780ba0cca068c0ff021d029e11680a6807f011401f81c6819f099407281a704fd03361d482db0761032e02e826c819302340fb8033042e08640f18248815b173405685ca818f033c06b40c580f6004a05bc26504e101ae1ab8376807702dc035803a800b078c00240b583be02d2061c26304dd030611682ce817308b401940b582c617ca058c173002205e2055c085021902a614c836d04da0a440fd40a783ee00f2052c1050099028e132827e805b0264016400384d6000a050c22f0389027e0f982288127033c17280e301b10246082800a811f02fc016408b810e05da044c01b02e9019e033802c810f05840af82aa810b0cfc19b408386d20d6a032c3690699018e1b4834880c30dfc1bc405d86fe0dba029c39900a5016e1cc837480b30e54190405787060a5a029c381052d014602281b4809f00fc028404d855e046a025c2c70505012602180e8808f010c076403d855a0812016c02d011d00ee0168092807300fc0274037805a024201ac2ad041100ce156820280630ab41034029858e0a12013c2c7050d0096163828080430abc08c4013855e0472005c2af022d002602080a4800b00bc0c5400384d20072000c0030136009c00084eb09de09ec32684e480070b1c0018055000a03ac0604005800a001e00084e6800b0004275803105960b24152829b000a04b400383e5016a00e400082c709c6136c27784df09c2136409281d7004a02b41eb82f7034e0f52003c2a5053600140968006800b000c05f800105960b2427784dd09da137c00284e507ca02d401484d8800f000400484e48007184c00080130182000c01a84e7054a0a6c09680db058e04dc00385610a3a169c0688065024a109421082d50512169406f81e3049a0ca41058367061e022a003c2a5053604b406d817b000e0084092800b0a45001e09b82c7083610840d48227000e09ec2b485b1018a09341058032806b0004273829b000603041528013025a04dc01a85610a3a169c30a8125083d00d600180c1054a0a6c009812d001304dc0044021801615a2004c001058e138c26d800909dd004e00180c100020b1c27184e709d613bc09b827b08c61374109814b09d1000e272800180060002003c0590a4500060008027000e0b1c009852f0142010405386330032008401d80f704f6161c2fa81bb0b0a07242c48197063d00860268013806a000400382c70042004c02285f5037614cc00c80a6802700d40038013058e184401e4021806200d40008007058e00dc126820b0042069402281bb003600640ab85fb0a7614a428581db030a0d141b3832901de0004314852a806f00c401a8001000e0b1c01081a5008a06ec00c815702ba17ec298853b0a72142c0c981db05aa06041d682ea804300d400380210026000429b4021806200d4003801302f60084000853b0a5214d413a8036807b00040604035800200d40248057000e0b1c01880470a6e1814053801700c203bc316803c8093015c0008027000e0b1c2d581e10a6e1684053827b002e03bc2b94047853605ec01a8001054616ac29b85630b5209d430282d50a3e086c10784c4806b00d401881c900ae001c16380470c0a029c00b806101de00f40d285f50c7a157c28d803b024a))) (q (q (ReplayFast.packedGroup 6 0x76c03d809d032a098c06540778242001c09d8077000202e40da806080ef07840a6802f009f01dc029400b876a0f3c1e481690089001e003812100160a9415781c2808b175c2e780f10b8d010613480248063128c16d84d480430b5c0db4009808a026c25e40078242053401882af0012179c0208001012a001a004c009002703f40c0400980620484062804f029a008405881e10102004c004810f029605ac03c408183c2076c03d809d010205ac08d8136813b0254112807b83fa07240a181450831008603e80208083004c005807b054e010204dc16702d612e2022c16902d612d2020c045004900c6018814d00820e841ce802f073e0e6c1d183a5013a04cc2e440318062004a047c001041100c60188011003207840a38031002204840ea825e8103098c13680df02d6041c2198141090100c609080310043066c0104031824208b4047803300620abc040817100020182047c2a90015020603a812103ee02e4018805d011e0a84005403182de00c203cc0ad0b8d01de05a80d280cb055409f406187a20ecc1e583cd07820f3c1e480610769017e15780b900ea03d404380f280bb02e40ad806880a701740298193033a177202ec5db0b6a065c2ec40538b6e063c2dc4045808a06cc1084029809600a40228002808716cc2e981970ba100660158176802300640088080806300c4005403b82d606b40894001841e00040924035836a048a000c001003f06d4090400185be000409181d9006a073c0fd801e806b0b7c16b81df037d007e16b810f09420464243813702b205b40f981a706d60dc4073836100ca05ec0d4400185be03f416b8001092a007c0674001821e000409181c703b1000601a8001026207d40978409003e1012000c0350002014c20583db091600ec03883350106010a029c035056e070406782c5071202a4087403b88160f6c0f6848a806b00d4098811c806b048c067822d056e0644029806f01ee00d40f781650075014e0c8822d056e01dc02e80530922102c11180ed0899014e132826d030a014a02ec2b706e60174042838d00bd01de15b832f070e017e06882c50446102201dc0fd04ca0692000c1d9024608c40008077027602cc01d80968003078c000401f84460362000c1230462076415b807903f2026c072813b01660704162838906da0a6402f813b055e04b40e1814d003e0002072c12300f20adc0fc81c1058a0e241b6829900be04b411b81bd03e20e1c1af82d70319017e0fc81ab01d2017a04dc1f9056e01bc03b81c1058a0e241b682bb01a2058c2054079824608c40ec82b700f205cc09d80b30136071c0e082c5089203941c48103027105ce091817302ba07020b9c2b7058a0e2415d815d02e501e615b806f00f201dc20380d1010a0e440e082c48357122c248847b0356120a0dfc2d7023a06fc07e41bd88120fa40de8490832303fc0c840e5889203941f341918206100a0b9c48b07ce05cc2034031855200c2083c16b02d2115a018c107032200c40e9421183a6002a021c4910086122a0fdc07d014d076e0ed81fa84170b7c105420f85be0b5c2184203848a061a100c2d705ba10f20fac1310266102a07ec2df01f9034e0698028832301fc0fa4069832205d405c400980d200220fac0750039078606781b8805b00b412e40cf85ae0b7c23f4061813a07d403080ce82bb08d4130415582aa05720e9c15503a500760aa801c80d701ac0ff405f88ea017c23c41b5845e09820d0c4af036a12c2001c1550005066e15480f682ab066c1d382d70755054602a814e817705b40aa8150803f02ec0f085fb0032007a0cfc0df04c60d1a077c0ef04b1037e13180de819705ac065820081db03b4070419b85b60b7c1d74199859a0cc205cc1f7017104e619c8138832b083c108419183ee080a0a3c147042606640ca81910b79051e0a381a1033e066c2e041a18bbe06842dd4147828e17820f3c2630442032c2fb409980f20262060c2ad0181032e0658358828f051c2f241df83be079a0e5c48f00e20f7a086c0d506da0aec086826e802f003c00b8080811700ac04540e782da039a0e3c22d00fa00f601e82a9009905c616382ce806305c40184161820a01ec02640c7859a031a0a3c213033a170a09fc1610049017e110813e805f071c0e58145028e0efa00ac02f00be00542f94213842616fc0cb85e28427063c0c985c483f707ec23681410881084621f84a1028211a2107c20f0852051c226420f828a050c20e41db83f605140a1841e8397071c0e583c6838f076c1de4095812a071a106c2dd07ed076e0ed83ba83fb10dc22f8141091d010e0f8822103f9009e0228043004d082e16b8494821b0a4c086420987a6081e16d83c4834b0d1c136418b81aa02aa097c1a5031610d4097848c818f091412d40bd85b6131a036c2ad024e04ac05e806d018e00da044c00f011108160fb82bd011a0862101c0a7045a00ac01941fb894a113c0a3842a81df0784077416182c205d20f6c07101a101460f0805081a7184402480d3004907ae0808052839f04ec0e741e9845a09820e2c0b50389077e0ef84310262103a0f3c447095604bc20b41e383c604720f2c2d70399078e16b82df026210c20efc133026a10020d2c1a5031504a6153829d025107760f981fe83b7050c1dc41c7838e12aa0e0c1c10442089423c41d985ae) (ReplayFast.packedGroup 5 0x43c0f3849480370264002401585ae005200bc2330185005620a8135094900460b581690901003600081de8017000400682d700220b74005400d8002004400a82d7041a0354006401581f200460da8004800705ac001400d85ba080407f80ab099d001607e801702460b5c00a8011001a009416082c30046006c16f811f019e1254252826301be05f41b5837100b6018c13c8277034603ec0498187000a010a006c2df05ae00541618001021e1294131800d0175009616b801500020732011c05d0409005600b80010029006e0b480ce802b0b7c00a80bf05ae114c254810101b60fc200ac2df0029006611280ce802b0b5c09e80190036103c080801480370b1c16e80c10895006616b840f07e2123c006816d01910046091800103c6004200bc2d702fd0056252818b07e1004616b817f019e000405f818900220b7c08084a501be067c1b981ef010a038403780f70395004608b8452801f0b5c31f400d8396103a005c413026210f2001c22501ad000600f8001000604ec04840038002002c00a800d000600a40378181001e043c008818300d500460188125026e05240d3815f03a2028a007c181029205a40dc400d802a000c014807d00c1002600481a0800700040828003001e00340b080490045000e0088029002e01cc00c800100360054066801700e6000c04882cd004a01440bc4017802e0002008c001020a00a403a807d00fe0044001802b058e01b2015c00101220b34014807f00ea0a7c0158065006500ae044803280530294000402782da06c200ec1af090d002e15e800a802f005c024801d0017041409583ed0015008e0eb801d853a012a00ac00101220b3400a4019809200a200ac2610245004602a8151004e00dc094400b820a053c09340078172043a000c0070032002c0908015057e05340f082cd003a00040088023009a0424016402385960abc08a808a8003001c09d8019003a07840a6810b016200e401580010012171c2da862105de016430885cf0baa0114011402b829a006400e81e10162013a00ac007029a048406381b5003200740f080b100a6066400a401d83c201ec04a809d032a0b5c0b5820f05be0adc22981db0206098c02b81f3026d0066005807d000e0b3401e400b803e00640058007059a00f40584019800e04840f0802f029a014c05a81990be601040474011814202d4029400b800e04ec0058011000e002c0908115059600640da8088803301d401582af02aa006415f808702ea00fc00e40198406019c02f829d004a023a008c0110031002e00381e1027601dc00b806f029a01e40f0813b059a013c000804700a6071401c800a80f3)) (q (ReplayFast.packedGroup 4 0x1c00480b706e2099406e808306d60d84090809f03ba004411b80af01c5002e0058007824207840b2816b000d002e005810f024206d4090822d017203bc0208068801704dc00481210002047401080710016052a010c15703ba09c41ae82930221002600d80d5001100460f980268007000c008401d800600c200dc00303750056001801a801f000c0a440058956000e07e800f000200540018005021a02fa00ac389002a000a006c21f03c1002e118826080070b7c0f080fd026e002c08782250006020c1c782d7001a10c415b82c4801703f4091815d001500660b581e0802b0b5c16f82dd093a001400c82df002a0074162401985be0b5c01080230032123a011c4a1000a029c05c83f100de05940648001081d008600282d705be0b1415984a4803b082c11180ce802f00140ef400d800a0032008c1250292069c09b400980020472002c009000a03f2004c181000b00240028001040e0732004c001023a00140088121021e00c40dd826301aa005c04681b5026e00240f9827106e2020c0ff806f012d005e00d80170076008200dc0bd0925005e259803b098d00460f48120800b00040f2800105860044091800505be0b5c08e810f07e204dc0da80d50039001600b838b000900561588152802300d4000801b019e0b7c00882d7002a) (ReplayFast.packedGroup 2 0x4840f48003000e000408e810f05b6002400b835d010a045c009864301aa006a001c0070002043c00280eb062a000c00a81f10572004c004835303d6098c00e40098006005400685f6800f043c00c80128007004c090800b024a04dc00f800f0006001c0f4810e800f))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11925 : (runProg 5 (evenMask 217) (s11925,get4 s11925 0) p11925).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3078 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  intro h3 h8 h12 h15 h64 h80 h84 h88 h93 h108 h109 h116 h120 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u83 := (R u116 (R u88 (R u84 Z1003 84) 88) 116)
  have u82 := (R u116 (R u88 (R u84 Z1009 84) 88) 116)
  have u92 := (R u116 (R u88 (R u84 Z1014 84) 88) 116)
  have u68 := (R u116 (R u88 (R u84 Z1015 84) 88) 116)
  have u87 := (R u120 (R u88 (R u84 Z1215 84) 88) 120)
  have u86 := (R u120 (R u88 (R u84 Z1221 84) 88) 120)
  have u96 := (R u120 (R u88 (R u84 Z1226 84) 88) 120)
  have u72 := (R u120 (R u88 (R u84 Z1227 84) 88) 120)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u120 (R u116 (R u84 Z2699 84) 116) 120)
  have u114 := (R u120 (R u116 (R u84 Z2705 84) 116) 120)
  have u124 := (R u120 (R u116 (R u84 Z2710 84) 116) 120)
  have u100 := (R u120 (R u116 (R u84 Z2711 84) 116) 120)
  have u56 := (R u120 Z2878 120)
  have u119 := (R u120 (R u116 (R u88 Z2911 88) 116) 120)
  have u118 := (R u120 (R u116 (R u88 Z2917 88) 116) 120)
  have u128 := (R u120 (R u116 (R u88 Z2922 88) 116) 120)
  have u104 := (R u120 (R u116 (R u88 Z2923 88) 116) 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have good : Claims4 f s11925 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z2162 u46 46) u58 58),(R Z5326 u127 127),(R u1 Z5 1)⟩,⟨Z488,(R (R Z2766 u118 118) u119 119),(R Z5598 u96 96),Z488⟩,⟨(R u57 Z1242 57),Z3385,(R Z6100 u119 119),(R u57 Z1242 57)⟩,⟨(R Z1788 u3 3),Z3833,(R Z6560 u92 92),(R Z1788 u3 3)⟩⟩,⟨⟨(R u1 Z37 1),Z2245,(R Z5427 u93 93),(R u1 Z37 1)⟩,⟨(R Z621 u15 15),(R u121 Z2957 121),(R (R (R Z5642 u96 96) u114 114) u127 127),(R Z621 u15 15)⟩,⟨Z1346,Z3489,Z6224,Z1346⟩,⟨Z1836,(R (R Z4000 u12 12) u96 96),(R Z6656 u104 104),Z1836⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z2425 u15 15),(R (R Z5502 u115 115) u127 127),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z751 71),(R u64 Z3078 64),(R (R Z5794 u109 109) u124 124),(R u71 Z751 71)⟩,⟨Z1554,Z3642,(R Z6304 u80 80),Z1554⟩,⟨Z1928,(R (R (R Z4824 u12 12) u93 93) u124 124),(R (R Z6864 u68 68) u104 104),Z1928⟩⟩,⟨⟨Z387,(R (R (R (R Z2506 u80 80) u104 104) u108 108) u128 128),(R (R Z5558 u93 93) u127 127),Z387⟩,⟨Z1025,(R u64 (R u62 Z3280 62) 64),(R (R Z5976 u68 68) u82 82),Z1025⟩,⟨(R u65 Z1695 65),Z3733,(R Z6428 u83 83),(R u65 Z1695 65)⟩,⟨(R u71 Z2018 71),(R (R Z5035 u109 109) u127 127),(R Z7799 u108 108),(R u71 Z2018 71)⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R Z2188 u108 108),(R Z5343 u96 96),(R u1 Z16 1)⟩,⟨(R (R (R Z518 u3 3) u12 12) u15 15),Z2836,(R Z5608 u96 96),(R (R (R Z518 u3 3) u12 12) u15 15)⟩,⟨(R u121 Z1271 121),Z3422,Z6136,(R u121 Z1271 121)⟩,⟨(R (R Z1815 u100 100) u115 115),Z3859,(R Z6584 u104 104),(R (R Z1815 u100 100) u115 115)⟩⟩,⟨⟨(R u65 Z68 65),(R (R Z2316 u46 46) u61 61),(R (R Z5437 u96 96) u114 114),(R u65 Z68 65)⟩,⟨Z652,(R u121 Z2963 121),(R (R Z5649 u96 96) u127 127),Z652⟩,⟨(R Z1390 u92 92),Z3505,(R Z6244 u83 83),(R Z1390 u92 92)⟩,⟨Z1885,(R (R Z4464 u96 96) u124 124),(R Z6680 u104 104),Z1885⟩⟩,⟨⟨(R Z269 u8 8),(R (R Z2450 u109 109) u127 127),(R (R Z5511 u93 93) u96 96),(R Z269 u8 8)⟩,⟨(R (R (R Z780 u8 8) u12 12) u15 15),(R u126 Z3198 126),(R (R (R Z5831 u109 109) u115 115) u127 127),(R (R (R Z780 u8 8) u12 12) u15 15)⟩,⟨(R Z1577 u15 15),Z3658,(R (R Z6332 u80 80) u104 104),(R Z1577 u15 15)⟩,⟨Z1977,(R (R Z4857 u12 12) u124 124),(R Z7353 u92 92),Z1977⟩⟩,⟨⟨(R u65 Z418 65),(R u121 Z2550 121),(R (R (R Z5576 u93 93) u114 114) u127 127),(R u65 Z418 65)⟩,⟨(R (R (R Z1070 u86 86) u87 87) u93 93),Z3326,(R Z6004 u68 68),(R (R (R Z1070 u86 86) u87 87) u93 93)⟩,⟨Z1724,Z3763,(R (R Z6448 u83 83) u119 119),Z1724⟩,⟨(R Z2052 u8 8),(R (R Z5238 u86 86) u96 96),(R Z2052 u8 8),(R Z2052 u8 8)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z2210,(R Z5380 u124 124),(R u65 Z23 65)⟩,⟨Z541,(R u57 Z2945 57),(R (R Z5619 u96 96) u114 114),Z541⟩,⟨(R (R Z1313 u30 30) u58 58),Z3441,(R Z6184 u83 83),(R (R Z1313 u30 30) u58 58)⟩,⟨Z1820,Z3864,Z6604,Z1820⟩⟩,⟨⟨(R (R (R (R Z162 u3 3) u8 8) u12 12) u20 20),(R u126 Z2390 126),(R (R Z5442 u96 96) u127 127),(R (R (R (R Z162 u3 3) u8 8) u12 12) u20 20)⟩,⟨Z683,(R u57 Z3019 57),(R (R (R Z5696 u100 100) u114 114) u124 124),Z683⟩,⟨Z1398,Z3564,Z6264,Z1398⟩,⟨Z1897,(R (R Z4732 u124 124) u127 127),(R Z6708 u119 119),Z1897⟩⟩,⟨⟨(R Z298 u86 86),Z2459,(R (R (R Z5519 u93 93) u96 96) u124 124),(R Z298 u86 86)⟩,⟨(R u1 Z823 1),(R u64 Z3219 64),(R (R Z5852 u124 124) u127 127),(R u1 Z823 1)⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),Z3690,(R Z6368 u82 82),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨(R u7 Z1987 7),(R (R Z4899 u12 12) u124 124),(R (R Z7548 u82 82) u108 108),(R u7 Z1987 7)⟩⟩,⟨⟨Z459,(R (R Z2585 u54 54) u58 58),(R (R Z5583 u93 93) u127 127),Z459⟩,⟨Z1082,Z3353,Z6036,Z1082⟩,⟨Z1756,Z3782,Z6472,Z1756⟩,⟨(R u57 Z2086 57),(R (R (R Z5246 u86 86) u96 96) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z2239 u108 108),(R Z5421 u93 93),(R u65 Z32 65)⟩,⟨(R (R (R (R Z598 u68 68) u80 80) u92 92) u108 108),(R u121 Z2950 121),(R (R (R Z5631 u96 96) u109 109) u127 127),(R (R (R (R Z598 u68 68) u80 80) u92 92) u108 108)⟩,⟨(R Z1337 u92 92),Z3470,Z6204,(R Z1337 u92 92)⟩,⟨Z1827,Z3881,(R Z6636 u104 104),Z1827⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z2402,(R Z5484 u109 109),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z745 71),(R u57 Z3030 57),(R (R Z5741 u114 114) u124 124),(R u71 Z745 71)⟩,⟨(R (R Z1472 u30 30) u61 61),Z3591,Z6284,(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z1922 u109 109),(R (R Z4799 u12 12) u93 93),(R (R Z6851 u68 68) u104 104),(R Z1922 u109 109)⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z2501 u104 104) u108 108) u128 128),(R (R Z5537 u93 93) u115 115),(R u71 Z327 71)⟩,⟨(R (R Z938 u3 3) u20 20),(R u64 (R u62 Z3267 62) 64),(R Z5956 u68 68),(R (R Z938 u3 3) u20 20)⟩,⟨(R u1 Z1672 1),Z3712,(R (R Z6400 u82 82) u119 119),(R u1 Z1672 1)⟩,⟨(R u7 Z1995 7),(R (R Z4978 u93 93) u127 127),Z7769,(R u7 Z1995 7)⟩⟩,⟨⟨Z479,(R Z2637 u52 52),(R (R Z5589 u96 96) u100 100),Z479⟩,⟨(R u7 Z1146 7),Z3373,Z6056,(R u7 Z1146 7)⟩,⟨(R (R Z1764 u100 100) u114 114),Z3806,(R Z6492 u119 119),(R (R Z1764 u100 100) u114 114)⟩,⟨Z2136,(R (R Z5309 u86 86) u127 127),Z2136,Z2136⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R Z2183 u108 108),(R (R Z5327 u93 93) u96 96),(R u1 Z6 1)⟩,⟨Z493,(R (R Z2767 u118 118) u119 119),(R (R Z5602 u96 96) u114 114),Z493⟩,⟨(R u57 Z1248 57),Z3386,Z6104,(R u57 Z1248 57)⟩,⟨(R Z1790 u3 3),Z3840,(R (R Z6568 u92 92) u119 119),(R Z1790 u3 3)⟩⟩,⟨⟨(R u1 Z38 1),Z2250,(R (R Z5429 u93 93) u124 124),(R u1 Z38 1)⟩,⟨(R Z625 u15 15),(R u121 Z2959 121),(R (R (R Z5645 u96 96) u115 115) u124 124),(R Z625 u15 15)⟩,⟨Z1349,Z3498,(R Z6232 u119 119),Z1349⟩,⟨(R Z1842 u52 52),(R (R Z4020 u12 12) u109 109),(R Z6660 u108 108),(R Z1842 u52 52)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z2427 u15 15),(R Z5504 u124 124),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z754 u80 80),(R u64 Z3090 64),(R (R Z5795 u109 109) u127 127),(R Z754 u80 80)⟩,⟨Z1557,Z3645,(R Z6316 u80 80),Z1557⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R (R Z4825 u12 12) u93 93) u127 127),(R (R Z6865 u68 68) u108 108),(R (R Z1949 u46 46) u54 54)⟩⟩,⟨⟨(R u1 Z389 1),(R u57 Z2509 57),(R (R Z5562 u93 93) u109 109),(R u1 Z389 1)⟩,⟨Z1027,Z3318,(R (R Z5980 u68 68) u83 83),Z1027⟩,⟨(R u65 Z1698 65),Z3738,(R (R Z6432 u83 83) u104 104),(R u65 Z1698 65)⟩,⟨(R u71 Z2021 71),(R (R Z5056 u124 124) u127 127),(R (R Z7808 u104 104) u108 108),(R u71 Z2021 71)⟩⟩⟩,⟨⟨⟨(R u1 Z17 1),Z2189,(R (R Z5346 u96 96) u114 114),(R u1 Z17 1)⟩,⟨(R (R Z519 u3 3) u15 15),Z2839,(R (R Z5611 u96 96) u114 114),(R (R Z519 u3 3) u15 15)⟩,⟨Z1288,Z3425,(R Z6168 u119 119),Z1288⟩,⟨(R (R Z1816 u100 100) u115 115),Z3861,(R Z6588 u108 108),(R (R Z1816 u100 100) u115 115)⟩⟩,⟨⟨(R u65 Z70 65),(R (R Z2320 u46 46) u61 61),(R (R Z5438 u96 96) u115 115),(R u65 Z70 65)⟩,⟨Z653,(R u121 Z2964 121),(R (R (R Z5652 u96 96) u124 124) u127 127),Z653⟩,⟨(R (R Z1391 u83 83) u92 92),Z3519,Z6248,(R (R Z1391 u83 83) u92 92)⟩,⟨Z1888,(R (R Z4466 u96 96) u127 127),(R (R Z6688 u104 104) u119 119),Z1888⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),(R (R Z2451 u109 109) u127 127),(R (R Z5514 u93 93) u96 96),(R (R Z294 u72 72) u86 86)⟩,⟨(R (R (R Z783 u8 8) u12 12) u15 15),(R u126 Z3199 126),(R (R Z5834 u109 109) u127 127),(R (R (R Z783 u8 8) u12 12) u15 15)⟩,⟨(R Z1579 u15 15),Z3663,(R (R Z6348 u80 80) u119 119),(R Z1579 u15 15)⟩,⟨(R u7 Z1981 7),(R (R Z4874 u12 12) u124 124),Z7362,(R u7 Z1981 7)⟩⟩,⟨⟨(R u65 Z424 65),(R u121 Z2551 121),(R (R Z5577 u93 93) u115 115),(R u65 Z424 65)⟩,⟨(R (R (R Z1073 u86 86) u87 87) u93 93),Z3328,(R Z6008 u68 68),(R (R (R Z1073 u86 86) u87 87) u93 93)⟩,⟨Z1726,Z3775,Z6460,Z1726⟩,⟨(R (R Z2053 u8 8) u56 56),(R (R (R Z5239 u86 86) u96 96) u109 109),(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z2233,(R Z5402 u127 127),(R u65 Z25 65)⟩,⟨Z545,(R u57 Z2946 57),(R (R Z5623 u96 96) u124 124),Z545⟩,⟨(R (R Z1314 u30 30) u58 58),Z3443,Z6188,(R (R Z1314 u30 30) u58 58)⟩,⟨Z1822,Z3866,(R Z6616 u108 108),Z1822⟩⟩,⟨⟨(R (R (R Z163 u3 3) u8 8) u12 12),(R u126 Z2391 126),Z5454,(R (R (R Z163 u3 3) u8 8) u12 12)⟩,⟨(R Z701 u80 80),(R u57 Z3020 57),(R (R (R Z5707 u100 100) u124 124) u127 127),(R Z701 u80 80)⟩,⟨Z1401,Z3568,Z6268,Z1401⟩,⟨Z1903,(R (R Z4749 u12 12) u124 124),(R (R (R Z6802 u68 68) u82 82) u108 108),Z1903⟩⟩,⟨⟨(R (R (R u7 (R Z317 u3 3) 7) u8 8) u15 15),Z2461,(R (R (R Z5520 u93 93) u96 96) u127 127),(R (R (R u7 (R Z317 u3 3) 7) u8 8) u15 15)⟩,⟨(R u65 Z856 65),(R u64 Z3220 64),(R (R (R Z5862 u114 114) u124 124) u127 127),(R u65 Z856 65)⟩,⟨Z1612,Z3707,(R Z6380 u82 82),Z1612⟩,⟨(R u7 Z1990 7),(R (R (R Z4903 u12 12) u124 124) u127 127),(R (R (R Z7557 u82 82) u104 104) u108 108),(R u7 Z1990 7)⟩⟩,⟨⟨Z469,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z5586 u93 93) u124 124) u127 127),Z469⟩,⟨(R u7 Z1141 7),Z3355,Z6040,(R u7 Z1141 7)⟩,⟨(R (R Z1759 u100 100) u114 114),Z3783,(R Z6476 u104 104),(R (R Z1759 u100 100) u114 114)⟩,⟨(R u57 Z2089 57),(R Z5278 u86 86),(R u57 Z2089 57),(R u57 Z2089 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z2241,(R (R Z5423 u93 93) u109 109),(R u65 Z33 65)⟩,⟨Z599,(R u121 Z2954 121),(R (R Z5636 u96 96) u124 124),Z599⟩,⟨(R (R Z1338 u82 82) u92 92),Z3471,Z6208,(R (R Z1338 u82 82) u92 92)⟩,⟨Z1829,(R Z3976 u12 12),(R Z6640 u108 108),Z1829⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z2404,(R (R Z5487 u109 109) u127 127),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z746 71),(R u57 Z3032 57),(R (R Z5752 u124 124) u127 127),(R u71 Z746 71)⟩,⟨(R u126 Z1545 126),Z3609,(R Z6292 u119 119),(R u126 Z1545 126)⟩,⟨(R Z1923 u109 109),(R (R Z4800 u12 12) u96 96),(R Z6856 u68 68),(R Z1923 u109 109)⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z2503 u80 80) u108 108) u128 128),(R Z5538 u93 93),(R u71 Z329 71)⟩,⟨(R (R Z940 u3 3) u20 20),(R u64 (R u62 Z3268 62) 64),(R Z5964 u68 68),(R (R Z940 u3 3) u20 20)⟩,⟨(R u65 Z1689 65),Z3713,(R Z6404 u83 83),(R u65 Z1689 65)⟩,⟨(R u7 Z1996 7),(R (R Z4985 u96 96) u114 114),(R Z7771 u104 104),(R u7 Z1996 7)⟩⟩,⟨⟨Z480,Z2735,(R (R (R Z5592 u96 96) u100 100) u114 114),Z480⟩,⟨(R u7 Z1148 7),Z3375,Z6068,(R u7 Z1148 7)⟩,⟨Z1765,Z3823,(R Z6536 u92 92),Z1765⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R (R Z5312 u86 86) u124 124) u127 127),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z2185 u108 108),(R (R Z5340 u96 96) u100 100),(R u1 Z7 1)⟩,⟨(R (R (R Z514 u3 3) u12 12) u15 15),(R (R Z2769 u118 118) u119 119),(R (R Z5606 u96 96) u124 124),(R (R (R Z514 u3 3) u12 12) u15 15)⟩,⟨(R u121 Z1265 121),Z3388,Z6108,(R u121 Z1265 121)⟩,⟨(R Z1791 u3 3),Z3854,Z6576,(R Z1791 u3 3)⟩⟩,⟨⟨(R u1 Z41 1),Z2256,(R (R Z5430 u93 93) u127 127),(R u1 Z41 1)⟩,⟨(R (R Z650 u93 93) u109 109),(R u121 Z2960 121),(R (R (R Z5646 u96 96) u115 115) u127 127),(R (R Z650 u93 93) u109 109)⟩,⟨Z1358,Z3501,(R Z6236 u80 80),Z1358⟩,⟨Z1871,(R (R Z4044 u12 12) u124 124),Z6664,Z1871⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z2434,(R Z5505 u127 127),(R u71 (R u65 Z233 65) 71)⟩,⟨Z774,(R (R Z3095 u52 52) u58 58),(R (R Z5810 u115 115) u127 127),Z774⟩,⟨Z1560,Z3649,(R Z6324 u80 80),Z1560⟩,⟨(R (R Z1971 u104 104) u118 118),(R (R (R Z4836 u12 12) u96 96) u124 124),(R (R (R Z6874 u68 68) u104 104) u108 108),(R (R Z1971 u104 104) u118 118)⟩⟩,⟨⟨(R u1 Z398 1),(R u57 Z2512 57),(R (R (R Z5565 u93 93) u109 109) u127 127),(R u1 Z398 1)⟩,⟨Z1032,Z3320,(R Z5984 u68 68),Z1032⟩,⟨Z1712,Z3754,(R (R Z6436 u83 83) u108 108),Z1712⟩,⟨(R (R Z2024 u104 104) u119 119),(R (R Z5231 u86 86) u93 93),(R (R Z7823 u104 104) u108 108),(R (R Z2024 u104 104) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z2196,(R (R Z5350 u96 96) u124 124),(R u65 Z21 65)⟩,⟨Z529,Z2842,(R (R Z5615 u96 96) u124 124),Z529⟩,⟨(R (R Z1310 u30 30) u58 58),Z3427,Z6172,(R (R Z1310 u30 30) u58 58)⟩,⟨(R Z1817 u115 115),Z3862,Z6592,(R Z1817 u115 115)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u126 Z2386 126),(R Z5439 u96 96),(R u71 (R u65 Z125 65) 71)⟩,⟨Z654,(R u126 (R u121 Z2997 121) 126),(R (R Z5661 u100 100) u124 124),Z654⟩,⟨(R Z1393 u83 83),Z3521,(R Z6256 u92 92),(R Z1393 u83 83)⟩,⟨Z1893,(R (R Z4707 u115 115) u127 127),(R Z6692 u108 108),Z1893⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),(R (R Z2453 u109 109) u127 127),(R (R (R Z5515 u93 93) u96 96) u114 114),(R (R Z296 u72 72) u86 86)⟩,⟨Z811,(R u126 Z3209 126),(R (R (R Z5837 u109 109) u124 124) u127 127),Z811⟩,⟨(R (R (R (R Z1601 u87 87) u93 93) u96 96) u127 127),Z3677,(R (R Z6352 u82 82) u83 83),(R (R (R (R Z1601 u87 87) u93 93) u96 96) u127 127)⟩,⟨(R u7 Z1984 7),(R (R (R Z4881 u12 12) u109 109) u124 124),(R Z7453 u80 80),(R u7 Z1984 7)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z5580 u93 93) u115 115) u127 127),(R u65 Z428 65)⟩,⟨(R (R Z1074 u86 86) u93 93),Z3351,(R Z6020 u68 68),(R (R Z1074 u86 86) u93 93)⟩,⟨Z1729,Z3776,Z6464,Z1729⟩,⟨(R (R Z2055 u8 8) u56 56),(R (R Z5243 u86 86) u96 96),(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z2236 u108 108),(R (R Z5411 u115 115) u127 127),(R u65 Z30 65)⟩,⟨(R (R (R Z593 u68 68) u80 80) u92 92),(R u57 Z2947 57),(R (R Z5624 u96 96) u127 127),(R (R (R Z593 u68 68) u80 80) u92 92)⟩,⟨Z1320,Z3445,(R Z6196 u92 92),Z1320⟩,⟨Z1823,Z3868,Z6620,Z1823⟩⟩,⟨⟨(R (R (R Z164 u3 3) u8 8) u20 20),(R u126 Z2393 126),(R Z5471 u124 124),(R (R (R Z164 u3 3) u8 8) u20 20)⟩,⟨(R Z702 u80 80),(R u57 Z3021 57),(R Z5715 u124 124),(R Z702 u80 80)⟩,⟨Z1407,Z3569,Z6272,Z1407⟩,⟨(R Z1919 u109 109),(R (R (R Z4782 u12 12) u86 86) u124 124),(R Z6848 u68 68),(R Z1919 u109 109)⟩⟩,⟨⟨(R u71 Z324 71),(R u64 Z2462 64),(R (R (R Z5531 u93 93) u100 100) u127 127),(R u71 Z324 71)⟩,⟨Z882,Z3231,(R (R (R Z5868 u115 115) u124 124) u127 127),Z882⟩,⟨(R u64 Z1616 64),Z3708,(R (R Z6384 u82 82) u104 104),(R u64 Z1616 64)⟩,⟨(R u7 Z1992 7),(R Z4958 u109 109),(R Z7597 u83 83),(R u7 Z1992 7)⟩⟩,⟨⟨Z476,Z2632,(R (R Z5587 u96 96) u100 100),Z476⟩,⟨(R u7 Z1143 7),Z3357,(R Z6048 u82 82),(R u7 Z1143 7)⟩,⟨(R (R Z1761 u100 100) u114 114),Z3784,(R Z6480 u108 108),(R (R Z1761 u100 100) u114 114)⟩,⟨(R u57 Z2095 57),(R (R (R Z5291 u86 86) u109 109) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z2243,(R (R Z5425 u93 93) u114 114),(R u65 Z34 65)⟩,⟨Z609,(R u121 Z2955 121),(R (R Z5637 u96 96) u127 127),Z609⟩,⟨(R (R Z1340 u82 82) u92 92),Z3472,Z6212,(R (R Z1340 u82 82) u92 92)⟩,⟨Z1831,(R Z3992 u12 12),Z6644,Z1831⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z2407,(R Z5493 u127 127),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z748 71),(R u121 Z3060 121),(R (R Z5777 u114 114) u124 124),(R u71 Z748 71)⟩,⟨(R (R (R Z1547 u86 86) u93 93) u96 96),Z3610,(R (R Z6296 u80 80) u82 82),(R (R (R Z1547 u86 86) u93 93) u96 96)⟩,⟨Z1924,(R (R Z4812 u12 12) u127 127),(R (R Z6858 u68 68) u104 104),Z1924⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R Z5541 u93 93) u127 127),(R u71 Z331 71)⟩,⟨(R (R Z942 u3 3) u20 20),(R u64 (R u62 Z3276 62) 64),(R Z5968 u68 68),(R (R Z942 u3 3) u20 20)⟩,⟨(R u65 Z1692 65),Z3715,(R Z6416 u83 83),(R u65 Z1692 65)⟩,⟨(R u7 Z1997 7),(R (R Z4989 u96 96) u124 124),(R Z7777 u104 104),(R u7 Z1997 7)⟩⟩,⟨⟨Z482,(R (R Z2740 u54 54) u61 61),(R (R (R Z5596 u96 96) u100 100) u124 124),Z482⟩,⟨(R u7 Z1149 7),Z3382,Z6076,(R u7 Z1149 7)⟩,⟨Z1773,Z3824,(R Z6544 u92 92),Z1773⟩,⟨(R (R Z2159 u46 46) u58 58),Z5317,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2187,(R Z5342 u96 96),(R u1 Z15 1)⟩,⟨(R (R (R Z515 u3 3) u12 12) u15 15),(R Z2771 u119 119),(R (R Z5607 u96 96) u127 127),(R (R (R Z515 u3 3) u12 12) u15 15)⟩,⟨(R u121 Z1270 121),Z3390,(R Z6120 u83 83),(R u121 Z1270 121)⟩,⟨(R (R Z1814 u100 100) u115 115),Z3858,Z6580,(R (R Z1814 u100 100) u115 115)⟩⟩,⟨⟨(R u65 Z66 65),Z2310,(R Z5433 u96 96),(R u65 Z66 65)⟩,⟨(R (R Z651 u93 93) u109 109),(R u121 Z2962 121),(R (R Z5648 u96 96) u124 124),(R (R Z651 u93 93) u109 109)⟩,⟨(R (R Z1389 u83 83) u92 92),Z3503,(R Z6240 u82 82),(R (R Z1389 u83 83) u92 92)⟩,⟨Z1879,(R (R Z4462 u96 96) u124 124),(R Z6672 u119 119),Z1879⟩⟩,⟨⟨Z247,(R (R Z2448 u109 109) u127 127),(R (R Z5508 u124 124) u127 127),Z247⟩,⟨(R (R (R Z779 u8 8) u12 12) u15 15),(R u126 (R u121 Z3155 121) 126),(R (R Z5816 u124 124) u127 127),(R (R (R Z779 u8 8) u12 12) u15 15)⟩,⟨Z1566,Z3651,(R Z6328 u80 80),Z1566⟩,⟨(R (R Z1974 u104 104) u118 118),(R (R (R Z4837 u12 12) u96 96) u127 127),Z7001,(R (R Z1974 u104 104) u118 118)⟩⟩,⟨⟨(R u65 Z415 65),(R u57 Z2518 57),(R (R Z5571 u93 93) u127 127),(R u65 Z415 65)⟩,⟨Z1049,Z3322,(R Z5996 u68 68),Z1049⟩,⟨Z1723,Z3756,(R Z6440 u83 83),Z1723⟩,⟨Z2041,(R (R Z5237 u86 86) u96 96),Z2041,Z2041⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z2207,(R (R Z5351 u96 96) u127 127),(R u65 Z22 65)⟩,⟨Z540,(R Z2850 u56 56),(R (R Z5616 u96 96) u127 127),Z540⟩,⟨(R (R Z1311 u30 30) u58 58),Z3428,(R Z6176 u80 80),(R (R Z1311 u30 30) u58 58)⟩,⟨Z1819,Z3863,(R Z6600 u119 119),Z1819⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u126 Z2388 126),(R (R Z5441 u96 96) u124 124),(R u71 (R u65 Z127 65) 71)⟩,⟨Z657,(R u126 (R u121 Z2998 121) 126),(R (R Z5670 u100 100) u124 124),Z657⟩,⟨Z1395,Z3563,Z6260,Z1395⟩,⟨Z1895,(R (R Z4730 u124 124) u127 127),(R (R Z6700 u108 108) u119 119),Z1895⟩⟩,⟨⟨(R (R Z297 u72 72) u86 86),Z2454,(R (R (R Z5516 u93 93) u96 96) u115 115),(R (R Z297 u72 72) u86 86)⟩,⟨(R u1 Z814 1),(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R Z5846 u115 115) u127 127),(R u1 Z814 1)⟩,⟨(R (R (R (R Z1603 u87 87) u93 93) u96 96) u127 127),Z3689,(R (R Z6364 u82 82) u92 92),(R (R (R (R Z1603 u87 87) u93 93) u96 96) u127 127)⟩,⟨(R u7 Z1986 7),(R (R (R Z4892 u12 12) u114 114) u124 124),(R Z7531 u82 82),(R u7 Z1986 7)⟩⟩,⟨⟨Z440,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z5582 u93 93) u124 124),Z440⟩,⟨(R (R Z1075 u87 87) u93 93),Z3352,(R (R Z6028 u68 68) u119 119),(R (R Z1075 u87 87) u93 93)⟩,⟨Z1743,Z3780,Z6468,Z1743⟩,⟨Z2083,(R (R (R Z5245 u86 86) u96 96) u124 124),Z2083,Z2083⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z2238 u108 108),(R (R Z5417 u124 124) u127 127),(R u65 Z31 65)⟩,⟨(R (R (R Z595 u80 80) u92 92) u108 108),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R Z5630 u96 96) u109 109) u124 124),(R (R (R Z595 u80 80) u92 92) u108 108)⟩,⟨(R (R Z1336 u82 82) u92 92),Z3469,Z6200,(R (R Z1336 u82 82) u92 92)⟩,⟨Z1825,Z3875,Z6632,Z1825⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z2401,(R Z5472 u127 127),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z742 71),(R u57 Z3022 57),(R (R Z5731 u109 109) u127 127),(R u71 Z742 71)⟩,⟨Z1461,Z3570,(R Z6276 u104 104),Z1461⟩,⟨(R Z1921 u109 109),(R (R Z4798 u12 12) u127 127),(R Z6849 u68 68),(R Z1921 u109 109)⟩⟩,⟨⟨(R u71 Z326 71),Z2463,(R Z5532 u93 93),(R u71 Z326 71)⟩,⟨(R Z885 u20 20),(R u64 (R u62 Z3265 62) 64),(R (R Z5871 u124 124) u127 127),(R Z885 u20 20)⟩,⟨Z1659,Z3710,(R Z6392 u82 82),Z1659⟩,⟨(R u7 Z1993 7),Z4962,Z7652,(R u7 Z1993 7)⟩⟩,⟨⟨Z478,(R Z2634 u52 52),(R (R Z5588 u96 96) u100 100),Z478⟩,⟨(R u7 Z1145 7),Z3372,(R Z6052 u83 83),(R u7 Z1145 7)⟩,⟨(R (R Z1762 u100 100) u114 114),Z3805,Z6484,(R (R Z1762 u100 100) u114 114)⟩,⟨(R u121 Z2112 121),(R (R Z5297 u86 86) u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z2244,(R (R Z5426 u93 93) u115 115),(R u1 Z36 1)⟩,⟨(R Z620 u15 15),(R u121 Z2956 121),(R (R (R Z5641 u96 96) u114 114) u124 124),(R Z620 u15 15)⟩,⟨Z1341,Z3473,(R Z6216 u104 104),Z1341⟩,⟨Z1833,(R (R Z3996 u12 12) u93 93),(R Z6652 u119 119),Z1833⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z2413,(R (R Z5498 u114 114) u127 127),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z749 71),(R (R (R Z3069 u115 115) u124 124) u127 127),(R (R Z5788 u124 124) u127 127),(R u71 Z749 71)⟩,⟨Z1553,Z3620,(R (R Z6300 u80 80) u83 83),Z1553⟩,⟨Z1925,(R (R (R Z4813 u12 12) u93 93) u96 96),(R (R Z6859 u68 68) u108 108),Z1925⟩⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u87 87),(R (R (R (R Z2505 u80 80) u104 104) u108 108) u128 128),(R (R Z5550 u93 93) u127 127),(R (R (R u71 Z333 71) u72 72) u87 87)⟩,⟨(R Z943 u3 3),(R u64 (R u62 Z3277 62) 64),(R (R Z5972 u68 68) u80 80),(R Z943 u3 3)⟩,⟨(R u65 Z1694 65),Z3716,(R Z6424 u83 83),(R u65 Z1694 65)⟩,⟨(R u71 Z2016 71),(R (R Z4990 u96 96) u127 127),(R Z7798 u104 104),(R u71 Z2016 71)⟩⟩,⟨⟨Z486,(R (R Z2744 u54 54) u61 61),(R (R (R Z5597 u96 96) u100 100) u127 127),Z486⟩,⟨(R u57 Z1239 57),Z3384,Z6092,(R u57 Z1239 57)⟩,⟨(R Z1787 u3 3),Z3830,(R (R Z6556 u92 92) u108 108),(R Z1787 u3 3)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5323,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11925 ok11925)
