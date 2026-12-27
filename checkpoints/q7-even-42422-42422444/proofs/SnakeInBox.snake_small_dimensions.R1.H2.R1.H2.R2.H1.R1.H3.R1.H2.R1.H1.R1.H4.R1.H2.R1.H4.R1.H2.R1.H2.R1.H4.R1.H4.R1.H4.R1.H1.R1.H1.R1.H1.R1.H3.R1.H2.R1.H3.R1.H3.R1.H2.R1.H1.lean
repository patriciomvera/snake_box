import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s27599 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 16107044871) (lf 90117) (lf 90117)) (node (lf 94569074278532) (lf 136354475212896) (lf 94569074278532) (lf 94569074278532)) (node (lf 14698569923) (lf 134702523645972) (lf 14698569923) (lf 14698569923)) (node (lf 8121147447) (lf 972868784883105830) (lf 8121147447) (lf 8121147447))) (node (node (lf 1155211) (lf 116557292945492) (lf 1155211) (lf 1155211)) (node (lf 34638307581975) (lf 1144026463994478646) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101305045) (lf 134703462531120) (lf 15101305045) (lf 15101305045)) (lf 3211535)) (node (node (lf 10403094675) (lf 112160655638582) (lf 10403094675) (lf 10403094675)) (node (lf 13758931077) (lf 1144030866470584404) (lf 13758931077) (lf 13758931077)) (node (lf 57731139264549) (lf 828753600028393480) (lf 57731139264549) (lf 57731139264549)) (lf 3457357)) (node (node (lf 88521223348365) (lf 16644407416) (lf 88521223348365) (lf 88521223348365)) (node (lf 130305886822541) (lf 126450683117654) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175177933) (lf 999900282278887444) (lf 16175177933) (lf 16175177933)) (lf 3187075))) (node (node (node (lf 1204359) (lf 123156846141536) (lf 1204359) (lf 1204359)) (node (lf 1035923583015338118) (lf 139649520484406) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 9003002018649834291348) (lf 1103500666297057306) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 136905775325369) (lf 972881979022753840) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 112711552966797) (lf 131950455947350) (lf 112711552966797) (lf 112711552966797)) (node (lf 102816283967642) (lf 131948912345142) (lf 102816283967642) (lf 102816283967642)) (node (lf 69825364418639) (lf 1103489673596534846) (lf 69825364418639) (lf 69825364418639)) (lf 3178785)) (node (node (lf 116558702747794) (lf 136351925371000) (lf 116558702747794) (lf 116558702747794)) (node (lf 14564335815) (lf 139650862661732) (lf 14564335815) (lf 14564335815)) (node (lf 131407277777123) (lf 5682263784414951669772) (lf 131407277777123) (lf 131407277777123)) (lf 3539287)) (node (node (lf 6375596059) (lf 1523798) (lf 6375596059) (lf 6375596059)) (node (lf 7449731143) (lf 1144034160576069722) (lf 7449731143) (lf 7449731143)) (node (lf 140203907735727) (lf 7969732112650693017622) (lf 140203907735727) (lf 140203907735727)) (lf 1278091))) (node (node (node (lf 2483134469) (lf 119855827861558) (lf 2483134469) (lf 2483134469)) (node (lf 129753983303844) (lf 131954281644144) (lf 129753983303844) (lf 129753983303844)) (node (lf 6510288983) (lf 1103489671851704356) (lf 6510288983) (lf 6510288983)) (node (lf 140204310388927) (lf 1071984267011932264) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1302667) (lf 1144040758250029158) (lf 1302667) (lf 1302667)) (node (lf 1144019871287689390) (lf 1080976073238118476) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 1144037465621381278) (lf 1103512763877933126) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3211569)) (node (node (lf 1543675913) (lf 1144026466008154188) (lf 1543675913) (lf 1543675913)) (node (lf 1044953874766020804) (lf 1008922871206690900) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 9076843046387410583718) (lf 7305586270103599759372) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3391845)) (node (node (lf 6509830161) (lf 17047224446) (lf 6509830161) (lf 6509830161)) (node (lf 53331750395921) (lf 1103458883646619656) (lf 53331750395921) (lf 53331750395921)) (node (lf 1657386792259289136) (lf 7969849206241004863510) (lf 1657386792259289136) (lf 1657386792259289136)) (lf 119857237147659))) (node (node (node (lf 73735) (lf 116561118134283) (lf 73735) (lf 73735)) (node (lf 12819226795) (lf 131953878499382) (lf 12819226795) (lf 12819226795)) (node (lf 1558297154224209946) (lf 1103500667102363686) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3482023)) (node (node (lf 5435957257) (lf 17046929534) (lf 5435957257) (lf 5435957257)) (node (lf 13356277955) (lf 1080987068354396256) (lf 13356277955) (lf 13356277955)) (node (lf 123709890961569) (lf 7969624018563054534664) (lf 123709890961569) (lf 123709890961569)) (lf 3350935)) (node (node (lf 102814874558611) (lf 1144034162589548634) (lf 102814874558611) (lf 102814874558611)) (node (lf 8043708269824413548682) (lf 1117009263874310228) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 136355549880550) (lf 7969669061156398088212) (lf 136355549880550) (lf 136355549880550)) (lf 3441009)) (node (node (lf 2617548835) (lf 139652204838996) (lf 2617548835) (lf 2617548835)) (node (lf 132505178579089) (lf 1103509461182251016) (lf 132505178579089) (lf 132505178579089)) (node (lf 2007267) (lf 828753601639006240) (lf 2007267) (lf 2007267)) (lf 13690830855)))) (node (node (node (node (lf 155659) (lf 16644104312) (lf 155659) (lf 155659)) (node (lf 1368103) (lf 16643981412) (lf 1368103) (lf 1368103)) (node (lf 48933972254741) (lf 1103512760522489876) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986798679) (lf 909828290939273254) (lf 7986798679) (lf 7986798679))) (node (node (lf 1155085) (lf 1008922873824018516) (lf 1155085) (lf 1155085)) (node (lf 1573049) (lf 1080980466318344246) (lf 1573049) (lf 1573049)) (node (lf 14832803997) (lf 134705073340464) (lf 14832803997) (lf 14832803997)) (lf 3326223)) (node (node (lf 14161207443) (lf 126454307012662) (lf 14161207443) (lf 14161207443)) (node (lf 12027664488512300269574) (lf 126456722931798) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1603338648727339044) (lf 891813890416492552) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3293521)) (node (node (lf 720662262378037388) (lf 13690830902) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 8707854109071898132620) (lf 1080990361923141718) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 69826572574823) (lf 7453367392674450538516) (lf 69826572574823) (lf 69826572574823)) (lf 3383707))) (node (node (node (lf 1335435) (lf 131952938975243) (lf 1335435) (lf 1335435)) (node (lf 11745468587) (lf 119859251085402) (lf 11745468587) (lf 11745468587)) (node (lf 65426915254343) (lf 1103486373048336416) (lf 65426915254343) (lf 65426915254343)) (node (lf 1121531563521802424) (lf 936857586492899398) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 7527046286980976582794) (lf 119856096378970) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1432179319744348190) (lf 1117024657037197366) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 105785658228184424395685918) (lf 1103509464806129726) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3162407)) (node (node (lf 3691175955) (lf 12886179926) (lf 3691175955) (lf 3691175955)) (node (lf 14564253833) (lf 8265096220299510841420) (lf 14564253833) (lf 14564253833)) (node (lf 131407277777063) (lf 6272559594774731063308) (lf 131407277777063) (lf 131407277777063)) (lf 3473755)) (node (node (lf 10805829787) (lf 15436562534) (lf 10805829787) (lf 10805829787)) (node (lf 14966989007) (lf 1117015860944076896) (lf 14966989007) (lf 14966989007)) (node (lf 17114718415) (lf 7969741119849947774998) (lf 17114718415) (lf 17114718415)) (lf 10469425163))) (node (node (node (lf 4630814725) (lf 131950455947318) (lf 4630814725) (lf 4630814725)) (node (lf 1433647) (lf 1117004869317623884) (lf 1433647) (lf 1433647)) (node (lf 8120901717) (lf 1103500666968145956) (lf 8120901717) (lf 8120901717)) (lf 140204243271870)) (node (node (lf 1695879) (lf 1278006) (lf 1695879) (lf 1695879)) (node (lf 106115691389089) (lf 1008922877246570580) (lf 106115691389089) (lf 106115691389089)) (node (lf 53332690018337) (lf 1103512764146368586) (lf 53332690018337) (lf 53332690018337)) (lf 3326257)) (node (node (lf 5972877321) (lf 1117009266290393172) (lf 5972877321) (lf 5972877321)) (node (lf 1044953874766020744) (lf 1117009263874195540) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 62129454243941) (lf 828753600296828940) (lf 62129454243941) (lf 62129454243941)) (lf 3359079)) (node (node (lf 123708011454623) (lf 13691027532) (lf 123708011454623) (lf 123708011454623)) (node (lf 12396716473473078771728) (lf 1103469878763061256) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 132507124990184) (lf 7969903249436533407766) (lf 132507124990184) (lf 132507124990184)) (lf 136349911933048))) (node (node (node (lf 1122439) (lf 119859653435482) (lf 1122439) (lf 1122439)) (node (lf 16040583343) (lf 119859653066806) (lf 16040583343) (lf 16040583343)) (node (lf 121510733373595) (lf 134701583302698) (lf 121510733373595) (lf 121510733373595)) (lf 3178761)) (node (node (lf 9731940489) (lf 112161730035788) (lf 9731940489) (lf 9731940489)) (node (lf 15235342531) (lf 136351925076068) (lf 15235342531) (lf 15235342531)) (node (lf 1013431976714764448) (lf 7969660047360073564168) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3227973)) (node (node (lf 120409073901723) (lf 1080990364876013670) (lf 120409073901723) (lf 120409073901723)) (node (lf 42336231399437) (lf 9372026969911710318676) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040878283) (lf 7969714097152671875092) (lf 16040878283) (lf 16040878283)) (lf 3359091)) (node (node (lf 11208532131) (lf 15435874390) (lf 11208532131) (lf 11208532131)) (node (lf 132506252353681) (lf 134699570036748) (lf 132506252353681) (lf 132506252353681)) (node (lf 2023635) (lf 999900283084193824) (lf 2023635) (lf 2023635)) (lf 14228217940)))) (node (node (node (node (lf 548899) (lf 11543166987) (lf 548899) (lf 548899)) (node (lf 10847144907794593103878) (lf 139653412798566) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1531272257522401300) (lf 1103486372377247766) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 16712130791) (lf 1044936279760633894) (lf 16712130791) (lf 16712130791))) (node (node (lf 1207006482650996746) (lf 1117009263874179083) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 16644571321) (lf 1008926169741606966) (lf 16644571321) (lf 16644571321)) (node (lf 53332690034767) (lf 134703329247300) (lf 53332690034767) (lf 53332690034767)) (lf 3408153)) (node (node (lf 1220629) (lf 112162669559884) (lf 1220629) (lf 1220629)) (node (lf 98531217821735768159698950) (lf 119859653148762) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61029942616135) (lf 1044936277747367944) (lf 61029942616135) (lf 61029942616135)) (lf 3424597)) (node (node (lf 990879889489035404) (lf 819254) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 5436465227) (lf 1144050653250650198) (lf 5436465227) (lf 5436465227)) (node (lf 13503584177088541343790) (lf 8560226080294565445652) (lf 13503584177088541343790) (lf 13503584177088541343790)) (lf 3506559))) (node (node (node (lf 1597603) (lf 139649520484363) (lf 1597603) (lf 1597603)) (node (lf 11745452195) (lf 139650460385406) (lf 11745452195) (lf 11745452195)) (node (lf 103367511432038939215151174) (lf 1103500666699710496) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1941725) (lf 936859785516154954) (lf 1941725) (lf 1941725))) (node (node (lf 647199) (lf 1117012563684425818) (lf 647199) (lf 647199)) (node (lf 106115691405487) (lf 119859653853274) (lf 106115691405487) (lf 106115691405487)) (node (lf 140202833862863) (lf 1103503967650562116) (lf 140202833862863) (lf 140202833862863)) (lf 3309863)) (node (node (lf 5838921751) (lf 126456723374182) (lf 5838921751) (lf 5838921751)) (node (lf 14027366537) (lf 1008918473160179788) (lf 14027366537) (lf 14027366537)) (node (lf 127008828350631) (lf 7231790286609372577804) (lf 127008828350631) (lf 127008828350631)) (lf 3342687)) (node (node (lf 10671579287) (lf 13691781196) (lf 10671579287) (lf 10671579287)) (node (lf 16040714443) (lf 9372026976508780085344) (lf 16040714443) (lf 16040714443)) (node (lf 9372026984762097385646) (lf 101165136478230) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 112160656121932))) (node (node (node (lf 13221568645) (lf 12886425611) (lf 13221568645) (lf 13221568645)) (node (lf 7449485359) (lf 119858310971482) (lf 7449485359) (lf 7449485359)) (node (lf 16711885013) (lf 1103475378334548006) (lf 16711885013) (lf 16711885013)) (lf 3187075)) (node (node (lf 7600842271574581133446) (lf 14228357204) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12953567392) (lf 1144030866067931220) (lf 12953567392) (lf 12953567392)) (node (lf 1585320401457315872) (lf 1103512764549021776) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3359031)) (node (node (lf 5972959241) (lf 126454307012694) (lf 5972959241) (lf 5972959241)) (node (lf 12175202411205714526218) (lf 8855419056655101018196) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1621357445551800420) (lf 1044936278015803404) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3342697)) (node (node (lf 123708011454609) (lf 139651667968076) (lf 123708011454609) (lf 123708011454609)) (node (lf 132505178595533) (lf 134702523547656) (lf 132505178595533) (lf 132505178595533)) (node (lf 974947) (lf 8560262110191096102934) (lf 974947) (lf 974947)) (lf 139648446742539))) (node (node (node (lf 1122313) (lf 131954281152523) (lf 1122313) (lf 1122313)) (node (lf 1369155862660497424) (lf 139650862661686) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 999920078253867210) (lf 1103492970789290026) (lf 999920078253867210) (lf 999920078253867210)) (lf 3326217)) (node (node (lf 14026940553) (lf 123156846313568) (lf 14026940553) (lf 14026940553)) (node (lf 55531042021443) (lf 981896881838440524) (lf 55531042021443) (lf 55531042021443)) (node (lf 1859683) (lf 7305586267904576503816) (lf 1859683) (lf 1859683)) (lf 3260743)) (node (node (lf 8043618172539944263818) (lf 13691617356) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 114912724082885) (lf 1080983764853276758) (lf 114912724082885) (lf 114912724082885)) (node (lf 130857723248842) (lf 7969741118750436147220) (lf 130857723248842) (lf 130857723248842)) (lf 3252619)) (node (node (lf 11476983971) (lf 123159932829786) (lf 11476983971) (lf 11476983971)) (node (lf 6107603027) (lf 1103496267310956556) (lf 6107603027) (lf 6107603027)) (node (lf 1728691) (lf 828753601907441700) (lf 1728691) (lf 1728691)) (lf 14630838362)))) (node (node (node (node (lf 1204357) (lf 112161729380363) (lf 1204357) (lf 1204357)) (node (lf 95668720124038) (lf 12483657782) (lf 95668720124038) (lf 95668720124038)) (node (lf 9003002018649834406084) (lf 1103496267982045206) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1693419988264484952) (lf 972870983906361386) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 112711552868493) (lf 123154362794070) (lf 112711552868493) (lf 112711552868493)) (node (lf 102816351084699) (lf 123152013983798) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332690001951) (lf 134704671424600) (lf 53332690001951) (lf 53332690001951)) (lf 3195163)) (node (node (lf 696341) (lf 123157785837664) (lf 696341) (lf 696341)) (node (lf 14027382981) (lf 1144034165005467738) (lf 14027382981) (lf 14027382981)) (node (lf 61029808136231) (lf 8191327221019652587528) (lf 61029808136231) (lf 61029808136231)) (lf 3359063)) (node (node (lf 4228128799) (lf 17046683702) (lf 4228128799) (lf 4228128799)) (node (lf 5302214727) (lf 9150593986731289870426) (lf 5302214727) (lf 5302214727)) (node (lf 16175194319) (lf 7305631311597431685142) (lf 16175194319) (lf 16175194319)) (lf 119855827861515))) (node (node (node (lf 1409359877) (lf 112159246352438) (lf 1409359877) (lf 1409359877)) (node (lf 95119232770189) (lf 119859653738586) (lf 95119232770189) (lf 95119232770189)) (node (lf 53332287348821) (lf 1103475378200330276) (lf 53332287348821) (lf 53332287348821)) (node (lf 1720444884563640414) (lf 999917876880851032) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1187975) (lf 1144037459110920203) (lf 1187975) (lf 1187975)) (node (lf 140200686117023) (lf 954875283671515212) (lf 140200686117023) (lf 140200686117023)) (node (lf 1144037465621479630) (lf 1103496271203270726) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3244331)) (node (node (lf 10134634630) (lf 954875281658249292) (lf 10134634630) (lf 10134634630)) (node (lf 15638143185) (lf 8855446073854818779212) (lf 15638143185) (lf 15638143185)) (node (lf 135805189808295) (lf 7969660049559096819724) (lf 135805189808295) (lf 135805189808295)) (lf 3473761)) (node (node (lf 14966579351) (lf 15033958496) (lf 14966579351) (lf 14966579351)) (node (lf 1712209) (lf 1144050653250650212) (lf 1712209) (lf 1712209)) (node (lf 62129856716849) (lf 972878684648833046) (lf 62129856716849) (lf 62129856716849)) (lf 116558702215179))) (node (node (node (lf 11074183301) (lf 126456320548966) (lf 11074183301) (lf 11074183301)) (node (lf 4228243495) (lf 139649520484452) (lf 4228243495) (lf 4228243495)) (node (lf 52232909840411) (lf 1103489671985922086) (lf 52232909840411) (lf 52232909840411)) (lf 3293443)) (node (node (lf 3288473613) (lf 1278052) (lf 3288473613) (lf 3288473613)) (node (lf 5033730115) (lf 139650460008534) (lf 5033730115) (lf 5033730115)) (node (lf 123710025179345) (lf 1103509466953613406) (lf 123710025179345) (lf 123710025179345)) (lf 3522871)) (node (node (lf 1270031589404983306) (lf 1008926173768187994) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 13758980291) (lf 8486511196778003169364) (lf 13758980291) (lf 13758980291)) (node (lf 136905372803303) (lf 5903633724897170210836) (lf 136905372803303) (lf 136905372803303)) (lf 3309935)) (node (node (lf 8265006124671624773776) (lf 14227898452) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 16174948557) (lf 1103492968507588616) (lf 16174948557) (lf 16174948557)) (node (lf 811059) (lf 8191120065332397817882) (lf 811059) (lf 811059)) (lf 442379))) (node (node (node (lf 106507) (lf 139650862661643) (lf 106507) (lf 106507)) (node (lf 12550824083) (lf 1008918473160097846) (lf 12550824083) (lf 12550824083)) (node (lf 15101305051) (lf 1103512761998884906) (lf 15101305051) (lf 15101305051)) (lf 3260685)) (node (node (lf 1543675923) (lf 136350985846904) (lf 1543675923) (lf 1543675923)) (node (lf 11953940561512599404548) (lf 1144026468424073292) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1892579) (lf 828750301493461000) (lf 1892579) (lf 1892579)) (lf 3195211)) (node (node (lf 88521223397517) (lf 15033794656) (lf 88521223397517) (lf 88521223397517)) (node (lf 121509793849485) (lf 1035951066443415638) (lf 121509793849485) (lf 121509793849485)) (node (lf 130857051963562) (lf 882806691967041556) (lf 130857051963562) (lf 130857051963562)) (lf 3449251)) (node (node (lf 1351717) (lf 139652607492186) (lf 1351717) (lf 1351717)) (node (lf 6107586579) (lf 1103464382010146836) (lf 6107586579) (lf 6107586579)) (node (lf 2023543) (lf 1071957877390688292) (lf 2023543) (lf 2023543)) (lf 819211))))) (node (node (node (node (node (lf 155653) (lf 16107233392) (lf 155653) (lf 155653)) (node (lf 11544076450) (lf 139653010145376) (lf 11544076450) (lf 11544076450)) (node (lf 14698569875) (lf 1103490770289606676) (lf 14698569875) (lf 14698569875)) (node (lf 8523800679) (lf 855785095410728998) (lf 8523800679) (lf 8523800679))) (node (node (lf 1269899) (lf 116554004594699) (lf 1269899) (lf 1269899)) (node (lf 11437512784544503578662) (lf 116554004594742) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101305037) (lf 134703730999344) (lf 15101305037) (lf 15101305037)) (lf 3244303)) (node (node (lf 14161191059) (lf 116558702215222) (lf 14161191059) (lf 14161191059)) (node (lf 14295801989) (lf 119859653066838) (lf 14295801989) (lf 14295801989)) (node (lf 55531981545509) (lf 7969759126551875895304) (lf 55531981545509) (lf 55531981545509)) (lf 3178833)) (node (node (lf 121506840682645) (lf 17047060606) (lf 121506840682645) (lf 121506840682645)) (node (lf 8707854109071898132676) (lf 131948912345174) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16175177901) (lf 1044936278552674324) (lf 16175177901) (lf 16175177901)) (lf 3219847))) (node (node (node (lf 1335431) (lf 123156845821963) (lf 1335431) (lf 1335431)) (node (lf 1400875) (lf 12886425772) (lf 1400875) (lf 1400875)) (node (lf 48934106587207) (lf 1103473178908606496) (lf 48934106587207) (lf 48934106587207)) (node (lf 136904835801273) (lf 936853188446388286) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 6346382602072256233604) (lf 136348502523990) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 855786745484361882) (lf 136347495727158) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 69825364418591) (lf 1103490773108179006) (lf 69825364418591) (lf 69825364418591)) (lf 3277089)) (node (node (lf 116558232961156) (lf 139650460254334) (lf 116558232961156) (lf 116558232961156)) (node (lf 15638077639) (lf 1117024661869101168) (lf 15638077639) (lf 15638077639)) (node (lf 128108608643239) (lf 5903624713299868942348) (lf 128108608643239) (lf 128108608643239)) (lf 3359067)) (node (node (lf 4228112407) (lf 14631256154) (lf 4228112407) (lf 4228112407)) (node (lf 7449862223) (lf 9371981937213971415130) (lf 7449862223) (lf 7449862223)) (node (lf 17114718439) (lf 8191093041535610290198) (lf 17114718439) (lf 17114718439)) (lf 11544002571))) (node (node (node (lf 4630618117) (lf 119852807667723) (lf 4630618117) (lf 4630618117)) (node (lf 129753983303820) (lf 136352328155256) (lf 129753983303820) (lf 129753983303820)) (node (lf 8120901719) (lf 1103490771363348516) (lf 8120901719) (lf 8120901719)) (node (lf 140204310257855) (lf 8560226106682844512324) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1433739) (lf 1144050653854679160) (lf 1433739) (lf 1433739)) (node (lf 1144019871287689374) (lf 1144026468021420108) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1144036915530023070) (lf 1103496271471706186) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3244337)) (node (node (lf 5972877333) (lf 116558702346324) (lf 5972877333) (lf 5972877333)) (node (lf 972891882010476680) (lf 116554944135252) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 9076870068535266164902) (lf 7969669056758351577100) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3424613)) (node (node (lf 1297089471455674384) (lf 116561923440716) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 62128917192721) (lf 1103463281693196296) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507192107241) (lf 7969876227838769135638) (lf 132507192107241) (lf 132507192107241)) (lf 119857237549146))) (node (node (node (lf 188423) (lf 12885606407) (lf 188423) (lf 188423)) (node (lf 16040452267) (lf 139650460008502) (lf 16040452267) (lf 16040452267)) (node (lf 1558295504352788506) (lf 1103503965637296166) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3514795)) (node (node (lf 3288604689) (lf 11544002614) (lf 3288604689) (lf 3288604689)) (node (lf 13624713411) (lf 1117015865373425760) (lf 13624713411) (lf 13624713411)) (node (lf 123709890896033) (lf 5534689829625983565832) (lf 123709890896033) (lf 123709890896033)) (lf 3547567)) (node (node (lf 120407060603027) (lf 1035951070067343456) (lf 120407060603027) (lf 120407060603027)) (node (lf 1679437) (lf 8855473099850629562452) (lf 1679437) (lf 1679437)) (node (lf 16040960203) (lf 8191029990041315360788) (lf 16040960203) (lf 16040960203)) (lf 3457393)) (node (node (lf 2885984291) (lf 14630469718) (lf 2885984291) (lf 2885984291)) (node (lf 16175079633) (lf 1103512759717183496) (lf 16175079633) (lf 16175079633)) (node (lf 2007251) (lf 891813892027105312) (lf 2007251) (lf 2007251)) (lf 13691314252)))) (node (node (node (node (lf 286731) (lf 16644137080) (lf 286731) (lf 286731)) (node (lf 56628540137507) (lf 17046683748) (lf 56628540137507) (lf 56628540137507)) (node (lf 1531272257522516036) (lf 1103473178237517846) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 7986798647) (lf 936849888703545382) (lf 7986798647) (lf 7986798647))) (node (node (lf 1206973497100812292) (lf 1008922874092453972) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 16644571321) (lf 1144030862041055286) (lf 16644571321) (lf 16644571321)) (node (lf 14832738461) (lf 134705744511024) (lf 14832738461) (lf 14832738461)) (lf 3227927)) (node (node (lf 12013756563) (lf 131951865233462) (lf 12013756563) (lf 12013756563)) (node (lf 12027736546106338197510) (lf 131954281152598) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1603336999258325028) (lf 936849886690279432) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3342673)) (node (node (lf 990879889489084564) (lf 14227767350) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 8707854107422429315212) (lf 1144040757645852758) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129856897071) (lf 7674728321559367811092) (lf 62129856897071) (lf 62129856897071)) (lf 3408255))) (node (node (node (lf 1597579) (lf 131952939196528) (lf 1597579) (lf 1597579)) (node (lf 102815948431523) (lf 123157785968736) (lf 102815948431523) (lf 102815948431523)) (node (lf 48934106488855) (lf 1103489671583268896) (lf 48934106488855) (lf 48934106488855)) (node (lf 1121530463204868280) (lf 999907981276201030) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 253969) (lf 1035947770123173978) (lf 253969) (lf 253969)) (node (lf 1432213954964602910) (lf 112163072458828) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 123710025195727) (lf 1103490773510832196) (lf 123710025195727) (lf 123710025195727)) (lf 3211559)) (node (node (lf 5838659603) (lf 119859653607514) (lf 5838659603) (lf 5838659603)) (node (lf 15637995657) (lf 8486457149184428113996) (lf 15637995657) (lf 15637995657)) (node (lf 128108608413863) (lf 666609713886167052) (lf 128108608413863) (lf 128108608413863)) (lf 3277151)) (node (node (lf 10805829783) (lf 16107651184) (lf 10805829783) (lf 10805829783)) (node (lf 16040730831) (lf 1144037459110953056) (lf 16040730831) (lf 16040730831)) (node (lf 17114718383) (lf 828755799991205910) (lf 17114718383) (lf 17114718383)) (lf 12483526667))) (node (node (node (lf 9463472261) (lf 136348502523958) (lf 9463472261) (lf 9463472261)) (node (lf 3288719403) (lf 116559775973460) (lf 3288719403) (lf 3288719403)) (node (lf 8120967257) (lf 1103503965503078436) (lf 8120967257) (lf 8120967257)) (lf 140204243140798)) (node (node (lf 1433759) (lf 1523868) (lf 1433759) (lf 1433759)) (node (lf 106115624272032) (lf 1035944475010842708) (lf 106115624272032) (lf 106115624272032)) (node (lf 53332689952801) (lf 1103500669920936016) (lf 53332689952801) (lf 53332689952801)) (lf 3391797)) (node (node (lf 2214764553) (lf 1144030864054665300) (lf 2214764553) (lf 2214764553)) (node (lf 1044953874766004360) (lf 1144030862041071700) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 66527500755045) (lf 101164465389580) (lf 66527500755045) (lf 66527500755045)) (lf 3408231)) (node (node (lf 106113677893777) (lf 126457528238156) (lf 106113677893777) (lf 106113677893777)) (node (lf 12396716473473078755344) (lf 1103472077786349576) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 132507124990160) (lf 7969930271034297679894) (lf 132507124990160) (lf 132507124990160)) (lf 136349911810059))) (node (node (node (lf 1237127) (lf 119859653066763) (lf 1237127) (lf 1237127)) (node (lf 167129056133136) (lf 123158187999286) (lf 167129056133136) (lf 167129056133136)) (node (lf 122610245066955) (lf 134702523826218) (lf 122610245066955) (lf 122610245066955)) (lf 3211529)) (node (node (lf 10805715085) (lf 116559776546900) (lf 10805715085) (lf 10805715085)) (node (lf 14161633475) (lf 139650460008548) (lf 14161633475) (lf 14161633475)) (node (lf 1013431976714698912) (lf 8191020976244990836744) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3162439)) (node (node (lf 120409073868947) (lf 1409078) (lf 120409073868947) (lf 120409073868947)) (node (lf 44535388872717) (lf 9372062998708729348180) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040878251) (lf 8191075026037589147668) (lf 16040878251) (lf 16040878251)) (lf 3391859)) (node (node (lf 11476967587) (lf 16107044950) (lf 11476967587) (lf 11476967587)) (node (lf 8855446076609906966672) (lf 134702523580428) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 2023603) (lf 1044936279357980704) (lf 2023603) (lf 2023603)) (lf 704519)))) (node (node (node (node (lf 77978150488493595035746308) (lf 12483657739) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10847144912192639614982) (lf 136355548954736) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 119311307530437) (lf 1103489670912180246) (lf 119311307530437) (lf 119311307530437)) (node (lf 17114783975) (lf 1071957877524906022) (lf 17114783975) (lf 17114783975))) (node (node (lf 112709673787525) (lf 1144030862645379156) (lf 112709673787525) (lf 112709673787525)) (node (lf 16644571321) (lf 119853479051318) (lf 16644571321) (lf 16644571321)) (node (lf 69825498701915) (lf 134703463465030) (lf 69825498701915) (lf 69825498701915)) (lf 3490073)) (node (node (lf 172051) (lf 116560716070996) (lf 172051) (lf 172051)) (node (lf 15503777987) (lf 1035947773948379226) (lf 15503777987) (lf 15503777987)) (node (lf 61029942616103) (lf 1071957875511640072) (lf 61029942616103) (lf 61029942616103)) (lf 3473749)) (node (node (lf 1302559) (lf 15435874358) (lf 1302559) (lf 1302559)) (node (lf 5436465223) (lf 1008926170010091610) (lf 5436465223) (lf 5436465223)) (node (lf 110621361578709332299202606) (lf 8191327227616722354196) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 1105931))) (node (node (node (lf 7158066364012550996100) (lf 12483354678) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12550791339) (lf 112163072344140) (lf 12550791339) (lf 12550791339)) (node (lf 103367511432038939215151126) (lf 1103503965234642976) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16376496348) (lf 972891881070067792) (lf 16376496348) (lf 16376496348))) (node (node (lf 647215) (lf 1144034161180262490) (lf 647215) (lf 647215)) (node (lf 106115691405471) (lf 12886425700) (lf 106115691405471) (lf 106115691405471)) (node (lf 140202833862815) (lf 1103509465208782916) (lf 140202833862815) (lf 140202833862815)) (lf 3326247)) (node (node (lf 84023517546408279781031942) (lf 131954281513072) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 15638143173) (lf 112156897624140) (lf 15638143173) (lf 15638143173)) (node (lf 135805726941383) (lf 7305577262904345001996) (lf 135805726941383) (lf 135805726941383)) (lf 3375457)) (node (node (lf 12819095707) (lf 14228652116) (lf 12819095707) (lf 12819095707)) (node (lf 14966972615) (lf 9372063005305799114848) (lf 14966972615) (lf 14966972615)) (node (lf 1974385) (lf 972859988790083606) (lf 1974385) (lf 1974385)) (lf 112160655638539))) (node (node (node (lf 10000375941) (lf 116560715898964) (lf 10000375941) (lf 10000375941)) (node (lf 3154468903) (lf 1080983768879988826) (lf 3154468903) (lf 3154468903)) (node (lf 16711950553) (lf 134701314867238) (lf 16711950553) (lf 16711950553)) (lf 3195139)) (node (node (lf 1187857) (lf 1278038) (lf 1187857) (lf 1187857)) (node (lf 12953518240) (lf 123157785346134) (lf 12953518240) (lf 12953518240)) (node (lf 12986944728738332016672) (lf 1103503968992739416) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3408183)) (node (node (lf 1261056276323024916) (lf 131951865233494) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 12175256455500754599946) (lf 9150566961834990714964) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1621361843598311524) (lf 7969849200743446724620) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3162479)) (node (node (lf 864779649745649808) (lf 14227783764) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 15101206735) (lf 1103486371437723656) (lf 15101206735) (lf 15101206735)) (node (lf 974931) (lf 6272613645666841002010) (lf 974931) (lf 974931)) (lf 1409159))) (node (node (node (lf 1188959098322862084) (lf 136352327852152) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1466419) (lf 954875276826345526) (lf 1466419) (lf 1466419)) (node (lf 999920078253867162) (lf 1103500667370799146) (lf 999920078253867162) (lf 999920078253867162)) (lf 3178765)) (node (node (lf 14027071633) (lf 11544002660) (lf 14027071633) (lf 14027071633)) (node (lf 55531042086981) (lf 1008918479602712652) (lf 55531042086981) (lf 55531042086981)) (node (lf 6913040483) (lf 7969669054559328321544) (lf 6913040483) (lf 6913040483)) (lf 3293511)) (node (node (lf 8043618171440365453450) (lf 14228488276) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 114912724082829) (lf 1117012562409111638) (lf 114912724082829) (lf 114912724082829)) (node (lf 130857723248810) (lf 7969759133148945661972) (lf 130857723248810) (lf 130857723248810)) (lf 3375481)) (node (node (lf 12013854883) (lf 14630551642) (lf 12013854883) (lf 12013854883)) (node (lf 6107619411) (lf 1103500665357533196) (lf 6107619411) (lf 6107619411)) (node (lf 1108019663920054450) (lf 891813892295540772) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 15033491552)))) (node (node (node (node (lf 1335429) (lf 116559775957003) (lf 1335429) (lf 1335429)) (node (lf 1035923583015338118) (lf 12886310966) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 9003002018649834406036) (lf 1103500666028621846) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 206716307161192) (lf 114361557975088) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 95118293049477) (lf 123151745466379) (lf 95118293049477) (lf 95118293049477)) (node (lf 104466155454634) (lf 1035951066443415606) (lf 104466155454634) (lf 104466155454634)) (node (lf 69825498701903) (lf 134705074077790) (lf 69825498701903) (lf 69825498701903)) (lf 3244315)) (node (node (lf 117108525670547) (lf 12483526756) (lf 117108525670547) (lf 117108525670547)) (node (lf 14564253893) (lf 123158188032096) (lf 14564253893) (lf 14564253893)) (node (lf 65427854647335) (lf 8560262102494514708488) (lf 65427854647335) (lf 65427854647335)) (lf 3408215)) (node (node (lf 6375612447) (lf 1573050) (lf 6375612447) (lf 6375612447)) (node (lf 6375989323) (lf 9371954915616207143002) (lf 6375989323) (lf 6375989323)) (node (lf 16175194287) (lf 7969714098252183502870) (lf 16175194287) (lf 16175194287)) (lf 1277959))) (node (node (node (lf 2483101701) (lf 116557292929078) (lf 2483101701) (lf 2483101701)) (node (lf 130303739125901) (lf 123158188621920) (lf 130303739125901) (lf 130303739125901)) (node (lf 66526426882133) (lf 134701180649508) (lf 66526426882133) (lf 66526426882133)) (node (lf 1720444884563640382) (lf 1044953873154637912) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1302673) (lf 131950724382820) (lf 1302673) (lf 1302673)) (node (lf 140200551866543) (lf 112162668986444) (lf 140200551866543) (lf 140200551866543)) (node (lf 1008928926708908190) (lf 1103500669249847366) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3260715)) (node (node (lf 10604437638) (lf 1008918477186793548) (lf 10604437638) (lf 10604437638)) (node (lf 14564335753) (lf 9150593979034708475980) (lf 14564335753) (lf 14564335753)) (node (lf 9076870068535266394310) (lf 8191020978444014092300) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3490145)) (node (node (lf 14966841503) (lf 1572964) (lf 14966841503) (lf 14966841503)) (node (lf 53331750412365) (lf 9372026979807314968678) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129454063665) (lf 999900282413105174) (lf 62129454063665) (lf 62129454063665)) (lf 116558702665812))) (node (node (node (lf 13221666949) (lf 136351925075979) (lf 13221666949) (lf 13221666949)) (node (lf 7449468967) (lf 1144046258291196016) (lf 7449468967) (lf 7449468967)) (node (lf 50033349713947) (lf 1103490771497566246) (lf 50033349713947) (lf 50033349713947)) (lf 3318163)) (node (node (lf 5435957261) (lf 15436316774) (lf 5435957261) (lf 5435957261)) (node (lf 5033746499) (lf 119859250495578) (lf 5033746499) (lf 5033746499)) (node (lf 123710025179297) (lf 1103512766159634536) (lf 123710025179297) (lf 123710025179297)) (lf 3244351)) (node (node (lf 10404368998033136959498) (lf 119857237229658) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 14698520779) (lf 8855446078252865290324) (lf 14698520779) (lf 14698520779)) (node (lf 16175145191) (lf 6124994653782087483412) (lf 16175145191) (lf 16175145191)) (lf 3342703)) (node (node (lf 1008911880453079184) (lf 126458065109076) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 14027432081) (lf 1103496267042521096) (lf 14027432081) (lf 14027432081)) (node (lf 679987) (lf 972862187813339162) (lf 679987) (lf 679987)) (lf 1138742))) (node (node (node (lf 221195) (lf 954875276826345479) (lf 221195) (lf 221195)) (node (lf 102266595197074) (lf 112156897542198) (lf 102266595197074) (lf 102266595197074)) (node (lf 14832853205) (lf 16443179056) (lf 14832853205) (lf 14832853205)) (lf 3293453)) (node (node (lf 1812111379) (lf 139649520730238) (lf 1812111379) (lf 1812111379)) (node (lf 11953940565910645915652) (lf 116561118150740) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15504007331) (lf 7969714090555602108424) (lf 15504007331) (lf 15504007331)) (lf 3342667)) (node (node (lf 121506840682651) (lf 1409124) (lf 121506840682651) (lf 121506840682651)) (node (lf 114912724033677) (lf 1080987063388209238) (lf 114912724033677) (lf 114912724033677)) (node (lf 1974509) (lf 891813891221798932) (lf 1974509) (lf 1974509)) (lf 3473785)) (node (node (lf 6778298403) (lf 15033204832) (lf 6778298403) (lf 6778298403)) (node (lf 14698586323) (lf 1103472078591655956) (lf 14698586323) (lf 14698586323)) (node (lf 8523817079) (lf 8560226089090658467876) (lf 8523817079) (lf 8523817079)) (lf 15436144742))))) (node (node (node (node (node (lf 286725) (lf 16107044875) (lf 286725) (lf 286725)) (node (lf 11074289796) (lf 15435874404) (lf 11074289796) (lf 11074289796)) (node (lf 1744981) (lf 1103496267847827476) (lf 1744981) (lf 1744981)) (node (lf 8523800663) (lf 882806693175001126) (lf 8523800663) (lf 8523800663))) (node (node (lf 1400971) (lf 981901276059746388) (lf 1400971) (lf 1400971)) (node (lf 11437512784544503578646) (lf 981901273039798326) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101304989) (lf 134704133701680) (lf 15101304989) (lf 15101304989)) (lf 3260687)) (node (node (lf 10403111059) (lf 10469687350) (lf 10403111059) (lf 10403111059)) (node (lf 954875284410613892) (lf 123158187999318) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 57731139018789) (lf 101164196954120) (lf 57731139018789) (lf 57731139018789)) (lf 3211601)) (node (node (lf 121506840682637) (lf 1523766) (lf 121506840682637) (lf 121506840682637)) (node (lf 8117504253868195217548) (lf 136347495727190) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906480301) (lf 1071957876316946452) (lf 15906480301) (lf 15906480301)) (lf 3416479))) (node (node (node (lf 1597575) (lf 11543543819) (lf 1597575) (lf 1597575)) (node (lf 1342097980609806346) (lf 116560716202068) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 52232775721031) (lf 134700912214048) (lf 52232775721031) (lf 52232775721031)) (node (lf 1121531563521933528) (lf 936856486981271620) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 7526974222789667537028) (lf 139647037456470) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1564735) (lf 1080990361923141686) (lf 1564735) (lf 1564735)) (node (lf 105784551419033653416149022) (lf 1103500668712976446) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3227941)) (node (node (lf 954848892909928580) (lf 112163072213068) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 14027382921) (lf 1144050657679884408) (lf 14027382921) (lf 14027382921)) (node (lf 135805726957799) (lf 6051198665889813790732) (lf 135805726957799) (lf 135805726957799)) (lf 3391835)) (node (node (lf 6375596055) (lf 15033909344) (lf 6375596055) (lf 6375596055)) (node (lf 14027448523) (lf 9372026973210245202010) (lf 14027448523) (lf 14027448523)) (node (lf 16040911055) (lf 828753600967917590) (lf 16040911055) (lf 16040911055)) (lf 11544002699))) (node (node (node (lf 2483200005) (lf 123151745204235) (lf 2483200005) (lf 2483200005)) (node (lf 1062944631225090188) (lf 112161729462348) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 66526963769429) (lf 1103492970386636836) (lf 66526963769429) (lf 66526963769429)) (lf 140203773386943)) (node (node (lf 1695883) (lf 1144050654123114616) (lf 1695883) (lf 1695883)) (node (lf 1144019871287591070) (lf 116560715497556) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 1843297) (lf 1103500669518282826) (lf 1843297) (lf 1843297)) (lf 3260721)) (node (node (lf 2214780937) (lf 1035944472997576788) (lf 2214780937) (lf 2214780937)) (node (lf 1044949476048404616) (lf 1035944469373567060) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 9076870067985174806694) (lf 6272586616372495335436) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3457381)) (node (node (lf 106113677910173) (lf 13690912844) (lf 106113677910173) (lf 106113677910173)) (node (lf 12396644407632502292496) (lf 1103464381204840456) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 132507192074449) (lf 7674737329858134196246) (lf 132507192074449) (lf 132507192074449)) (lf 123155772080139))) (node (node (node (lf 319495) (lf 12886007894) (lf 319495) (lf 319495)) (node (lf 12819226791) (lf 112163071557686) (lf 12819226791) (lf 12819226791)) (node (lf 122610379350219) (lf 1103509463195516966) (lf 122610379350219) (lf 122610379350219)) (lf 3547567)) (node (node (lf 5436088337) (lf 12483657884) (lf 5436088337) (lf 5436088337)) (node (lf 13624729795) (lf 1144037463137697888) (lf 13624729795) (lf 13624729795)) (node (lf 123709622460577) (lf 5903624711100845686792) (lf 123709622460577) (lf 123709622460577)) (lf 3178821)) (node (node (lf 120409073885339) (lf 1144037461124431968) (lf 120409073885339) (lf 120409073885339)) (node (lf 44535388921925) (lf 9371981933915436531796) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040960171) (lf 8559964871516177481748) (lf 16040960171) (lf 16040960171)) (lf 3482023)) (node (node (lf 2886000675) (lf 15033172054) (lf 2886000675) (lf 2886000675)) (node (lf 15101206673) (lf 1103463281961631756) (lf 15101206673) (lf 15101206673)) (node (lf 2007219) (lf 936849888300892192) (lf 2007219) (lf 2007219)) (lf 13690830859)))) (node (node (node (node (lf 548875) (lf 17046757502) (lf 548875) (lf 548875)) (node (lf 56628540203047) (lf 131956831289446) (lf 56628540203047) (lf 56628540203047)) (node (lf 1531272257522515988) (lf 134700241125398) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 7986667575) (lf 972878685722574886) (lf 7986667575) (lf 7986667575))) (node (node (lf 9887797105876965343236) (lf 1035944471588290644) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 16644571321) (lf 119852807929910) (lf 16644571321) (lf 16644571321)) (node (lf 1826911) (lf 134706147213360) (lf 1826911) (lf 1826911)) (lf 3277079)) (node (node (lf 14161240211) (lf 139648446742582) (lf 14161240211) (lf 14161240211)) (node (lf 12027736550504384708614) (lf 139650862661718) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1603338648727093284) (lf 972878683709308936) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3375445)) (node (node (lf 990879889489084556) (lf 704566) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 8707854109071898083468) (lf 1117024657037197398) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 69826572574799) (lf 8191246162823429537812) (lf 69826572574799) (lf 69826572574799)) (lf 3441023))) (node (node (node (lf 1335443) (lf 136350985551883) (lf 1335443) (lf 1335443)) (node (lf 11611234467) (lf 12483657828) (lf 11611234467) (lf 11611234467)) (node (lf 52232641470535) (lf 1103490771094913056) (lf 52232641470535) (lf 52232641470535)) (node (lf 2007277) (lf 1044943977549987910) (lf 2007277) (lf 2007277))) (node (node (lf 647185) (lf 1080983766665396314) (lf 647185) (lf 647185)) (node (lf 11732696719070564040734) (lf 116561118969940) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 140202833862875) (lf 1103496271069052996) (lf 140202833862875) (lf 140202833862875)) (lf 3227943)) (node (node (lf 3691241495) (lf 123158188490848) (lf 3691241495) (lf 3691241495)) (node (lf 14564335813) (lf 9150539935839179931724) (lf 14564335813) (lf 14564335813)) (node (lf 131407143526599) (lf 828743704692031500) (lf 131407143526599) (lf 131407143526599)) (lf 3293535)) (node (node (lf 12819112095) (lf 16644522104) (lf 12819112095) (lf 12819112095)) (node (lf 13893198023) (lf 9371981940512506298464) (lf 13893198023) (lf 13893198023)) (node (lf 140203773452495) (lf 7305676347593705472022) (lf 140203773452495) (lf 140203773452495)) (lf 12886179975))) (node (node (node (lf 10000343173) (lf 139647037456438) (lf 10000343173) (lf 10000343173)) (node (lf 3288719399) (lf 1008922876307046484) (lf 3288719399) (lf 3288719399)) (node (lf 15101272277) (lf 1103509463061299236) (lf 15101272277) (lf 15101272277)) (lf 140203706269886)) (node (node (lf 1695903) (lf 1573020) (lf 1695903) (lf 1695903)) (node (lf 12953567416) (lf 1080980471284629588) (lf 12953567416) (lf 12953567416)) (node (lf 53332287299617) (lf 1103503968455868496) (lf 53332287299617) (lf 53332287299617)) (lf 3473717)) (node (node (lf 5972959253) (lf 119857237147734) (lf 5972959253) (lf 5972959253)) (node (lf 1663051) (lf 8265123246295321624660) (lf 1663051) (lf 1663051)) (node (lf 66528037642343) (lf 936825693676109836) (lf 66528037642343) (lf 66528037642343)) (lf 3457383)) (node (node (lf 123705863938193) (lf 131955086458956) (lf 123705863938193) (lf 123705863938193)) (node (lf 14027448525) (lf 1103473177297993736) (lf 14027448525) (lf 14027448525)) (node (lf 132507124957392) (lf 8560226081394077073430) (lf 132507124957392) (lf 132507124957392)) (lf 136349911965816))) (node (node (node (lf 1368199) (lf 123158187999243) (lf 1368199) (lf 1368199)) (node (lf 1369155862660497424) (lf 126456722931766) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 122610245066907) (lf 1103489672254357546) (lf 122610245066907) (lf 122610245066907)) (lf 3227913)) (node (node (lf 14026940557) (lf 11544002646) (lf 14026940557) (lf 14026940557)) (node (lf 1613893) (lf 1144046259230720112) (lf 1613893) (lf 1613893)) (node (lf 1013431976446263456) (lf 5903633718300100444168) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3211591)) (node (node (lf 6862900449933387776138) (lf 1523884) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1495239061920104460) (lf 119853479051350) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 16040681643) (lf 7453223277486374420500) (lf 16040681643) (lf 16040681643)) (lf 3424627)) (node (node (lf 12013838499) (lf 16643981398) (lf 12013838499) (lf 12013838499)) (node (lf 1728595) (lf 1103490769752735756) (lf 1728595) (lf 1728595)) (node (lf 1859795) (lf 8191327234213792120864) (lf 1859795) (lf 1859795)) (lf 1106006)))) (node (node (node (node (lf 1106053) (lf 12483657867) (lf 1106053) (lf 1106053)) (node (lf 10847144912193109417990) (lf 139654083887216) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 121510599237781) (lf 1103490770423824406) (lf 121510599237781) (lf 121510599237781)) (node (lf 139654621749478) (lf 7969849215037097885734) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 95118293082253) (lf 119855827861590) (lf 95118293082253) (lf 95118293082253)) (node (lf 105015911276699) (lf 1080983764853276726) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332690001999) (lf 134703731900490) (lf 53332690001999) (lf 53332690001999)) (lf 3522841)) (node (node (lf 5704425491) (lf 12483526742) (lf 5704425491) (lf 5704425491)) (node (lf 15503843527) (lf 1080983770222166106) (lf 15503843527) (lf 15503843527)) (node (lf 57731273252903) (lf 8191246156226359771144) (lf 57731273252903) (lf 57731273252903)) (lf 3490133)) (node (node (lf 2214846491) (lf 16107044918) (lf 2214846491) (lf 2214846491)) (node (lf 6376005711) (lf 8486511200076538052698) (lf 6376005711) (lf 6376005711)) (node (lf 16175194343) (lf 7969687076654419230742) (lf 16175194343) (lf 16175194343)) (lf 116557292929035))) (node (node (node (lf 1089541) (lf 12886007862) (lf 1089541) (lf 1089541)) (node (lf 12550758563) (lf 116561118855252) (lf 12550758563) (lf 12550758563)) (node (lf 103367511405016791359471638) (lf 1103509462792863776) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2089087) (lf 999913478834339920) (lf 2089087) (lf 2089087))) (node (node (lf 81605370723245044590002182) (lf 1117015860944044043) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 140200686117051) (lf 136352328269944) (lf 140200686117051) (lf 140200686117051)) (node (lf 140202699612367) (lf 1103512763743715396) (lf 140202699612367) (lf 140202699612367)) (lf 3162411)) (node (node (lf 86871553228934) (lf 136352328024184) (lf 86871553228934) (lf 86871553228934)) (node (lf 14564237449) (lf 1035940071327055948) (lf 14564237449) (lf 14564237449)) (node (lf 135805726941351) (lf 7453151215494289850380) (lf 135805726941351) (lf 135805726941351)) (lf 3408225)) (node (node (lf 14966579355) (lf 1572950) (lf 14966579355) (lf 14966579355)) (node (lf 16040714439) (lf 1144040757645852772) (lf 16040714439) (lf 16040714439)) (node (lf 62129856913489) (lf 891813891356016662) (lf 62129856913489) (lf 62129856913489)) (lf 112160656154700))) (node (node (node (lf 11074117765) (lf 12483354710) (lf 11074117765) (lf 11074117765)) (node (lf 4228243499) (lf 1117012565899018330) (lf 4228243499) (lf 4228243499)) (node (lf 136354476007636) (lf 134702523793446) (lf 136354476007636) (lf 136354476007636)) (lf 3227907)) (node (node (lf 1140957193) (lf 14631010394) (lf 1140957193) (lf 1140957193)) (node (lf 1597507) (lf 12483067990) (lf 1597507) (lf 1597507)) (node (lf 1585320401054597152) (lf 1103509466550960216) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3424567)) (node (node (lf 1261056275651919880) (lf 136349911810134) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 13893214411) (lf 9371927890719907987540) (lf 13893214411) (lf 13893214411)) (node (lf 1621361844068098150) (lf 8191264172823892541452) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 3244399)) (node (node (lf 1008894837821505680) (lf 119860995244116) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 16174948559) (lf 1103489669972656136) (lf 16174948559) (lf 16174948559)) (node (lf 974899) (lf 828753601236353050) (lf 974899) (lf 974899)) (lf 1409163))) (node (node (node (lf 79174032212100) (lf 136352327729163) (lf 79174032212100) (lf 79174032212100)) (node (lf 450611) (lf 112155958018102) (lf 450611) (lf 450611)) (node (lf 999920078253801626) (lf 1103503965905731626) (lf 999920078253801626) (lf 999920078253801626)) (lf 3195149)) (node (node (lf 936836693155217544) (lf 126455381196902) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 55530505150469) (lf 112163071754316) (lf 55530505150469) (lf 55530505150469)) (node (lf 6778806339) (lf 8191029983444245594120) (lf 6778806339) (lf 6778806339)) (lf 3342663)) (node (node (lf 8043618172539877081226) (lf 1409110) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 121509793849541) (lf 1144034160575987798) (lf 121509793849541) (lf 121509793849541)) (node (lf 130857723052202) (lf 101165002260500) (lf 130857723052202) (lf 130857723052202)) (lf 3408249)) (node (node (lf 15235080355) (lf 131956025983066) (lf 15235080355) (lf 15235080355)) (node (lf 5839151171) (lf 1103509461450686476) (lf 5839151171) (lf 5839151171)) (node (lf 2040053) (lf 936849888569327652) (lf 2040053) (lf 2040053)) (lf 819207)))) (node (node (node (node (lf 1597573) (lf 11543830614) (lf 1597573) (lf 1597573)) (node (lf 126455045701766) (lf 112161729380406) (lf 126455045701766) (lf 126455045701766)) (node (lf 9002984002601856041108) (lf 1103503964563554326) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 206716307161176) (lf 118759604551728) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 112710479093893) (lf 6711590923) (lf 112710479093893) (lf 112710479093893)) (node (lf 104466155454618) (lf 1144037459110920246) (lf 104466155454618) (lf 104466155454618)) (node (lf 69825498701855) (lf 134705745166440) (lf 69825498701855) (lf 69825498701855)) (lf 3277083)) (node (node (lf 117108525670533) (lf 126456320720998) (lf 117108525670533) (lf 117108525670533)) (node (lf 15637995717) (lf 1117015865776078944) (lf 15637995717) (lf 15637995717)) (node (lf 108203214782563847118798918) (lf 8781650052977196253192) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3424599)) (node (node (lf 2080595991) (lf 13691732044) (lf 2080595991) (lf 2080595991)) (node (lf 7449731147) (lf 1035947767908565082) (lf 7449731147) (lf 7449731147)) (node (lf 140203907735783) (lf 8191075027137100775446) (lf 140203907735783) (lf 140203907735783)) (lf 1278087))) (node (node (node (lf 4630585349) (lf 116553870131211) (lf 4630585349) (lf 4630585349)) (node (lf 130303739076749) (lf 12886311012) (lf 130303739076749) (lf 130303739076749)) (node (lf 5973401685) (lf 134702523777060) (lf 5973401685) (lf 5973401685)) (node (lf 1720444884563509310) (lf 1071975470918910040) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1433745) (lf 136347495727115) (lf 1433745) (lf 1433745)) (node (lf 140200551866527) (lf 981896881435787340) (lf 140200551866527) (lf 140200551866527)) (node (lf 1144037465621479582) (lf 1103503967784779846) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3309867)) (node (node (lf 86871553228934) (lf 1035940074951065676) (lf 86871553228934) (lf 86871553228934)) (node (lf 15638077577) (lf 9372062994310682837068) (lf 15638077577) (lf 15638077577)) (node (lf 9076870068535266394278) (lf 8559955859918876213260) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3514795)) (node (node (lf 1318945) (lf 16107700336) (lf 1318945) (lf 1318945)) (node (lf 62128917192783) (lf 9372063008604333998182) (lf 62128917192783) (lf 62128917192783)) (node (lf 1657386792662138960) (lf 1044936278686892054) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 10470088790))) (node (node (node (lf 13221798021) (lf 139650460082302) (lf 13221798021) (lf 13221798021)) (node (lf 7449600047) (lf 12886425654) (lf 7449600047) (lf 7449600047)) (node (lf 1558297154224275530) (lf 1103492970520854566) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3350935)) (node (node (lf 2214731785) (lf 16107405424) (lf 2214731785) (lf 2214731785)) (node (lf 6644359235) (lf 1080983769819512922) (lf 6644359235) (lf 6644359235)) (node (lf 123710025113761) (lf 5460866824533992112136) (lf 123710025113761) (lf 123710025113761)) (lf 3277119)) (node (node (lf 102815008792731) (lf 1035947771532460122) (lf 102815008792731) (lf 102815008792731)) (node (lf 14698537163) (lf 9150593983432754987092) (lf 14698537163) (lf 14698537163)) (node (lf 16712016103) (lf 828744804740546580) (lf 16712016103) (lf 16712016103)) (lf 3375473)) (node (node (lf 1008911880453062800) (lf 131955623329876) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 132506252353741) (lf 1103500665089097736) (lf 132506252353741) (lf 132506252353741)) (node (lf 1666396739890462770) (lf 936849887898239002) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 1572999))) (node (node (node (lf 352267) (lf 954875276826345483) (lf 352267) (lf 352267)) (node (lf 303125) (lf 1035940071326974006) (lf 303125) (lf 303125)) (node (lf 14832853197) (lf 134702925594672) (lf 14832853197) (lf 14832853197)) (lf 3326221)) (node (node (lf 1812127763) (lf 12483526710) (lf 1812127763) (lf 1812127763)) (node (lf 14295802051) (lf 981901279884951636) (lf 14295802051) (lf 14295802051)) (node (lf 1859779) (lf 8191075019440519381000) (lf 1859779) (lf 1859779)) (lf 3375437)) (node (node (lf 86322065875085) (lf 15436447846) (lf 86322065875085) (lf 86322065875085)) (node (lf 130306155323533) (lf 1117015860944044118) (lf 130306155323533) (lf 130306155323533)) (node (lf 1941709) (lf 936849887495585812) (lf 1941709) (lf 1941709)) (lf 3506553)) (node (node (lf 6778298373) (lf 126458870415456) (lf 6778298373) (lf 6778298373)) (node (lf 14295916739) (lf 1103473178103300116) (lf 14295916739) (lf 14295916739)) (node (lf 8121147495) (lf 828755801064947750) (lf 8121147495) (lf 8121147495)) (lf 15435874315))))) (node (node (node (node (node (lf 548869) (lf 16107266160) (lf 548869) (lf 548869)) (node (lf 11544076420) (lf 16107044964) (lf 11544076420) (lf 11544076420)) (node (lf 46734814781461) (lf 1103509461987557396) (lf 46734814781461) (lf 46734814781461)) (node (lf 8523800631) (lf 891813892429758502) (lf 8523800631) (lf 8523800631))) (node (node (lf 1663115) (lf 981901273039798283) (lf 1663115) (lf 1663115)) (node (lf 11437512780695877238806) (lf 1035944469373550646) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14832804045) (lf 134704670638128) (lf 14832804045) (lf 14832804045)) (lf 3293455)) (node (node (lf 12013723795) (lf 123155772080182) (lf 12013723795) (lf 12013723795)) (node (lf 1630279) (lf 12885721174) (lf 1630279) (lf 1630279)) (node (lf 1603338648727339076) (lf 972852292208689160) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3244369)) (node (node (lf 121506572181645) (lf 1572918) (lf 121506572181645) (lf 121506572181645)) (node (lf 8707800064226900869260) (lf 139646433263702) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1957999) (lf 7969849205141493235732) (lf 1957999) (lf 1957999)) (lf 3359103))) (node (node (node (lf 1204363) (lf 11543863396) (lf 1204363) (lf 1204363)) (node (lf 1342097980609806346) (lf 12483657814) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 52232775720983) (lf 134702523744288) (lf 52232775720983) (lf 52232775720983)) (node (lf 1121531563521933496) (lf 1044942878038360132) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 7527046280383705464964) (lf 1008926169741606923) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 69823216672815) (lf 1144040757645852726) (lf 69823216672815) (lf 69823216672815)) (node (lf 105785658228184424664121374) (lf 1103503967247908926) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3309861)) (node (node (lf 116558702747780) (lf 116561118724180) (lf 116558702747780) (lf 116558702747780)) (node (lf 15638143175) (lf 8043735291414593568844) (lf 15638143175) (lf 15638143175)) (node (lf 131407277777095) (lf 6124985642184786214924) (lf 131407277777095) (lf 131407277777095)) (lf 3440987)) (node (node (lf 6375858207) (lf 1523812) (lf 6375858207) (lf 6375858207)) (node (lf 14027448519) (lf 9372063002007264231514) (lf 14027448519) (lf 14027448519)) (node (lf 16040911023) (lf 7305658333195195957270) (lf 16040911023) (lf 16040911023)) (lf 10470088758))) (node (node (node (lf 4630683653) (lf 126452897726518) (lf 4630683653) (lf 4630683653)) (node (lf 129753983254668) (lf 1080976072298594380) (lf 129753983254668) (lf 129753983254668)) (node (lf 6510288981) (lf 1103496268921569316) (lf 6510288981) (lf 6510288981)) (lf 140204243271902)) (node (node (lf 1302663) (lf 1409180) (lf 1302663) (lf 1302663)) (node (lf 1144019321196232862) (lf 981901279482298452) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 53332690018385) (lf 1103509465611436106) (lf 53332690018385) (lf 53332690018385)) (lf 3309873)) (node (node (lf 5972959255) (lf 1080980469271363668) (lf 5972959255) (lf 5972959255)) (node (lf 1044953874094915720) (lf 1080980466318360660) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 1908841) (lf 7453178237092054122508) (lf 1908841) (lf 1908841)) (lf 3506533)) (node (node (lf 123705863954589) (lf 123158993305676) (lf 123705863954589) (lf 123705863954589)) (node (lf 12396716465226540220432) (lf 1103466580228128776) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 1085498367919587536) (lf 7969885235038023893014) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 10470121572))) (node (node (node (lf 581639) (lf 12885606411) (lf 581639) (lf 581639)) (node (lf 16040452263) (lf 12885606454) (lf 16040452263) (lf 16040452263)) (node (lf 122610379350171) (lf 1103512761730449446) (lf 122610379350171) (lf 122610379350171)) (lf 3383707)) (node (node (lf 5436219409) (lf 12886311068) (lf 5436219409) (lf 5436219409)) (node (lf 14161600707) (lf 131953878499428) (lf 14161600707) (lf 14161600707)) (node (lf 1013431976714764496) (lf 828743704423596040) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3195205)) (node (node (lf 120407194820755) (lf 136349911810148) (lf 120407194820755) (lf 120407194820755)) (node (lf 44535388921869) (lf 9150666041026793046100) (lf 44535388921869) (lf 44535388921869)) (node (lf 15906463915) (lf 828750302298767380) (lf 15906463915) (lf 15906463915)) (lf 3506545)) (node (node (lf 6644097059) (lf 819286) (lf 6644097059) (lf 6644097059)) (node (lf 16174948497) (lf 1103472078054785036) (lf 16174948497) (lf 16174948497)) (node (lf 2023651) (lf 972878685319921696) (lf 2023651) (lf 2023651)) (lf 14228185172)))) (node (node (node (node (lf 286739) (lf 11543830582) (lf 286739) (lf 286739)) (node (lf 10846928735012479320070) (lf 136354877866086) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1531270608053633044) (lf 134702523662358) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 17114800375) (lf 999900283486847014) (lf 17114800375) (lf 17114800375))) (node (node (lf 9887797105876965343236) (lf 1080980468130512980) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 2031801) (lf 123151745466422) (lf 2031801) (lf 2031801)) (node (lf 53332690034775) (lf 134702926594110) (lf 53332690034775) (lf 53332690034775)) (lf 3293463)) (node (node (lf 7748434236364146507923) (lf 12886425756) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12027736550504854511622) (lf 1008926176184107098) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1892455) (lf 999900281473581064) (lf 1892455) (lf 1892455)) (lf 3391829)) (node (node (lf 990878240020267148) (lf 15033172022) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1695823) (lf 1144046255204073558) (lf 1695823) (lf 1695823)) (node (lf 13503521126143398363182) (lf 7674755343157132083220) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 3473791))) (node (node (node (lf 1597587) (lf 136350985707640) (lf 1597587) (lf 1597587)) (node (lf 12550774955) (lf 136351925502072) (lf 12550774955) (lf 12550774955)) (node (lf 52232641372183) (lf 1103492970118201376) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007261) (lf 1071965575314260038) (lf 2007261) (lf 2007261))) (node (node (lf 385055) (lf 1117012562409111563) (lf 385055) (lf 385055)) (node (lf 11732696719070564040734) (lf 12886425686) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 123710025195679) (lf 1103500669115629636) (lf 123710025195679) (lf 123710025195679)) (lf 3260711)) (node (node (lf 5838725143) (lf 12886179940) (lf 5838725143) (lf 5838725143)) (node (lf 15638077637) (lf 9371900864724097204300) (lf 15638077637) (lf 15638077637)) (node (lf 131407143526567) (lf 7010429357724455305228) (lf 131407143526567) (lf 131407143526567)) (lf 3318163)) (node (node (lf 14966595743) (lf 17047175294) (lf 14966595743) (lf 14966595743)) (node (lf 14966972619) (lf 9150666047623862812768) (lf 14966972619) (lf 14966972619)) (node (lf 140203773452463) (lf 7969759134248457289750) (lf 140203773452463) (lf 140203773452463)) (lf 12886179851))) (node (node (node (lf 11074084997) (lf 12886425735) (lf 11074084997) (lf 11074084997)) (node (lf 4228259887) (lf 11543543894) (lf 4228259887) (lf 4228259887)) (node (lf 136904298930389) (lf 1103512761596231716) (lf 136904298930389) (lf 136904298930389)) (lf 3162371)) (node (node (lf 1695919) (lf 13691486284) (lf 1695919) (lf 1695919)) (node (lf 106115624272032) (lf 1117009268303659092) (lf 106115624272032) (lf 106115624272032)) (node (lf 1585320401457315920) (lf 1103509466014089296) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3522869)) (node (node (lf 5972860937) (lf 123155772080214) (lf 5972860937) (lf 5972860937)) (node (lf 99739700883462732043010058) (lf 981901273710936148) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 66528037642341) (lf 936849886958714892) (lf 66528037642341) (lf 66528037642341)) (lf 3309929)) (node (node (lf 123708011454621) (lf 136353133035596) (lf 123708011454621) (lf 123708011454621)) (node (lf 123709085573325) (lf 134699301601288) (lf 123709085573325) (lf 123709085573325)) (node (lf 132506990739664) (lf 8191327228716233981974) (lf 132506990739664) (lf 132506990739664)) (lf 139648446816382))) (node (node (node (lf 1630343) (lf 12885721099) (lf 1630343) (lf 1630343)) (node (lf 1369155862660497424) (lf 131954281152566) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 122610245001371) (lf 1103490771766001706) (lf 122610245001371) (lf 122610245001371)) (lf 3293449)) (node (node (lf 10805715081) (lf 119858311430234) (lf 10805715081) (lf 10805715081)) (node (lf 55530505150531) (lf 112163071639628) (lf 55530505150531) (lf 55530505150531)) (node (lf 1013430876934635680) (lf 828744803935240200) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3227975)) (node (node (lf 8043492070650799079562) (lf 1573036) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1495237412451287052) (lf 1035947767908483158) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 15235375275) (lf 828753600833699860) (lf 15235375275) (lf 15235375275)) (lf 3506547)) (node (node (lf 15235063971) (lf 17046683734) (lf 15235063971) (lf 15235063971)) (node (lf 5839167571) (lf 1103492968776024076) (lf 5839167571) (lf 5839167571)) (node (lf 1859763) (lf 8560262115688654241824) (lf 1859763) (lf 1859763)) (lf 704523)))) (node (node (node (node (lf 1138821) (lf 12886310923) (lf 1138821) (lf 1138821)) (node (lf 88859811120685952352403462) (lf 139654620758136) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 119311307415701) (lf 1103492969447112726) (lf 119311307415701) (lf 119311307415701)) (node (lf 2039929) (lf 8191327237512327004198) (lf 2039929) (lf 2039929))) (node (node (lf 112710479126669) (lf 119852807929867) (lf 112710479126669) (lf 112710479126669)) (node (lf 105015911211163) (lf 1144034160575987766) (lf 105015911211163) (lf 105015911211163)) (node (lf 69825498701911) (lf 134704134553680) (lf 69825498701911) (lf 69825498701911)) (lf 3162395)) (node (node (lf 172037) (lf 119859250954330) (lf 172037) (lf 172037)) (node (lf 1035941177349128326) (lf 1117012567241195610) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 56631493189671) (lf 7969930263337716285448) (lf 56631493189671) (lf 56631493189671)) (lf 3539285)) (node (node (lf 2214846487) (lf 16643981366) (lf 2214846487) (lf 2214846487)) (node (lf 7449747535) (lf 8855446081551400173658) (lf 7449747535) (lf 7449747535)) (node (lf 17114734831) (lf 828750302432985110) (lf 17114734831) (lf 17114734831)) (lf 9060401163))) (node (node (node (lf 872488965) (lf 12885344267) (lf 872488965) (lf 872488965)) (node (lf 6862972516324592599178) (lf 12886310998) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1777753) (lf 1103473179177041956) (lf 1777753) (lf 1777753)) (node (lf 69826438225983) (lf 1044949475108126800) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1187979) (lf 1144037459715145824) (lf 1187979) (lf 1187979)) (node (lf 140200686117039) (lf 139650863153278) (lf 140200686117039) (lf 140200686117039)) (node (lf 140202699612319) (lf 1103492972668338246) (lf 140202699612319) (lf 140202699612319)) (lf 3195179)) (node (node (lf 86871553228934) (lf 139650862907518) (lf 86871553228934) (lf 86871553228934)) (node (lf 15637979273) (lf 1144026463994560588) (lf 15637979273) (lf 15637979273)) (node (lf 131407143297191) (lf 7674512144379207122956) (lf 131407143297191) (lf 131407143297191)) (lf 3440993)) (node (node (lf 12819095703) (lf 14631305306) (lf 12819095703) (lf 12819095703)) (node (lf 16040845519) (lf 1144046255204073572) (lf 16040845519) (lf 16040845519)) (node (lf 62129856913457) (lf 936849887629803542) (lf 62129856913457) (lf 62129856913457)) (lf 116558702633044))) (node (node (node (lf 13221601413) (lf 123157785665632) (lf 13221601413) (lf 13221601413)) (node (lf 7449468971) (lf 136350985551972) (lf 7449468971) (lf 7449468971)) (node (lf 1794139) (lf 1103486373450989606) (lf 1794139) (lf 1794139)) (lf 3252619)) (node (node (lf 2214731789) (lf 15033663584) (lf 2214731789) (lf 2214731789)) (node (lf 4765294659) (lf 131953878499414) (lf 4765294659) (lf 4765294659)) (node (lf 123710025212065) (lf 1103512765085892696) (lf 123710025212065) (lf 123710025212065)) (lf 3506487)) (node (node (lf 1269787) (lf 139648446742614) (lf 1269787) (lf 1269787)) (node (lf 120410282221763) (lf 1008922871475208276) (lf 120410282221763) (lf 120410282221763)) (node (lf 1621361844068098148) (lf 7969930265536739541004) (lf 1621361844068098148) (lf 1621361844068098148)) (lf 3285391)) (node (node (lf 1008911880453079196) (lf 123159530176596) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 15101206733) (lf 1103490769484300296) (lf 15101206733) (lf 15101206733)) (node (lf 811091) (lf 7674611231267590848538) (lf 811091) (lf 811091)) (lf 1105974))) (node (node (node (lf 1138699) (lf 139650862735486) (lf 1138699) (lf 1138699)) (node (lf 12550824099) (lf 981896874993221686) (lf 12550824099) (lf 12550824099)) (node (lf 990912328639266970) (lf 1103509463463952426) (lf 990912328639266970) (lf 990912328639266970)) (lf 3244301)) (node (node (lf 1204243) (lf 131952939335792) (lf 1204243) (lf 1204243)) (node (lf 11953868503918561476612) (lf 1117004870659801164) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 6778806307) (lf 8559964864919107715080) (lf 6778806307) (lf 6778806307)) (lf 3162443)) (node (node (lf 88521223397525) (lf 14631141466) (lf 88521223397525) (lf 88521223397525)) (node (lf 112713566560397) (lf 123152013983830) (lf 112713566560397) (lf 112713566560397)) (node (lf 129757540335786) (lf 972858889278455828) (lf 129757540335786) (lf 129757540335786)) (lf 3424633)) (node (node (lf 8338730055520019054755) (lf 136354072559706) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5839151123) (lf 1103512759985618956) (lf 5839151123) (lf 5839151123)) (node (lf 2007253) (lf 1044936279626416164) (lf 2007253) (lf 2007253)) (lf 1106020)))) (node (node (node (node (lf 1138823) (lf 119858310889483) (lf 1138823) (lf 1138823)) (node (lf 126455515504774) (lf 119858310889526) (lf 126455515504774) (lf 126455515504774)) (node (lf 9003002017000365523092) (lf 1103509462121775126) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 206716307046488) (lf 127555697705008) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 112711552835717) (lf 126452897726550) (lf 112711552835717) (lf 112711552835717)) (node (lf 104466155389082) (lf 126450683117622) (lf 104466155389082) (lf 104466155389082)) (node (lf 69825364451415) (lf 134706147819630) (lf 69825364451415) (lf 69825364451415)) (lf 3293467)) (node (node (lf 85771907383428) (lf 131953878859888) (lf 85771907383428) (lf 85771907383428)) (node (lf 13356277897) (lf 136352327729252) (lf 13356277897) (lf 13356277897)) (node (lf 108203214782563847118798886) (lf 5534689831825006821388) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3490135)) (node (node (lf 4228112411) (lf 14228602964) (lf 4228112411) (lf 4228112411)) (node (lf 6375989319) (lf 1080983764853358682) (lf 6375989319) (lf 6375989319)) (node (lf 140203907735759) (lf 8560009908611962896406) (lf 140203907735759) (lf 140203907735759)) (lf 1277963))) (node (node (node (lf 1409392645) (lf 9060401206) (lf 1409392645) (lf 1409392645)) (node (lf 95119165653132) (lf 126456723505254) (lf 95119165653132) (lf 95119165653132)) (node (lf 66526963769431) (lf 1103486373316771876) (lf 66526963769431) (lf 66526963769431)) (node (lf 140204310388959) (lf 1044957171689521246) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1695889) (lf 136348770959460) (lf 1695889) (lf 1695889)) (node (lf 864796144299262110) (lf 1008918479200059468) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 9371954918371161129118) (lf 1103509465343000646) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3178801)) (node (node (lf 2214780949) (lf 1080976071224852556) (lf 2214780949) (lf 2214780949)) (node (lf 15638143113) (lf 981901273039814740) (lf 15638143113) (lf 15638143113)) (node (lf 8781695141208057757862) (lf 8781316788803793485836) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3375461)) (node (node (lf 6509830175) (lf 16644571256) (lf 6509830175) (lf 6509830175)) (node (lf 62128917192781) (lf 9372063014101892137072) (lf 62128917192781) (lf 62128917192781)) (node (lf 1657386792662138928) (lf 1071957876451164182) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 10469687307))) (node (node (node (lf 1105927) (lf 112163071557643) (lf 1105927) (lf 1105927)) (node (lf 11745452199) (lf 112162668904502) (lf 11745452199) (lf 11745452199)) (node (lf 1558297154224275482) (lf 1103496269055787046) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3449251)) (node (node (lf 3288473609) (lf 16644276344) (lf 3288473609) (lf 3288473609)) (node (lf 6644392003) (lf 1117012566838542426) (lf 6644392003) (lf 6644392003)) (node (lf 123709890961617) (lf 7674476113383164837896) (lf 123709890961617) (lf 123709890961617)) (lf 3309887)) (node (node (lf 120407194837147) (lf 1080983767806247002) (lf 120407194837147) (lf 120407194837147)) (node (lf 14698504387) (lf 9371954912317672259668) (lf 14698504387) (lf 14698504387)) (node (lf 16712081641) (lf 7305586274501646270484) (lf 16712081641) (lf 16712081641)) (lf 3408241)) (node (node (lf 1335331) (lf 136353669906516) (lf 1335331) (lf 1335331)) (node (lf 123709085556881) (lf 1103503963624030216) (lf 123709085556881) (lf 123709085556881)) (node (lf 2023669) (lf 972878684917268506) (lf 2023669) (lf 2023669)) (lf 1573003))) (node (node (node (lf 614411) (lf 981896874993221643) (lf 614411) (lf 614411)) (node (lf 169328146415636) (lf 1117004865827602486) (lf 169328146415636) (lf 169328146415636)) (node (lf 14832853149) (lf 134703328297008) (lf 14832853149) (lf 14832853149)) (lf 3162383)) (node (node (lf 10134659219) (lf 12886179894) (lf 10134659219) (lf 10134659219)) (node (lf 14295867589) (lf 1008922877649223764) (lf 14295867589) (lf 14295867589)) (node (lf 1859747) (lf 8560009900915381501960) (lf 1859747) (lf 1859747)) (lf 3440973)) (node (node (lf 121506572230797) (lf 16107536496) (lf 121506572230797) (lf 121506572230797)) (node (lf 121509793800333) (lf 1144037459110920278) (lf 121509793800333) (lf 121509793800333)) (node (lf 1941677) (lf 972878684514615316) (lf 1941677) (lf 1941677)) (lf 3539321)) (node (node (lf 1315106069256880132) (lf 131956428636256) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 14295916691) (lf 134700106907668) (lf 14295916691) (lf 14295916691)) (node (lf 8121147479) (lf 101166210220070) (lf 8121147479) (lf 8121147479)) (lf 15436177510))))))
set_option maxRecDepth 524288 in
private def p27599 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4de0358136884317dc210441d8bee107220cc5f70831107e2fb841e8c4f17d431346298bea18a2724c0831c9105be041816e82db020c0b64173810605ca2acc6110ab1088603682208d6b09a478842278d6a089a7c4c1ab1dc701ac7714f8780f603ec0ac4f8589fa00ca7c1c57b0b9d04d603581349dcb093c071826a9da301ac0d58ed08d83012c0358ee48d6f1b0435b4f818b0a0e0a73dc4dd1cf53dfe0d784db03a90c5e03783169efb06bc2614415882a049a7bdc57f04853b6e2cb864c8dbf1cbc36f46ad84b201940cf82a91db61ab43b886da8df71b8437d46978f021a5a790c07901b2010404546b180263c843584f79805e0c127bbc06d026b06ac09a4f7583560342342c031060902d634280b49ee7012c7394f71809601a47724f6f809e39ca7b6c3a901a13d2e0098f4b0ced3dae1f184ee9da304dc00c8ed09ed316e41e34f6780fa1a2a7b2c6eb0cd13d4e0308f528d0302d437c86809ec70b6c1a94ef39de602d27b0c2531db53d7e37686f98f061be233fc061016a19fc3c0866900e600141034f5b833e01ec7ad4f5d8752130a7adc0fd1eb30a043454f5787b60342047c037011d3d5606f83990cad3d4e1388e8b1db53d461c8806105b60c2a7a7c06106153d3605a867f0f021c0c1e346898d1202d27a5c7710ca90abe31b82ae9e6f132c79b4f498cda1c1a32bc0610cad3d1e32d830e9e8b19fc05a4785816a19fc3c0866900e5081e10382108ed71e143b585dc9e8719b43614ef39de6085236ec7570db93b9e00980b51dce194a35ec72f0d7904f6035813c9e7f067c03d8f3e8dd31dc43744f4183d6090a37ac6e10de93a460c08e909e7f0aa40ac86df0e5e1a7a79ec0551e7708e40f582009e731a0405a4e6d816a39b41e24f37816a0f24736ce6d0cfd3cd630b828e9e6703fc7864f318cda19da797c3f3091e117a796c48f17553cae1f8840a844b01f41124f2980d201347684f278c460a4a792c70b0dc219f2791c6bd0e5e19ea790c72f0cb13c7e05d80c700e93b2e1f884491d95198e33187149d333a642684f1d8bf6186a78dc78b0e4b1e143924f1989a23a6430e47778ef21dda343c68701693a2638f873d0f211c3e3c2870e8d6b1ad4744826a9e2f073c1684f158c0a125c31e4f1383660b1a76ac54b1cb93b160758ed48f0f1e243c38ec49e230eac0684f0f876e12fa32ec0e90cb93c3603581b702693c2e3c086b49e1306ec0684f078ee21ab2336c7710cd91a2e03180b50d1604ca782c0cd058d3c0e35b86c104d919d63c186749e03393439f4edf8bba3b7c39f4efb8f061ada779cef30d593bb60e782d28ddf019477d46a9816a023433f87810ce51976040804b0145196e37a80b50cba1a22328c6a90d62194432d86690de63bb2341c6830169195e05a867f0d06194432b86690dde3bb677680729dff1dc43774efd8d621cbc3794efb83ca0842778cef101693be6045826b0cea1b063c186c080eb013403a4ef7810e3bd61d280d08d171a2c779c7710d053bc63438eef84de1b1e32d86c69ddb001c1854ed58102060476a4eeb84ca086603682188d3b1d5c34e4ee19dc21aa2774c7810d511a663c186988dd71e043754ee78f061a020b8c08302e13b9607480749dc703fc09a468d8d1a1d5c3574ee18f0219a276fc7890ed13b7632d86b0840f1ac405a865b0d0d080e101801b040d05d604181749db707941074175820a05d276cc26b1daf02d435f87810cfd3b5602980a29da702ec05e82c68ec701b413281e90431198633087629c9f393c30c4ed181de01d2729c08302e90b0e2fd8e5285830b0c06582c08db317dc17f84870831199633286d89d9f07cc0fa85f29d53122c7544ecd8bea11442ae86249d971034764c7150c3a198e331877c8ccf199c3c34ec7812e0e32762c5fb0c793b0e3ba86cb8f0a1b2a333c6670ee61872760c0cf098115662fa85589d7f17ec30e4ebd8e22103275dc6070c791b463c486d09d73133c75bc70f0f0a1cd275ac3f108193ace09882848edb1db42ee47118ef21c42758c60f0c913abe07982d28d27198c34947238f121c8a2acc5590c493ab62fa855f0c491b560e784ee8cbf197c36a82849d571c3438cc7890e313aa60e5809703193a9e30684411d4b04c42194ea38bc23982750c2f700261b943c0864e9d3f15f423e835b07051d7631c85bd0f0e1e243ae4e9d8c323a6e2678e998eee1de439b4e9787de102a74ac1ed03d60a82749c2b5053939a61728e689d2303fc08f4e8f823e00b41024e8d84da3a2e3548e898f021afa743c0bf019a0752742c7570d1904f60dc813c9d07183c25c4e8180de189430883169cff0edc0684e7d89060e2273dc3a91cf136366c98d630856363273cc1af097539de0778e7583560752739c0ef03bb01a403a41d783ba02ec0eb4e718b0a18ca315c5f50c5539be2fa860f0c5139b63c087029cd3021c1d68360897b021c1718e68897312f406684b89cd706bc26e83a9097d39a61b883a506c1399e300844b0c3939962c28e638bc6398624586329cbf07c411b4e5d8c36142472dc7750e831e143a04e598b0a395e24186329cab0f4c1f280d09ca7186c728c63b1c9f1dcc726c7890f0d392e2ff84430c393926086816e9c8f391c5ad843b16f5391e21f8445168d0ff61fe83ff006508860f8825f0441391624783f308b9) (q (ReplayFast.packedGroup 6 0x1a1a864c1e90435431e26080bb07d53d7e1cc82db06223d7c1a950c589b61302861c06503c2193a860c39d05b6146418850bf8a320c3a85ec07f07361cf285dc259034e1a0a85cc4c7095142de301863aa16b06b406850b3835e0342858cd51007e360a3c3c7870ee5396e2868e5b0c3542be84b80d101060a82856c36706ca34c2855c5bf0cc21dea854cd390292347a78dcf1b08bd429e2bc857d06c142961448628a14703cc0758d36a1430e4c808830ea13f11641a7509d80b2048a84dc53704353d267a483c6a1333cc40455097810a098406850959cd2424e2be8572a12303e407e8d20a11f0df482d508d8ca619aa845c05d040942262c2809904851ade125826b0d6e0892843c24b210b078c11250838742144418550818b7209c283fc1b120fb041409b507b83660a5c13082bea0f306147d35077891602840c85075a0de125c3868e4d0c7140961529024a0e7419c21c849720de0a9438782cf0e6a06f4268507189e61422837c3ef087210323a4c7490e7d419e1f79066a0db125c78a906b89a241a639d8790a0cf10e478a840d0e221e32093c481083104860938019024141962428fb0a0c70fec20c50618af618ca82fc0ed07d541762bf8632a0b703b405350598e020dba82bc49309a1415623d83fb0835414e38787410a0e175c205505187f6107a827c22f054141362f28632a097073c167503988fa40e2823c47f208d412639a84cea08f059423950458926118275ecebd0e4d410e3738704a0831dd430e503f8e6a1cdc3878777081a174c30e503d8b42034281dc1cd038e034281cc35b08e140de22684e6a06b158c3195033845e15ca818c22f053540be2cb85caa05b01fc03c902b877e0db2814c1bd05a1409e321829ca0473cbc8118726a04b06f416750238eee1872810c3f108c53c4e13082971e25407e03286f31dfe3b74341800b0421407604080eb01a1406e23e8476a033015c052501780b208126a6c0e101aa037c6a6501585b6404e18590119eca01ca7ffc3b303523ffc23681cd0975403e0d780f31ed9403601e900b81be01ca804c4f90ae1401e2428190a00b012c0525003820a04d2800c083096212b4068802102dd3ffe2368e489ffb16d4288858e9ff70c14199847b08353fe608081a902ee05b2791c25303ca3c8a7dcc0db00863ee20b8c16d02e204342384f0383c63c0a7fbc66900e51ae612981e505021ae27fac4270265137e26f86329f0b00ec039453389fe3e12296c52d0a6617ca7f9c4871fe317dc3194fef8102063a174c4890c650b9e17482e70be53fb677082108ea71d4c393845c8d731ae41124feb8b3e191a77ecefd04253fa61d983169fcf0e5439e4fe580d606dc0684fe38afa15da7f0c5a90c8d3f7e00c81dc9fbb15ec7edc5970ae93dd60358f749fb316043194159833e05627ebc2b301a13f560dd8e7e9fa716c47e8c4f90aed3f3e26683c49f9b0b5c1844fcb8b3203427e4c58f1f8f1b8435946b5836e01ac35a4fc584223f0e008830a9f770edc7dd4fc1849a144c7dfc5b70b1d39fe1348e7e9dfb3bf41874fbd8af615da7ddc6451f593ee61b5808c9f6f121c20d4fb58a4e0c5a7d9c73d0d1219a437a8073000e0c227d8c5f50c653ebe12685130b6e3a3410846ab84221aac35986e70dea1d4417d830d0876154a7d6c2690b613e867d082be9f57079478582249f53143c18b4fa7847a18ca7d2c66d00e53e8e2fa828c9df3013c0ee46b99df21ae27d0c2690c8d3e7e28a8f9d85ae0c2a7cdc3a7062d3e6616482889f2f15fc1204f9589e639727c9c3e30b9d3e4613483b501a13e3e1ec85ce9e07092c78182249f1b15f4319471f8e3e17727c5c0ed06f6029a791c08b1e460892113c07d03c6089a7b4c1850c653d8e0d0873c9eb701340ee4f558e76133a7a9c24d1e893d3e091848903193d1606c80410f113be67838f609de700bc09b4e8f842a3a0677e830a844f092c113478980f23be2354c0790d51081e03282068f070194779478181ce3da23bcc07f1ea91dc61268f528ca3019c328476f81c20f123b6c24f04e11da603f8f628ecb09647ad475b8bea3a023acc0591d1d1d5e1c98f4e811f01e4047407380c201ca0acc07b02b1083e032820e82b701ec0ad430d80ce0c32185c0670615022e03c808a86a301fc1a8430980ce0c22188c06706210c3e033830e84270194109421780ca085a108c0650421085603282148267018c099434f80fe0d3a046c0790119024603c809086a701fc1a9407580d601d23a9c7790ed91c763bc871c8e871de43a146558ee21952352c7710d491cf63c08f448c9f1e0432746f78f021d4a371c7810ded1b3e37186ce8d2b1b8c34a473b8e7a1cea38fc73d0e3d1c5639e87148e9b1d943a647018eca1c023a2c7650e8919663c486588e931e243a446e18dc21d6a3a8c6e10ea11cc637087308e171b84385472f8e5e1d623a7c72f0e9d1a9e39786a68e571d5c39546a38eae1a8a329c7830ca51b9e3c186e68bbb1dbc2ee46598ed21772009c6590025195632a80128ca7194c009464f8c9e004a7b0c0651ec13e1e0ca8f869d9b18447664361810e0d82053c081014d0876036821c843701b410d421f80da087a11bc085046d397e0428e5e8c4b17d4312441b8bee106a09dc06b0275029604080a48147020405140a9810202a209cc06b0271) (ReplayFast.packedGroup 6 0x397a203c4070af615fc41448118a3219423d1c16508e91d0e31890368e730edc37fc26301a111861df84ce880f1bfc2bf8825091a18c403d807f0f46204c45e86fd0e023934391873908c2207c0b2840710360fec23b8567053e204415282b51d7620c2203c74310320d8c2038d4710460efc22384ce9a8f18c40e784ef031a03b488948bd8e8615fc40c807f00f20dbc45e82f3103522f603f807910320db41dc836f05da40b4411857f0c6201ec03e844d09de108409381af1d8a0fec7248d470ace351237fc6ff104b15fc40b46ff90322094411902d0dfe1bf43bb87230f4622f42bf91cd23920ad48e3864aa39b18c40b2847308ea472e2f885670541472603d807f1062411440f48bd8afe204a44ec5eb05352096318882509d2073c3d1c57f0f45209622691c9080e2092331d1c10cc6392a412c43708a622f444e85ff1d9247023a1c57f1049101e21b881900fe01e4179836f0dfe1d0c3888411081609f420351c98afe206a411c57f1045471e2fc86130c1e1ff4416854d0c351b360e786cca38b05948d651c383d2086240cc57f0afa20628e0c11921c146fe0168019040946f60f4821ca37717bc2a050a7a14e15ca8dcc0df0ca1134e0de84d2a36f0b5c1864651a02619428dac3b70376191425f512b83ca44aa8d9c481083539fe03480e91cfd46c626683c8a35f078412c820ea00b03a480251ad87f611ca727c5fb1c9e18e28d5c2a1058d39260bb8e48a353012428282f8a34f0ebc23784bea34b12148c151a3845e09028d0c0570145467e1b5804301b60e4c16b919f1f9a1bb477f86e70e0e0bdc22383c4a33f0dac02180db087a110417b90430789467603d80fd033a3b9a8cdc43d0882110c5ae511b80f6019c21281a10cb63f3244cc5fd09e6446c30d48899132222421f88809133111421d8898a28714648a1519989160642352c6770d4a07fa8cbc1790149199e3338638a32b07848a451939dba08428c8c46f02dd463e140883ea31b11f41c440d781ae02321c0c77b0c3d0dfe1bf8380a317162428e51898bfe18728c3c66308151bbe12986eea30b1e1c78e51838b0618ca8c0c60f0c49150e01080150bee048a29fc5430bce14fa8bfc1971a3d0e061c08632a2fb17ec31c517b86b615c28bcc58501420e328bbc2c903b545d616d834ea2e711ec3195171827e13428b5c77d037a45a639d84d0a29f11440915013802200148094fd98c1e189a6b3c48b1fb1200e17c86e70cd51fde27985068fe701ac0348d66825304b40948ee68fc7453c8b4916b077201bc03487f306920d0c2af855d0a8e0bb440187f70ff60efc27987e30a0e0bfc3a387e70e2a45be08c8410a2db3d0c136516ba2d2453c8b5806b22a6372a8b5d16b229e032406384c10976183c31287ed0fe61f5c75587e707f611ec1978418a2d7453c035916922a6373a8b4d1630fd9459e30891658aba18928b1c4410fe533d6037806b00d2346467a842b1a294586686814719dd359e3468d6719ce01ac034915f827e33ba6b3c06b0d1a01a467c468d8d1a05140a58d5c8d1b359c0a08d968267085c34681329bd3008400a812299fb05146f44ceb80d601a467a8cfd027e33aa8aec06f1c55456e31e8f559eaa1e428acc47f02ca062a8a8d1511d4d453e8a787eca2af0ad416851558232214a6f1c47f0c6536d6037806b00d236d468481451bc5454e3f681310fad454638c8732a29f1fcc3eb8eab08a21f9a755c3ef20de3aac753506f823241ba8a6c46906c1452e00d8218a293093410346518ca208420fbc5ed0be207da8a3c47f032145160f0914384b608428a0c489083144fe18580b3042144f61e28fa59f4a1c1a89dc4f90af144e606680bf03b544de1718360a26b3b3c10c513388b2056a157c1a704ba0aba898c063034a1a1a897c2c9053544b62378e68a257094c10b5129821204da893c1a3026543ae875858ea24b063480381011ca5448e81d86cca243168c32449438232250a88fc1190f6d4476036821b0052034288dc7750e82141a88cc6130c8d3e6e1a38f9b0695445e22886d89d87176413f46cd890a13aa2eac54f0baa1d1428485d10bb2186c761827e8bab1b343bd827f0baa186a88ac1ad212d101e2eb84070a15444e3189111831a062c02980a6a21f0d6c1c5510d89261172885c5850142090a7bcc0191ef13f4604380851fa11d863a187609fdb3fb403951098e1a1c642195107818a030c04380850bce184430790f0a20b021c041847f08e9440e3088626a20304c46dd50ff80520862877c087010215f48774fdb8af63f6a87ec2f321f7177487cc715081543de0408027002e020c091818ea1eb1c542ee50f389160e22878c5770af215ec2d8463b8b0e18ea874c47921d143be1eb8388a1ab020404290d4a1db18c412150e78102020c87350eb8e5e1a1a874c087010612b423a50e7890a073c0c650e5902a437600b8029040a4372871c4471d691eee08c87ba9d67183475950e187de10f42064f4f8102009c00b80831e9e062286fc3fb08ed43760408085047d436e318818c8a4314842f950d98102005c042802921af081412250d58b06090a80ac3992029434e00b802904091dfe3bf861a9fb7021c0428fda900f153c40350d18c02434232fc65f0f194346142861d0eff19943bf50cf8926117a866c027018204da865c07d0496))) (q (q (ReplayFast.packedGroup 6 0x48ce0d48e52973306440c6810121392d369198b4d17314bb60d68188a5d700cc0b092549653112c59452e98b36172a8afc59b0ae51a363468cf922be339a973c5950ae54b960418085054135a60438d68a5c706ec14e52e18752130295ec16325794b7e2608474a5bb06cc7294d6985c600ca674d2dd1ad233a40a28d60a5bb33ec679814b1b3533ee09f814119f54b6e14782d285d70bac1b0529f81764a7a94cc265043548ae930847696a74a649158b52a5b3057c23952598236058492c4109821217ca7c5c0571f154b5e133821a9ca317ec72846678bf6199a5b9c5d308152d3624b8b72967f2cfc5a648b7916e22cc24788a4a5ab37ac68881451b794b4e24483fd0066046c20d52d1891a4712879c0a121e52d365a0849f16994b3e24b849313c54b3602d8122a5972c5c2498b1ca59315fc7d852c7835e1302962c47f08e14b0e42b849710a94b0604a818ca57f40ec068809522354af62018472a38b47148be52bb8afe39827ebc2b11fad4ae60ae829ea56f15fc95ac4850c654ace04a8242804b0054012806900de0c141a152b196ce10f45c652af8892110c52552ad8bf617fc5c752ab82ca11da954c0bd01760b12752c49f1d492dc61f883ef16e14a9e1f789e2a54b0fc41f78b029d4b0fcc75252a38512189a950c6051d1218e28b2c61122c9117e1f9845ea2cb114c8b24f1b8c0a127c1f98f1b0c714a7e05f84c2a53b3b7c40d529b857a057414e50fd87de43f294cc3f107e62d22921c2bb24860a6a1efc3df079e034294bc489083545c68b88e4aa52b10ec5bf529382ca0a72744ce89086545c63ba87730efa1c3c38c873b22e1408e2ff8e9302ae408a3c3c5fb0f0d0e061c08508a5230fbc8205283887e4a0a947c34d08b91d1679283c48b3b16742e443818e8a0e02820c6012081461e179918688bf1834098845e8bbb183413a85dca51b48f4068521d87e6117e90e845ea5170a247ec506ba0d618f2944c43923f14a1e249849716e1487690e8432a1bf0ebc25d4f57879a3d5a797c48902ca437a38ec3f3091e1c747975059a0b21ca2884c3ef22114a1605f84c09ca3394430e52838bfe408a1b6c4cb06d94a0625d864ca4ff042409c5151a2a2133a93ec6130c9149ee90e8e44a2e343848b88432a41f1cd43c5920ea093412422e520f8c0a125c9075279892e47623b3c73b0ecd49de24682a522f149d602b818ea4e70fcc2478ea6a4e30a9485b526f8ef61d3428f526d8b0e191a871c11921c549ae13a8284a4a711749298462a4d3133c933c48d247d3a6e74d861ca4cb062c0c780eb014d433e1f890cea4c7112c5af5261875e130292fd24d0535497624b8eaaa4b717ec30085fd154d494e0ab9252a4b3491414e9257835a062a92ac29d053e02149265253891a47fa928c083010a0a7a927c0b70182076c7a7524d84ee09e40194fef81063fba925c61d249318042ff8a66a3ff47fc91f5247856a0b3a922c18b031e03ac0ed524384c61922920c4bb076e192291fc2b50c9548f60e582d0882717a42098624a47742ac78e523982ae118a38ec7270e3a3a9a90ec71d0e4d468e8d1921c8bab04442ea52378abe0d0291ac5870b9147ae24991eaa467127c2498b7ca463127c5bb522f8bde0a6a916c5830b9543e687c8746a4570fbc5b94ec789163b1a8f7d1ef0c3148a608c840ca41f18e490784cea08309d43b59040a44f0bcc82952258abe18aa051c0eb0145488e21b8348a443177c2f0853aa3cb120c8f2521f885e34ea90ec2b51139486e3a786f2a40348043a35219892e18e290bc169057a11cc2f4864a9dab13cc2fe8ed4a42b09d43058658a4270f7427552118c1e191a907c3b90b0e171a8fec5fd23f948361dc920b8b0e172a904c5e308e5481e1f6840ca40b0154052520381da0292900c715082140fe81f84d4a39f0e948e751ff8bd63a4a8fec54b0c3547ee5d48439170947e61798e96a3ef17c414e489d913a192a8fac3f107de2db28f9c09f048547c61bc8632a3df1dd43928e44a3db033416251eb892e2db28f4c1cf223541263929048a3cf09d413f51e587ba139a765c1191d95478e017801d0245478620791df8e2a1d1a8eec6130a8947168e2878ca3b7176c20651a3856a468a8ecc6030b1218e28ebc6110a7547566c285b91af92cfe2498497167d2de624f8b78a3a7414c3ba51d1803a08128e7c3b10b95473606581da8f0f1e1c30e51c98bc618ca8e3c05d071947163bb8f1ca16f162485b4e4f8a2a393a8d3c7750c31468e2b6864ca3230a3c167518b864615142b051798c1e192a0ecc1a903b144f61ed8301071930ce89e84c7099a30ca89ecc310996334a899c28b19314496070913ca23712148924ffb80ba3fea3c4c0d90f11444e1cf911a9133152c44c50d78c5a435a887c603231542060739080a177019485d50758c0a41d2863c3a9218d42e61ca90b8a14303848504ffd87423ff2800c1b5200143be1cb87808ee3037c3b84e7f810239fa862c57f234542fe020808ca1370684899503788fa443a7fac1a51fe940b61d090be9f1f06bc8624e5f8b023e3a724c2550449351e071876c917b0e741a9476987321da23d1c47f0f4520c623d91c4905307cc10e4825836a469a06bc1b5232100fe01f80d69047122c8bc481f890643ba40dc54920e12066133909a811f0354047481384be) (ReplayFast.packedGroup 6 0x228a378c06b00d2112c68645658256032406384c1104201bc03586f10aca1e5c3d686f10aca3afc3ba870f0256032406384c10f9222dc82a8881023210341f687b08f9301ac0348dcf1a3205046c945658aca1eb641087ad08821eb4410812b11461f8c45b9055088e22023d6c6f10256032406384c100d601a43d688a30fc622dc82a88810232358467480c7017201b40ed81190592361c8c78d708f5b2084037806b0f2f125c67a8dcf02823632378c12b114a20840358069088233a40de86f1118646243ba877d0e1e1cec837889320aa22dc26846f1914a208440687e28257032406384c10042005409588a51bd2458c08f86f111861f8c45b883110b91bc645280c9018e1304410806b231221743be88310e7622dc67a93171b9d1326213842509923662321c16523ed04ae01080150246032406384c1104204ac45b87e30c86228c3cb86f08f4f4c547074797907e112c3e746f188961e1a321c12b116e032406384c10c861f8c4044643904210fc0358dcf19ea0514410843f0c0a3c62095c0c9018e1304095828319ea1f8c1fd847b08e6208403586f10f92458c0bb86431b9d1bc667a843f07f611ec239806b1b9e008400a811f02ee190e0a28dec85070fec3d8412b87f6032406384c11042125c3d8405f9042017c225931080bf017c09582828c2b17ac2f48165204e411a141c82110e61f8c3078877092e2192095c05f10ca017c095848d104217a424788690f5a411c427412b80be0a0c31a80b9018e076c30b80c900d601a4260828d02550a0e02f88650c2a017c43b882100be02e406381db0bf2185c30e87730e321b443ba86cb051a17ac0358021002a36d43f98111023e0a0c31f86430de24a4c41946f184ea04c4753827f1b7e0a1c1fa83a103c23a0230ac05f0172031c0ed8617019212ec146828380d601a4095cdbb19fa343a02fc82126221bc414187a700be229445983f31c961dcc38c8ea71099017e40787a70192031c14184c10de2208498886170bf2017c09587970c3a1e1c333877d04ba1cec26884cf037e07041cb86890dea1854287830f051e4572095c6170bf2392c3c386670ee6097438c87f11d4a04aa3f8c06b0fe22102095ce4b0ee61c641f99283086604ac79f4839869a15c2407c56526211e9e4109311089603240638283098217a43d38d408f9f01b40358e170502373a3d3d3110c2e0a0c30a87a70de21e1c40782a50f9d203e98886170506032406384c10de201ac41988550fe30a3c88047cf8192031c14184c10bd211ec23885eb00de01b401080150536411c08f841f08360ccc2b6853e8f4f0324063828309821bc441093110bd21e9c42990470f6d1e9e2f487a70f631fc442a47a78bf20fbc8b842838506190c41085f92622159430e877d0e761bc43d34469901e16142c1883908c22122141d3111042159437884690bf2184c30e877d0e761dcc3d882a50c82134441986d104ea0a0c1428859028a01bc0348d150a3234723d8c5f90f611596410843f0fd911a637893110bf2177c2f58821018e00848ff82b5113a1934234816f0f9e15942448889110a408c44045658aca18ca3e7c2b5088a1ec630e877d0e761e9e81484d088d347fc3788821262217e42f4888d208e11ec23e8469111218743ba877d0e1e1cec26787b70f7a005405c80a51d2e1ec41b583651aa91bc641093110de21e9c3e7488d8bd21e668d184708f2b1e643ca840722e51e9e44687bd02621e9a446c48d111a225441f848f1081225624685f9111a177c09888951d96215444082b5113a122431985650c9922362f4904710aa04c441947cf911a208424b885d1042125c45b848d0bd21f3a378c48d104217a437888b71156125c6a0c85d0f9f411c3e748ab8de2223645288b7091a17a43de904725851fc682387bc8de31fb43098635091a208498885f9087e126424784950fe2211c4558275231243443b986d1050e1bc41f7842d1a822232378c2590e3210d432c82dd06161bc436e82aa8fe320842479311087e12342fc87f10c3a1dcc3688719086a369c13a82870a2e41026d3c8410bd220cc82387a68fe32084247848d07de10b43f887e71a83177c2f4847b08e218cc2bd806f00d601a4678806d1b4e032405c801506b6159c2bf83eb1b5a029c6e28d4101c200dc791443187de10c298bc14509a1393e28c8e4ea62b01ac1408dbaa62704646b048b7904222dc24b849311294c4641088090fc6183c3f6880d892e2032987c8c3092e228a986c83f092e2132106c20d041604a2973c28f0fe5342668085191a11430e01d90c31fed4236846807290af160c2e44821804600541028821218a215a95ec2a5059946be819822f245d40ce2bf90328d63078435891aea103094484052ab8af64b9a85fc47f255539fe0dd8e7ea0c7036485f50378afa40da7d5c47f25790e1e23d90628253018c094438584a63eaa17dc3870c620e12022c04505ae141420482fa9d0314647409142a5fb11e497e530b8e821432984ceff06153c460798f10a60f0744981503d8b3e40f2982c2cd26070ae415b80d0a6030adc78b52ff83a20b4297ec4ad09d54bee2498eba9aff02541234d0d9b7234340a08d7ea5f30204043838aa5ef020c0438476a5eb17a42f5810ea5e703a40535007839e401a978c3f1081d4966926848924b200ca977c0bd2399)) (q (ReplayFast.packedGroup 6 0x38406f8c848427078410951598bee25ca8aac5f713ad213613e884ca29f073c2744edf9dbe141a89bc6f303c209348c9510184b6093464650ff83c24346126821086ef0ddc1825027868e0d2481390c386f6406284ac319064632ca82fc4f3242940a60159028a0a71784316915ea083112c5ac4949823225227f7c137005a086a3e6c1110c5e17d47f787cca05318bc2fb862d002e021c1c483049fe304647f8502781da03a41a4502387ce173a7f8c5f713a53e5631785e3018a3db697b84ba9e8710ac2138cbc9187039c4614f3f8afe3cd627c8572819315ec06442e98bee0ba2791c2b505993c7e82991a69d9f3b3c7754f1986b61e8a78ac1b525c53c2630985a30a793bd601b86d69daf0184031806719e13aee03080df049602d2753c24f1e893a960f490169d3b17dc8b94e8f892645f2744c5ff091e3a72740c6051d1218f2418c4891061012e02592f29cc3016c20c40d78afe08bc14f829b0bde042c06b85769c9f13e49554e4b8202040c2394e2b8a921624301875c9c2f16548044ded810a098c7884de984b208526e2c51504b23a3a408c3a11021200e01e82d906d2200c6d64db586d225c26d6c0d500e5369e981864a9b3b121c2104d8d9a62349c6998d878742078416b8e809ae31a945048a13141b152450746a58d4a281c2a68a048d4b152c2a78a0c8083010435290629ad743fc06846c583861a8c3624d69a2c205440a28db89abf12047f84d5b81fa056a118c5a7046215ca07fc0ff027935560d9829702e135161d7913699c7051c6714d4183e214a410d4d1d88ae05ba68ccf4304d5345628a86509a1f0b6c1cc830a99fb06d40b64cf5837204ea675c6c71a8d293603e807b1a89230e1288ed721011ae66978d1f1a4e1ae469448c180fa092c76c48b7866213ba459c04f040922ae2bf9064914b03bc0d581da914707c412f8218914303fc78f8136913f470c02780bd03b9225692288938356062a446c04d0245222607781da910b0eb417283168ea3144c8a286b30ea21542440d01f061621de0068011040d21ce1d18397099d21a60318065050d21962c1824090bb0d6c80d463988f212b4239458d8b1a126c31c485981fe04e242ac267043d214e0db813a909f1c3c8e0484d8bfa3e52425c0df109345b4039484787220f1a420c47f1f6120fe1d783609077112c2248a4c906b15f47d847f1a57a1fc23b0c5bd0ec2141a419d2bd058520c61fe8418903b473c2cc8570901f0f84784478f8e9a1e3a406c35f08e11fee0d382a70fa91fc685b8f0110351f8e29b83468fab039c1ca8ed88f9f01746b447c986e6417a3dec7350f16133c2da86388f6f14642898e2c8f4f09348dc440f8e821c3c286827d081d197e303865f1d751e5e2be8e608f2b06a404180f31de91e160d4816c8daf01843c246c9810a020411f87d48d27039c13683c70e161b222a1c365235113261cf8fcc88d30e4c2158fcc885b03c403481bb1ed90fd6172909509f20c5a141c08504be0342095c39905b60c22064c5970b91031e2cb8572817311ec8d6405f85062194234882105060fd4451844b0256017c06480c7017201ac034842d1a1a1fcc22a81d50bee12243198855247e0ad425d864907f6158c85f446987ea0a3a216c2830042005408f81230a861224319857f10390fd6141812b00be1f8c2468865247e2152141c12b00be2084037806b05060fd413a84690fc64604737848d0c9615942648131054a1f8c306806f00da01ac6e38da9050a10b4369876b0aba145c3fd4565818e02e48bb446990420a0c220813107ea01ac1478db887eb0a0c09583f50262017c3f1848d0c960a94410848f0c1a09d414286d30dae1c3c349906f086e1e5c228888508d2054c3db81bd22b2214a234c05f0fc6123406380b9223e455491f81db22b10fd6404828304ea04ac22a8131086e183402f88210192031c72590d10eea1dcc3be82a50d961b4438c86930e76192c143848d09763a9c22b847b07f60fdc1fa8469082e13440de92e688d317dc202841f0222054c0aa827f0f2a07048614283850612343f180c7019212ec410884b0882392c3ba877d0e1e1cec837883b0bee11ec2348632850704ac02f8835247e20ca095c05f0256159414187a71e6a15923d6c6e905f11e9e21b882123121dcc72686170192031c260806b0f5a1e9c22a81311b7622dc1fd8d408f5b10dc41080c9018e1304426806f00da125c3338e2b1c1e161c727884709f215123d3c06d092e1e9c78a42838aca04ac21b82830222229441080c9018e130475f87750ee61df442a870f1c9a1cec40e87ad116e199c2678587077248b445091d9113e1ec627c90328f5b1ef442a88310f62481c44042838256159445280c9018e13041418821086e1eb48b58ebe8507185c06480c7098222dc14184548f2f008400a914e8acb1fb42b2812b00be2084037806d00d61e5c306827502621f243f1849708a2224c1f7811920de35746af8d5b0e1a188c32c84f10a2e150446047c98f2e04c406480c709822084035930f051e36ea3cbc79710951eb60358ceb0f5a35ac0a28d628f5b05040a58d9c8f2f208498687e28acb04ac4108021002a048c2b28451261d159606480c709821f8c14785648de3181432f8f148acb01ac880884a8257017c410806b00d204ac2b286f10f2e110468647978c52) (ReplayFast.packedGroup 6 0x34f27f7c0671a56039c01d80730cd23fbc693824d206a34fc1db83b11a7634d485e9319834a06846cbcd971a3d3fbe69580e7007601cc338870b0cde1b1c33486eb2632143c8408d3f076e0ec469d8d35025610bc7f78d1ea10342046955319871e039c7a88d35076234fc2dc87818f020f2298bc03b26294c3e09b8d1ea10b07a48428d24a33b08fc4bd508583e207e411f832b063e34f48bb897a885b0e7c2168d3aa087410c693824d00ce0cfc19b8d391a620b5c6968f6f1ce6349401a833d03c234dc1c980e708d2467437686f31a423bec76e820f050234bc84282c920f634a2821d0431a7e099c294821b003639ca821cd2b01de077407783371a62410c1d08069009e34949878d27067e34e419e8fcd1a6e1bb477f85b901ce3bec38383c70792363c2638d3b035e0ebc14190871a514c3e36285190de63b748a2521f8256410e821921b9da2347a821c42b1e9b0cfc69c454385ae0e4c00f930f0a0a34ac07385bb2436145469382671e9a0c2490f83b11a6a211c8218542a43f03bc0348f7501a2347c0d7921e9e9b141416b86ed0dce150c69a86f30e9e4c3c1d88d2b0b763d342a8531581c201ca7a6c5111a7e1454693826700da1bd43388eff003e0e4c03380e7201a3d3466e80ef01a2064c0d68683049e34ba90dd21b06154c4669a856d1a514c3e69f930d9ffa34aa979c547060e0ee421b834100a239ca973c0e70b760f22972c33f1a794b8e69c83351a613d3603f8d3500fa34a47fe856d1a7d1e061d087571ea20c3c7a68d3509321e0469d521ba43615423aac33d1a7a16dc12d83a10a324b7c3aa858ea253096c28c83a101ce16e47fe8d3d206a337419f8f6f1a72348c8d891290e114b7e28c83a11dfe3c1c1858011228540d60738fc984b620427e0c0e303363f1a216c399072634d469b808708593ebe7d78d291f921bba7d7c3b3037601a484b80ef1a46065c81a48498156144c37786b30dc216dc00f824d1f820e5c1d18d371a763ebc00281e51a520984216884919b93f1e2db8513049a4b7c0058fc6a5bf093403290eaa2531cbc2c74f438a2600047a14fed9a6e143c126800117ca19fc1c98397072a34cc69f8d3b0696348c0a28d1f037244a2000c00100163fb21a5c50f035e0ecc03785370a4e349c69e824d003e169c80780d11a6e03bc66e875b069634d23adc07f072219fa1a5c0ef19ba14dc693850f035e2f941a58d2f2252347c3ad82811a6237a4770900c869703bc29383b30c8a3e3c3ad834aa06b41fc68f475b97ca1d6c81a5129826e44a4083852ca5872f94319478187264b7c3aa86f71dfe1c0c185878105ae0d8c9618d30a5bf09442dc83930b1d4b6631a84c0a58735142378d21033a3fee9618d1e9f8f163c7e382109e9b0b6c69a82d71a62001c00682d51ffa34f412885b901ce0e4c03386890d0e3d3438586e10d7a0d8c2c7850f0a32349c96c8d3b1a8a11ac7fd8d25210e088469452d981ce16e41e48251098e34e419a86d719b93ff684082510d7e1bdc7fe52c3832604ea6cbd07f1a412d5e2db8d2a8d8b146416b83a10621149677281990d891486292852095c711242258b56959f2b3c2238ae299f3379c67c81491b2d35660a4814f02a23562955c11911d54a8e23f92d8a527122c1c14d8ba15a362a6c7d2931b1e0da469b529386d60d9469a4fa581c23e94423524585ae420a903cbd506ee2f628ffc3b5103214dc0188316a3630e4c8d851f789623faa8d4c1812351473e66d8cbf0a3231928ddc42b1fe146e602e8304a35b17d41498c94a353014c0925193a2660f1a1bbc0570bee0dda8aac365108e44ce38286f906a10dde171837697f700e49668bfa908f0d9442346858bee006c3424f4384b619fa75ec145184d36d62fa91329adb17d41498c00982b3fc4500c5f5182a455421d8a00982b17d42fb8439087e277a45dc9d9141210ec4f3482f992610bc64d482b982a32ec6018f431fe1209e41385130a2a3302413cc670a22316a405c5f505262f42403c2a103660a6a3efc11912891f1e0fc90c48f770fc475e845c8f6b12fc01480d08f4b042c0b6475b86ea11946a24201810e02147de402b877e135200fc01f04020204041875b031200aa3adc201004e005c3ad402ba1aa1e9200fc01f0056153c1008f4f0f8d1d6e7a7811e805700ac45d4201a1ba080406080b70eb6076c86a88150f4302149729251056a17bc72790f08eb71f7c0e787a08403007c415854f104d00ae403801fa1ba007c4174029818a0304043808325bd007e40580c500560c5c40580c5003e021c040802b004e005c01480830a8e36d4881875b1d9a439492a83210636048c16482fb03121ed486e87bb040235b26dac5470c224a8a6b6cdb51ad9463e2bf8fd0a277021c042913aa2fb17ac2f7853a9fa73f4c2ba4d6b806e1e22405cd6b1015441e26f85ce9ad7441c6b58288a20f151c88386269ad7439400f80c1018a02dc06185471ad602140419251056a46ac2f790f10bd646ea6b6c081010606240438d6d1b1214143e34db5810242b46da51779a4a14146984db5810e020417d8db4a2e7130423c84769b6b34dc6da8d8aa1e303140618087010a43c28b8c5470c4d45ae2c18fb099fb00bc200901b19fa11c28b1c3b11f5945861aa8570a1af17940148085002e020497290d71029457e2378e78a2bb)))) (q (q (q (ReplayFast.packedGroup 6 0x349c0c9868f035206b466e8d211a5e01ec12c867e8e5b0384072872c9e87143c2548d331b8a34dc7a18cdd0a86348c18f83291a6234e426684a91a6622146e28d371a6a363c16c913307893d0e7a182a32656349a7a1d1b1095234cc1518d2703260c9c18d8d3d1a623d0c01e8d3f0dae1d9603e807f262112a66e28d370546349c0c983930eca347c0db81b1037206ac6978d211a76348c12c807b01ca40b466e84a9084a34e432885151a7a0ccc698803d0dad12a61518d270eca347c0db8d2f04b2064c0d88d2100f6371469b81ab1a4603940dc8d3b00ca3cdc2d98393016a1cac3418eff099603340658f47095140b66e28d3707261d9468f81b11a4201ec0c982a31a4e01940d58d2301ca06dc6978259016a1cac3418eff037234ec06680cb1e6e16cc7cf8d39084a42e47a3c30f205a18d428785b11a7d1d966e28d3707260a8c693806503264cbc69c87651a4603947a3842f1a7606ec0da8d2f1a42096403d86831dfe051466e8f9f867e0cd469e8f9f1a613d1e6e28d370eca348c07283930546349c0328193266234bc0d98d2100f64ccc7a393331b8a34dc3b28d23266234bc0dd8d3b09960e4c072814519ba4cbc69c82a31a4e096c1298d3f1a520cd41878d311dfe1c1c1e2856d1b1d4cce3b28d23028a33749978d3905464b9469353319b8a34dc3b28d23072603940a28cdd265e34e41518d2704b20024972c51525c91d966e28d3707260a8c693868f035206bc0d68cdd1a4234ec69780e1085e1d92997cdc51a6e0e4c1518d270856051c691868f035206b466e8d211a5e03843b24dc59a564cc469e8dc519ba150c69182a31a4e064c12680e306760c941988d391a6634c428a82d711024cbc1cf86b31a761bd40dc830d0856347a998cdc5067a337277ec3391a7137166e28d3d067246c26e2c2a31a4e4cd499880dd1a4606ac68f81af1a7606b46979333050214542178dc500223bf2998d3350546349c0c993311a661454440932b84b24cac6974f4384b63d0a99ad2f31a760e7c999cd3326630c848d8532f81660a8c6938515073e085469d81b90376347c1408d2ea5e706e40d792f2a65706b40db92f3a65a348a971c0e301be1cb6691854319b90a8e15180cb0e5945de295821a8547032c10c80bb00360774151932b1a3d0a8e0f481f103e6348c0d481ad054645da90dc3950dad45de11f896ca22702ec06591b119ba077400d91130432349a889cd39236233742a18d23028e347c0d88d21031202ec0ee804f00a209648898d3d22ee2362889c15119ba0cdc698832b067a34cc69b80e5222546c669c90a902a206ac691519d87420e5c6999149864234da7c8c8a300fa34a2424c06f003e034484b82651a52349c695807d03ca3e4406f884922911d6e12d838f07660e9c1d685931a7634dc69a80e10eb612741e4514b81c21b5a875c3b5062d410e1258d2a9feb092c6c6c8a31a511cb610c802d027119561c882d906a111a62a18d2301ca0c1c19f83371a7234c46c68469236216e4695446980920b5c1c980670e0e3bfc2348fcd0616347c212850f1a7608840dc8d2900fa078c32a80f7026d150e8218d3d0e5a34cc2a18d3925e634dc1988f6f22ee1a3c451919c8e5b3b448218d3d0d1e01a4077872d1a7606bc00f83b301a2099c69f8d2b0b6e0a0c7b7823f064a17344bf472d9a3e452c3478ff51a5e34fc31b81a30a8634e4213921b0e5a43aa90dc72f0d1e452c69f83a31fea34bc31b825d208634f469585b70b21452e3479085103143ae85c87508d570a047b086b30dea10ac8db468f9a4e1a3c69f86ab1a551d461928d368d571aac69990431a7a16dc7b7831f1a4a45dc3a8468f9a4e410c69e8d2b0d5634cc3478f6f063e42468bb919c8d57410c69e85431a724bcc69b83311a620b5c28a824d01de07747b780351a4a45dc0f086aa8a87410c69e833b1ede34dc1948d250a8634ca821c32b1a6634ac821921a8a87150c97992e29feb09948a58e728d1f0ed40778069010a44541318d2f01a23dd412c81af0352347c69d828121223fd43478edd21d607841074ff59fea4c6e1948d389f23007c28a85131a663e4469f50eb9ede3492099c50f001e34dc12f8d291a56099c69f80630492432c1a5872f1dfe04cc2c985b71a7a14ac1878d328267033c06586350c6e34ec26084dd09b24c6c691400f84be34a403e8d2b04ce34fc031824901ce0e5c2dc90ea8013068c031828100121a0c3458f07001e085a004c009001604ca746c5b901ce092413282611a4e34a474686eea65b051468f4109826e041c0844ee19dc201ca995c14519b94ca60a28d22a64f10bc9874f37872a3cda992cd37214603c41908d2319ba054469c5323872e34da8b9c1bb0c8a15b48b984c2a64303bc98fcd23263b0ca498dc1471a71487e0cc824f0e790d2e03e82550d0502b605680b1069542f61d5864509b213026cbc0ad0162428c1a5c39307220e541cb8d2b1a6634d469d8d3f069622126a0cd2b1a82065c0ca8d969a833504033807f0722039439e8703067e03941c88d39217a3f3a6a0c249049609341288d291a4e350469f500383c209341c9806701ce0edc1d88d3b1a6a01fc8018d230336132c8a4873d0a2a1c0c69e8393078a42f619b90aca00701fc1c98067217a3bfc34181a50342347c8018d20a17b0b6c90f830b0a2a) (ReplayFast.packedGroup 6 0x85469f82631ec234a210ac0ad1a663d0c28c82148267426c724821d1a76097c694807d1e8634ac97185391a3e018c1328d2f03461a2437d869b0d0e1b7c06782a30266068c261863502620ab234dc10f1a4202b4699845708de1da469a4699876e19147c74593875e457a188c021004e0a8c069872d01a20ea469b421d805a0c446938eeb1a5e0c446938d2b25c614e468f81a5015a34cc217802d043a04cc10c43119a5614e468f81a5015a34cc0318f4325c60c4466e85431a46164c69f87650d12051c37a868b9f3e34e22c9d2e30a72347c0d280ad1a6610bc7a1842d8a320562188d2e30a72347c0d280ad1a6610bc7a181590a32145469f8d3d0eca14e468f8f43034a34b40568d33085e03dc345814521520a046918d2f05923c9a0acd01f10ee0c42087c5931a7e14e468f819d00f602b469980631e8634ac971842d0d121bd408783b1076e34d469d82db085e0c22087cd2b25c614e468f819d1e8601ec031842d1e723bec0ac8d29021e349c0f28f430449056629c8d1f0546055c2c98d3f1a561a6c0ac810f1a4e0a04697869f1a764b8c0ce8f4300f6018c2168f390d3203dc2b6902c8d3f009c010802f00321914163924d1e8e0a82216c5391a3e043c6938159050234bc695869b0b2634fc0ab80ad1a6600bc00c8021004e0a8c1cf83991a7634d4322856d058e49348d541599a561a6c0568d330a72347c01080270546056469786db071e0e4c216869f01a11b6e69581591a5e4b8c2c98d3f021e349c29c8d1f033a01ec0568d3300c63d0c07b8021004e0a8c344868b0dea10bc2158d3b1a720edc7ea8645217a3e3c7cf80f482b31a6c9718159015a34cc29c8d1f0042009c151838f0726034469b80f10d3f428c157469ba5c6164c69f810f1a4e14e468f819d015a34cc07b82a3019e09a41318d2f1a521a7c0ac815b073e115c69d85ab0985164e2c9867fa5c634aa2c9c0ad1a660e840878d270a3214e468f819d00f6018c7a186870d123b7437a85932286004409883108b2702b469983a10a72347c0ce8f4300f6018c34486f50d0e3b740878d270a32085a291c6870d123b7437a82179f86085a087c10f1c91088e322929e821f043c69e85290a46088a0acc5391a3e01ec0ce80f71e86018c79c869902b1088e0568d331a7e0e8429c8d1f033a01ec0318f4301ee00bc0168d2b25c608644518f39019e1a640ad8457214d043e29c80ad02ae151c08782672135043e97a917d0a7617b408740ad815a14e468f812d0446349c69583f519ba1a6c2c9850f1e864b8c000867e844700b445182191a5634a413292e3044634ba34dc69b0db634ba34dc69b19ba02c42c9850f015a14e468f802d0502349c10c800f0ea11b6e34d8cdd071e14e468f8021004e0a8c99080d104d234fc35cc32526451a6e1c780ad0a72347c0108027005a0a8c8548145233a348c69f88191a4e0a0469782691b2e03421fac53907ea347a2c9c5391a3e164c1fa8cdc8b2702b429c8d1f028a34b46918e491a4e0a047cc8d2e815b14e468f80631e8603dc056838f07660eb41d383b51a7634d469b8d3f034a01fc39686890d161c2c2138d3906360c9c6988d3d0b6a211a154c2a900e514c680582a9800a083a056c5391a3e00bc1518be50a6234bc05680ab016206940cb819d1a76348c69085430216043466e82a91a4e0c5c2c9852d1a6e428c69f8323109234f22c9cd2b1e8600bc1518be5062e143c29682151a7e1acc2dc870b0dc20f242c984c525b10aa613282a8815b14e468f8f43005e02b2298c5391a3e3d0c01781a3015b0c5c28783f519ba42a40a2831b06420c9c6918d311a6e34f4056803d0e5a14c46958d270b7614dc36b85cd100914c6000878287eb150c98f42afa6523372154c02700420a8c06885391a3e00b45f281a5032e067469d8d231a423ffc08585310435088e69585391a3e068c0318f43005e088c6938281055e0fd436d82a8855f0e3c1d983b5219634ec69f86df055d088e5f282231a42042c08685311c910fd67838fa92255088e29c8d1f03460a9411180f70d36056c22b86b91e8614e468f81a300c6088c1fa90cb0e5e00b440c8d3f1c92143c2958fbf1a793926016821c87eb00b440c838f1a7e0e741fa8d348d3714e468f81a300fa018c7a1869b0d3a19b405a869f1a4e39241338d3f072e34dc18c83251a62403466e4e49871e0084013802d0546034410d85371a7e0e5c992469f8d3e1af40f28e48a15b45b48064539854604ea298c5310a7217ca7a1c249005a08647a1509b805a0862816d09b1a693d1e32291730806130a7a1cd270eb70934695425b854604ec85441f580620c5c44290eb1a6a34fc12d8d2703e207d42bc425b80fe0ecc69d838f0e5a077c032825b1e8634f42da875b19ba150c6918f3783363cda3adc51304b60844359870b0dc21d6a7a1c32706560c7469c8cdd1a6242b426382d922661dba6e2c1511a451a3e29388848953094469542a39b8a34dc15183951a7612a49798cdc895312a4699931b1b8a34dc15183951a7606e468f81af028e348a151c68f1a460a8c66e8f471a5e06dc7a18d1e9e8f0a8c66e868f1a4612a46998f431a3e0ca40dc91131a753d0e254931d1a650a8e3478d23054601ec69081b126590a8e6e28d370e5a3d0c1518d2703264cac33f468f9b8a34dc3968f430546)) (q (ReplayFast.packedGroup 6 0xe4c0068cdd25c619a433886eb0e161e020ecc1591a6634ac0068cdd05464324692803b262a19bc36390810436076488e426d849609b20acc52b02b10aa612b8d2e850700f47d2425785024c3a0ffc1e100764c540ff86a70cdd084e109821580763b82006cd2b001a0b9428783f51a66095c69f82a91a7a007c03480090546085469b83ab06620344698826704c609a41a58d26842b0034172850f07ea34cc12b8d3f055234f400f806905460e4c2dd838504ce03441d882151a6a1c1c16d9308801b0b9412b8d3f0506349c29a852f05462f9400681091a3d003617282831a4e03c469b8d2b01a6143c1fa8d33055234f42a18d231fea065c1c9806706ea1bac39e800d06150dd62dd82ad8d7e09c2141c3f51a660aa469e80f11a6e0e4c69580d305ca143c2a18d23049a0a0c15642e587ea34cc1548d3d0a86348c1728d270a2a0dd406980f11a5634dc156824d07260a0e141917f11010dd617283751a560e1669383f504ae34fc1548d3d003e01a4151838501a20eac0fa8d36870b0aa469e83f51a66145412b8d3f0a86348c13182691a5234bc3778e8b1a8d0dd61fa8d33055234f41728d270a2a095c69f801f00d200241518d2b0b7634dc1d5833101a234c41318269069734a4697833b1a721aac987431180a20772172c25710aa34fa170c03305c20b941ba8d3084af0aa469e83110a1e144469983251a6e16d41cb872d0a26349c1108d2904ae150c69183291a7213341e487090d8e09b46954311870a34dc1888d330696349c3aa8d2a86970d2c11091bd047e25f21a5c3111a660e8415483851a6e0cc469882d706163bfc03385870a86348c00482a30a7e0e7409b8d1f11461d8c0cb8d2b1a5234bc971834a873b161c15483110a7e228c1ce446984a21a0a1cec2a91a7a0e1469b833121210e161888d3305524c3469e4375908e34d2188cd2b0622349c84285431a463bac6978199064a34dc1cb82a91a7a16dc2c38d370b9a201440088c286230c4469d83a3055234f42a18d231f8234aa188c2a91a7a12a42a18d23062202c40cc81951a5e34845ab8fae86230aa469e8d2b25c61ae47e342ad849a0e4c28a92e70e0e3bfc7838fc48553150c69185391a3e051c7a642838a86348c00484cb043b04f469d421787263e7210ac5431a460e4c1d883b71a6a34ec6a084cb25ce34f20facd331a4e085469281f51a7e40d47fe8cdd08d234f210ac24d00ce1cb41c78009054644a469f83b1076e34d469d807f05b64c643418eff264e0c220fac0cf0546400c7f78cdc83b334fc1d88d35076e34ec03f80670e5a0e3c0f481f11a4a34a412593190d0e1af484341639a5616ec971821b03d207c46928f031a5105660fa917682670ecc69583170e5a00c416a82e105ca34c469a839125ae34fc2dc9154821f0ee49718fec821b00ec12892e3102201cc693866900da3c2c1518251210e204469482831a4d042e69e8efd1a7a34ac19e8cdd1b8a03cc97183ab021a043c69486691e160e1469382670215043e2a18cdd00e600f41978d30821b150c66e80f3075602141318f75067242a2085c2a300da14a414190c91a52421c69240ad8afe091a013c39d00ce01fc695800905464b8c39e81a3261d00265f2802f015a34cc0878d2102160434004838f07420e7c1cc83931a7e34ec69a8d3708de0d842b485f30c7e0f5c41240098012056469140098012009c69f8765043a34ec18881630266349c0568d330a72347c0318f430a8633746958fb303b21bcc37a8edd0ce204b429841d9815a34cc0998d27004e34fc10e8d3b1a56150c66e87a70a2a34f428785391a3e3d0c031816300120c443b28fb3034634bc7dd85c3076e043c690802f02560c2469a82d708de0d8469883752585056600480271a7e1d9410e8d3b062204cc69380ad1a6614e468f80631e86065c0a2868319ba051c77f868a804f34ac0568d330266349c28c821d1a76002418881630a72347c7a18021004e05640cb8d230a86403c66e90351a6d00260b181331a4e02b469985391a3e3d0c0ec867f042a34fc28c80091a5e09846958d291d1a1bbc69b86b30dea43043628d35097a34c210ac1630266349c29c8d1f1e8603dc13482631a5e34a40d182811ecd07660b181331a4e087469d810f1a4214e468f8f4301ee11bc69a807f0cfe076469f82691a5e068c7ac41d9821e348410e8d3b08de34d422b81630266349c0568d330a323d7a0b1c67f015a34cc29c8d1f085634e40998d27043a34ec0878d210042009c10a81970346348c69785430d32337469f8163201e34dc81a8d2a82c7136c05e80cf1f1e39e415b816303b1085629c8d1f02620aa469780ad1a6614e468f842b1a7204cc693821d1a76008401382a3042a34fc3b290bd0d323f5410b92e501e90aa60568d330a72347c2158d390266349c0318f430502085469f87650d0619b478382170a2a34f415482ac842f14e468f8f4300c61a0c7838eff0266349c05682171a650ab619f8cdc842b08540998d27015a34cc29c8d1f00c63d0c28c8523015a34cc0998d270a32161c10e8d3b021e34840108027054601f403f87fd1a5234d41d7846f01a24a7c2b791dc842b04cc693821d1a76043c69080ad1a660a8c067821500fa01fc6948d3504c611bc69f84c30ade14648ee87fc842b04cc69385391a3e018c7a186831e0e) (ReplayFast.packedGroup 6 0x1d460fc8ed48e5b0e4c1e3463b89e2174431d85728df707642f6885c8adf019c2b746f7887e4622379c203040a160c7a046e18a663ef236fc6df031a19140dd8269076e130c0b282c68dbf11fc24291b482e705b40b981b508e102a607580a88db73e8432546c59cd20d0c35cc3a506c11abe1cd909e8d57016402a818e8d4f4044095469f80a6480a34dc101035205ba34cc0eb0d17014c052467f969a2eca32dc4af254519462be917a8b9b177c73845c386b63f722c9c4ff03b116462a782c28adf49141d0865a8acb181490c92a120ea1e4409f91688a8715fc11782448a730efc2de45358e821b2c76185088a63165c324452f8b06173a291c59b1f9512f61798506895316141234469805e007408f44678232251a1fad19b07ea11242258b4088cb1124820442d810e0ebc85943f5a3362df48cd844716910eb66db8d7d0282342a1cec48f171d0e165b7849717290dd65cb928717490bfe0da90de85cb06d472942e19a1a0b846ae814f19dd0b860a4814319cd0abe2a484f30ec10ab66b48cf885530bfc6ce42a38ab6215a12dc43b23f1095e2ef8632843b411c85f8f1524c1083e0dd84c083eb15fc117857683b30d6c7f141638b0a43ca087c395034e1cf2085c269216902c6090868c804f038c234400f83664bb2006c0e51fcd002e2d883b10aed00262be900880030024693800120863632004c75b000300040048d97001a14e41578d1e8013002429c8d1f001a33740a28d2d1f32348a004cd2b0002034c0068cdd00c214e468f8d2f0346002c3418f070e7a19a40048d27050214c2004c00d19ba002401d8d2503d2000405e8218801314e468f8d2f0346003466e80610002034c005873d0cd20022005c5391a3e34bc7c88d2705021f62004c00d19ba00040698072800710fc2228afa8003000c699800100120ecc98c8d3a801300040588d37000634cc037800f1a4e34ac0068cdd054614e468f81a3033a06946978d211a76425c0418fd51a5234fc2dc810b0ee100060588d37004e000c699806f1a56003c693824d001a337497180090546058c69480011a6200f408686d70cd201fc0058ee91a6a083c1d69097055100060b18d29010a009c0018d3300de34ac0078d27049a003466e92e300c20a8c087868300fe34d41d680d104c634fc0ec850f000107660018d33001e349c18e87fd0a2634f20b1c0271a56003c693824d001a3374971806100fa1a0c087c00d19ba02c469b866d021a34c40018d330636096a086c03d262902c60018d33001a3374190825a804f003466e85392152000c6999149001a337405880031a6634ac0078d27072234d408788848007002415180270162000a085c009054604b49874027804e34dc0068cdd1a564b8c0078d27049a042c3284003826e000a085c5190a2a042c69f4003804e34dc695800f1a4e09340068cdd25c6347c696810d0a1e058c69f810b003e19443bc839f1a6a34ec15784dd03b2000c69785651fa9000e1408de90d5e3ba47428669224e000c80541d9804e34dc26e842b1cf6164c69c8465031e3dfa0b1c00d19ba34ac0078d27049a4b8c408410d9a3e34ac0078d27049a4b8c0868d3f0a320e8421687fd02621e0a086c0271a6e34ac0078d27049a003466e810b0a2a1de469a856d1a521bbc7748669201a42a41968d30804f0c1c695800f1a4e09340068cdd25c60a8c81a81f5072634fc328850f0a2a34f40138d29010a098c068806b1a3e04343c9813380c21a0c36b8fb31e0e0014098820e821b068c0998d2e804f003c693800d19ba34ac126839325c6194428a8d3d0a1e40d469f830703ea00240138d2f04d204340998d1f1fca020c69081a1043904ce00482a317ca06740d281971a4234ec6918fbb0b8618cc0bd846702dd04360078d2703ca01f41c9800d19ba34ac12692e300c2002415186831f663c1c1078131261d009e0078d2703ca01f41c9800d19ba34ac12692e300c2002415180270d063c1c12b820e804f068c7fd400f821a099c69f8d2b004e34dc2dc839704be34a403e82651a5e0924061806d25c6003466e80090546058c69281e903b234cc1568d3b0266143c09b8d1f0346003a156c00d19ba018400481a724361cf401a870305c10766172850f2379009e0868d2b04be34a403e82651a5e099c69f824925c6003466e81d90b6e34f4191832f1a6634c41d0803d00e61b5c33481a7033e06640138d3b1a42348c69a84dd0b25076612482671a7e097c69482651a5e033c97181d9055a01f4971800d19ba01841518f0b0dc61bdc39e921f0b22069c0cf8d230c6a34ec69084dd097e08944128457002222f469a41d98492099c69f800d19ba4b8c1d08d33063242b46984163807601cc3348f0b210d05660f4908a821b01b415181591a6e3bdc69a8163021a34ca0b1c1591a6e01b415183a701a2007c1918d3c821b056469b806d1a56003466e82a302c634ec1d480d1003e042c69f810d1a4a44ec8644163873201fc0ac8d3700da34ac971800d19ba058c0858d3f04a24c6432b86d70a1e00ec8648d2482c734ac0068cdd0546007c06883ab1a7e144412893190ef1056603682a302b234f400f80d102c634f40ec83151a6507666958ffd0b4a34fa0accd2b02b234cc0ec850f0a5234fc12882e58b720b94971800d19ba4c54003875706973bbc37942e58b72))) (q (q (ReplayFast.packedGroup 6 0x11b43cc473983a213ba037c4ad00dd005600a8738a07b00549824f1f802a3c7a770c0151dc11bfe00a86fe900b00544024b7d802a2df23c8c0150f210a6600a82988dc30054370442d802a10b281dc0152245148e00a85229def005477b47cf802a1f3a085c015021540d600a928c8f6b00543da4da7802a369a418c015106137b600a8deca05b005492f5029802a4c0a80fc015260d3c4600a8f108f2b00543ca501d802a40f280cc01525d5404600a92589faf00547eb500f802a4b4a1efc01507bd400e00a92be9eaf00547ab4fff802a49327fec01524a93fee00a91149feb005484b4fef802a42ba7f6c01520393f9e00a903a9fc300548074fd5802a3f52068c01501a1395600a8e548067005401943fd802a0ff208fc597045e047a7eec597206608bc2f785e71fba0a8417f86469f970d9474d411f823e191a7d2c48520c13e7e29990329e5f165c25686d90f3a3b6c2f480c720f618e2731c4f30c124a720b8c17108e92d5e2eb84bc8ba70bcc5ab85d10ba643e42834d55a44e469a407c0152576435488585e10bbe16042cb8531103a08a42e5880f0c8d20d62458834823f3f7408f80c690ef005443b930490bb13e42d185789043184c890480d802a21740b5903906b615ec14b86e10aea3f541f0809323192026117922f03e91fce2fb81651e5e378c2b3c567053d190e32190be8fcf1f9c14b885c8fdb0edc26047e78afa0d6c0ec857509f23eea3ebd0391e3217b43eb47dd82ca0a7a3ebc47d06b607646aa84748fa7005478f880d00651e7623c84ad0bda179c23885690db114ce00a85328f27005425690e91dc21b623b3c5a30f611b662568646825b0bfc2b8411f89fa20fa081c47d1f1901be91f85e908f21e62036c7670a7101ae23e835b0afa40e423a8e63080605b2034c4ad09d1017e2d19118804748cc0c840218d32060408f812102061b6200ac05f0046005424092c90fa500563f387ed00da1f7402f806b00d2008400a8405087a048c67481cf223e454c6b0406d9f3e008e01183b90fba01ac0348021002a0a3c404806d05c20ab408f81cf00bd01b63ee8021002a10dc7d281230f3a1f9c3f98eed023206f481f8820804b0a3c77640238fae01b43ce8015004608143e984a90afe0ba4012406d9f4a20243008fcb0eea1c3c365806f00da01ac0348021002a1e4c3f38fe102460a3c08c83ad1af635746bc8d7519ce35bc8f38393025a0124073824d0dad3f8621b82ed22dd3f2e03780690c3618742a392229f8f118429c848d24d911761b2845c9d1310fc7444fc58afe15ca7e1c5f7090241727e0c47b20a13efe774866920153ef607e8fa89f5f115c1b04fa988ae056a424c43f109112a605084a89f4b113402f4fa18c2218a27cfc45300bd37e62a78601103137ce6f98df10a3237e27cec4f324dd3e6624084e69f2b13cc2a485069f23072c9604f6780b649d27b1c57f209a413a210c4890841386e1b3808e929f25644a7849f12c9352e70d8d4f01ce352a70dc0d901b6386a7b0c647058d3d7e23583af05d50c3e1d0830e9eb30e441b383c51e4b3c940464f4d8b063e4a7a3c44d1e8712042104f2787e62bf278fc403080200ca785ce3d0b723872784c64909853c0e21d844513c93bf61cb85b907913bbe27781af09cd3b8632584e9100a139a761c1f5076240ca75dc05504090fa61f485ca9d33391c5b3425383ca094c1124e8d8afe13fc11685729d1701cc690803900013a161178f7a8e73021439c4e4980f63d8a3d2c561064e39ba14ac1b3052a1e925d5d2311755385e2af80c89bd3152c46d4dc585a2239a5decbbd177e15245dc4dad96d6111c5d94d9d8312064423f92dc9b2f01f412586829b1b263c4cb8445131535061799201097934fe1c491a1070534f61df85c08b3b156c2ce4d3b888a3ad269cc5a3201134de1d883608db706b436d4125805e00740924d358b4e4022699c0df044d2ebe0cf819d1b812ca62248b2896cf2ebc2238b669a631724697c33d0b9534b60838f0c82e705cc23b4d2b969a2e9a3c1c4f90f05201607988048ef315243bc4cfd8c0a48621abc35719f934a603e8eba903b15ec40e4d27873245d232ac3650ca9113e240844e8b9b120c2e64d2587263f3227dc4f91e1108c627d82309a4703047ca4d21806e36b23e4c3a50f91132621284c8818f15ec0634d1f8b06091a34cc1810d311a6e0bb869a9a1b15ec70b4a4d80f229320d8c081205105d60d8817499f703b48614cf981be4052677c14319f533762bd92e897cb12dc90b4ba5812644f237fc5710aee0ed437f4b97840608140f590ec972b03ac80c4b8f81d6465a17fc46f05fd2df60d9909696df099410f4b5785e6111478f4b41899e11741dc834d2525251e8e9861e918713cc944854923be12f245ec49722b522062c182e888db17c42f4923f08da3a4a43bc1cb05a50a662c2829923e64932424ce99231120962c186f3048d15762ae910289a748b416883b909a5113e227841a903342ac30d46d5890a1b52409c58905852046242914e900b0eac085480185e647e48ef85068ffb120c90947918f1e034425b8da68f1f12d47f047838b4640242bc857f10251e061f184548ef313cc8ec878f221d1dc62bb85710ed3098c2d842af8b120aba3b2c48708311d8610f826505351d6e6f08da5028a34023aac4f30979) (ReplayFast.packedGroup 6 0x99416652318c2e0a3c77688c6a45f3f5c166522b993a18ca911c083010e11d27acc0db1eb10e761ce84ee9073161c41c50f9a1f247a2888c1cf090a444290fc4c125c20edc2e540b9837202e25dec3331779404611a90109f8f184c7e34833851e20ca096c2b5025946860e491a083a30744291521b870e130a90cc1b501a1485e23c8472949f0bcc52752158b2a393c68688a31cd214fa909c54f142939ce7ab838c8fc714a43f143499eae0d2242ec05f1ebe217245bcf71048501460288e73116d48161d583a90c991a962cb90cb0b9513ee2a384fb0d49480e1aa80d0a3b725c44bf853912f1450e4fa89eb250627fa08fc22f23b6047a744c8f111de3a2447646ab8d56499288cc5ab0b5203425dac9ab133e269c4d28bb5133940be4518da88e3f183438f4b3b92f625c44b9919712e92cb630991190c9214ec0dd914295cf15ec8174ae19676111c5964ac195c22b0457385d3159948064c783bf13114776309857f0b4634e402f8649075e0ae425d4783837a0b4a18ac5a309f20c541d7878323b947ee1f892a6a3f3214c09d81ab05a10fde1fb8ea0a3db3954277471f8e3e49ca8f5c3bf1d1139ee73d8597056e0ae4550d0cb24591e4e0348aa10f2547866c18dbd028234420b6c2b902d901b6036802aa3a70f5c35c4b5d96ba0bcc59d4f3f8b463cfc02f927d0452474a73ec3df1cf9477e1d88646a3b7179c0634b61a3f62d828e9c4b3057d46f61818fc0a36715cc2ba84fd06c146c625b92a29ff316a42b84f2d8a4615ca569cad304010d7e019835f0dc1147e279851e95a717b497b4aa18bd23fe431c4a9f9542153454f4ac5958a10ec2228ad29caf15f472b44bd85e6478425e4d8f8cb60342162c29b100e0b12224c449256134ae1db84c2890f121c7c64bbd865e13ba200c16508fe10041af8476976f033c8f64b4d817a02fc2d84385870a2d325dac54f0ba52eb65de8bb70a9a153c5da4ba39e5a2e821acc3591fc52e46915847297171ae47348340870b0e145d1848f17152d361c28bac8cff2d3433f8d2b091e2e426c5cdb71c460a047054d899b1e362c6c44d9d9b3a0b42855d0ab07c30f841694805900a0b4a8d3ce0d029236926a7d14b0dae03546a74e2fa34e144c28a8e2ea34f381c2888e129bdf26044bc89752136260a299c5730aea021c2994d1b9bde346c0a28dd0a343074480e4805a1aa20128cec0bd019607528cdc039006e00021cec3a909d10dd61ce83749e0b214c67a864a9763262c09889d286eb2dec5d8849f06e90e76943839d06e939060678f049b7f38bc70985151c8135066df8db70b7236c25abc54909e63502034c47900d1103e5ab840ea32f10ec6aa4245810a0204122517f87e64852899d1330be53c9e9528f26a2fb123c5a0517b85da044421051778232249a449c8550b950ff609d907f10b2224a0fbc3fd045607da828c2b520a1174e22285d29dfb039c77e4fcf81ca3f3a899c5eb22650d5e23e83569f67019c7d946b180ca1ac2846c061211945d601e86a6a2e7038c90f400d83360032292c0e30a493f3e1c98fcea05b494481651338be244cc31c405b80b60c128b6cfe7031543b621b84ef07e93fbe15e82bb1fdd3c9e7938afa8db71b6c32550cf8c2e00927c3ceb520ae3e1c8674bbb817643b25dbcbb70a962eea8b4c13910b20ffc8d9515f8276214c0d582ce97132e0c2a58b888893110c2248b46954b2a842a58aa4a2b70ea41d58f6096e32dc42055155849a212a5d5d1eb1755454e30085fd153d453e931844525292de60b48b7908ea17c478a4b7982d211da1c2c38509262de28a4c0bd0176072c16382d0a2870c5425d4af985e62be288ed11d048144f60758242a26712b4899504b851e412a899c2950c953c7e076920482cf3c7c0b3901aa25712c40685129a1d63fa4323512781320e22891c05500b20642890cf2909de0f947ad511f8c3a1dd438786cb23b609fa85cc0bd019e0faa781cf0321713abe75783ea95ff165442b4ac5958a10fc564400380062c1421d8afea23b48141215115854a48d4728480590ae14bc1f0c80505990f461f083d101a12d0e22184491685171e1d485c685fb0bf4807511388f218ca479cde911e543e600c80a6a1e743cc5054bab97562e4a879c54b142143b60e2847f02be4442232c4650a962b8a870c0bb017e12fa86fc0bb2509432e1ea83e701a1430e2ca84f92066239a860c57b0b2a171a85ec4710c5e17ca85cc9d3087e275a85ac62d0b9d42ce48a849f122d42be6db81451a153aee1208ebb04853986730841a9d3717ec2498e9aa15718c42e450a98376034239cce550e720342853c54f1379428e225844316f51e4e23c8792895712ac1ae84708b5f0edc81a45ad8b5e16b406847bd892e438438787bca13f093c087509b892e10fc3334f0b9e1638ca2d2c7b10b4a169c7eb92b901a1425e67a8db88de304c43784edb8b4a169c068412d8b2e15ec2988edb0bd6179c096829c9cf70b442cb8edb1cf648b2848c5f7211712248305085877e36da840c631048d3b867708646a0eb06ac09d47dd8396071473c80150fb9414640a90288047008c0c7504d896212cc823c2b720053d8e0b28f62a08706cc92b5041856a4944168923d2082071430a901d0c91410615a925105a248f40e2901d207e4a042f3881ca07f0ad4920923e8f33)) (q (ReplayFast.packedGroup 6 0x127447d84831f1a177c2f282b51d26490c91f92ff20010f761ee8ae68bb30f742c085ca8b4f027c1809036893b194c463849d022a15f478e87731c9a1dd439285fb0b4e1b9474784930b0e18f415291af123e162448e84f90bb20fcc48a46e59e3a1dcc72687c312be245c37285ef09f240c4938895c8dcb08bc1ac857d0b1a47cc7ff45a78b4e235a329c8c7022a185c1ec88332459176674788392219127624e81148baf0d6c0fa88090bda1f5a2d3c1150afa120c24e8f8d1fe617942f0881f0bae16342d345d791d623bc2fd8eca8b4f17ec48b8ecb1225163611790311d8642247eb449d8206178c2f0849c88cf0a3c09084671801127632890390b0e4b421e1c22f0f62169c16242a388960e020f6c497129907460e481d0822b07b408a854f0a9627348b682a3139504562eb81ed22da07e42ec89010c023b5449e861b1cba1dd427a84f7261623a449f893b22da07e4300861b0eea1b2c13a89110f6609fc02387731c9a1dec330877f10d215fc3d88767045e161c4a0863b238a16f42c6849d054e0f0c0878ee70dca045417b45d983da45b40fc8ed5127a0a8e2ca82a30405175e2eb854f03da45b44e685471e9a080a2ebc1ed124a17640f685d71202180413a916d03f21dfc43484f91cba186c27a84f70eea1dec3d988e9127e244429a930b0cc23f0c8198767008e24e42c38941022a16448e2923b0b7a194c0d382a7072a039c79c45d9a2da185c2bd85d71c9e34342ca82031e7a2ed49168229104a0fa477b801d03921ae41688479222612bc78992088baf07b48b681f91daa24f20f6c1ed0bae13ec47045d783da45b40fc85d7126e3b5449888e70ece243a2ebd16d03f207b42eb85d90e8e3b54300861b0eea1dcc29a930b0e3204441768fc11042241474491dd12d2258c4a891eb12b924167ed8e7b040520864b2895724e625823a3d16d03f2243476a890911c61d9c47e45d9a2da07e42ec86010c3625dc3ba45d99f86238a2ebd16d03f2175c47f8601124d175e2eb86011daa176430d8775081e251441089128bb3252c1798e5a8baf240c179850d0e8e1c5412d890483db45b40fc8ed503da151c2a788dd0bae165442b82028baf247447a852f1e3e3a120f6d16d03f23b542fd86351e3a39743ba877309e2175c2ec87410d961c94726850d05da0bcc13f811103da3f047a389192342253c31a8f1d0eea1c9448c877d0e763a2456381f520660d342c3910d21362532563c91f122a42cc56351a1923a23d44ae81f512b30d34886494f8ab6485248cc91911e225644a7928f03e907b647589130afe08bc31d82a5053607b475d51338bfe465a744c8f11d120efc47b4927924e465c494479d8bee0fec3ce9132a2db1e8447390c5121d3cfe3b38f3ea21f09d476f42618af6032c1308f2c9e6f151c0644abf88762782426d1d9084a443a410c2b5104113f62268481059206ec2778bbd07a6486a060c0190181121e2fb848686b313f41ac47bd88821ef23eec3b70fb920362a5884c8fcf12148b6416781ca3cda060c0c102cd008602980208fa7488c3e947d7901a1f9c3eb496d87261e9a45ec60511790a66041829890ef0a3c43b47a18f422afc4b690dd1d9e476c15a82b92342483488c51a1856e46828edc7a1157e25b48ed8ecea41b072c6bf80950c62436c0c8810125b9476e30b90dd0afe35fc1239029241a0ebc2b885e123b548362bf86170c8e177c8edcf6925b5468623f857f1afe18cc86c85df0f2144562f492c492db1e8430b923d056a25b2767c6172479217691e82b9056e1a9227dc6170a8e03246b884fb0c26168c27c88a30c9221742b9862d1d9d2afe55f87a121e7232c15a8d8f845e035c44e4bb5a1aa2ed48d092da976b0f8c9164abf957e2392575c3e315cd2afe30b87a1157b0a3c79147a18f422af455f8aff24aa153c87990c5135615fc2a3861710ae0ba491e859508ca4452572c54f11b92af655e8aeb1b1e1e845da90c52482174e5618ae50ba62b426c7c617004a2ed69268abd12452bae55e87a1218a2baa55ec7a121e649049268abf157a2ed2563c43f08c125de3a08976957f433c87944aba1ce12142558d8e957b43cc3d088810f4243cc867858324aa493478e87731c9a185c55f925f158e2ae4222920d15792b1e78e87731c9a1dd420791db158d497e2c18de307ea115492cc28f19312afe87990cf24aa493455f92579e3a1dd42078ac8a4ab49344d3521383ea3b0c1b050f3a49a232a207c741081d2bfe2a390f315fe484c505524da18a1e82260cf15098149062fb923189124172906ce8f241a3a6a905d2fb1d1e0a942c391aea3b73a3c2c385cb08960ee474d48338b0e20ca5b9c2f316e635524bbc5350a1a044490547a18f4225dc2a38bbb0b2a15ec2e44bbb92f6153c4bf4977a3b648c44c188c712f225c44b69091177625d44bf8977087e0efc74d4bbb89120fec5dd81651721476e4c18f1d12f61dd43a0897112e6103e179840e91e7185c96d47a18c2e1e848ed8d710af60ba447951db8f4248c44c18f1d118e1dec330909123b5482e1768f468f431e844bd8b3b8a9625f23d0cb3b10762cec92d86190ef619844b689830f42476e4bf897d0b12476a3d0c6170f4215ec905923d851e0b3291acb6f05a1482e15282b305623944865920a9677185c1478eed11e6496c59d5233843e) (ReplayFast.packedGroup 6 0x46fc050857d09160ba484e80239d0a008a1acc32d065e38ea1aacf311a4108ce11982cf8bee1e5c0144233804a00a411982c5144508ce012883b143628d430082330232447a162c57d091647241c042338c3e1dd4387827d1d6a28e204fc47f1f561f4a023c3db1d8d00960128047003e151c0148233013e3cdc440885706aa161c2ca8523038a0b4415284651ca22bfa04fc0470466027c2a7861709f635c44ff8aff135627ac3d88587213508ce14c809f804a011c2be854f0a8e00a472f90a305d2153c4ff89951cce1dd438786cb13ba04648b7850523cd00ce2be82e904663c8c0e281cb013e15f475180330599027e2be809e8467491c40a857d059e3a8c11941d98bee1e5a023c1d9090e011a158c42d23bd0a8e245858521b2095c73885e505463a8c73280a120ee063408082d125ba1944322903885470ad494d9243247e16bc32441d983b200a4023848b0c2e23cc0e281cb21ee0a3c151809f9d46027c81e42a38afa011a119c2b5057208cc04b809f20a108ce24582a323310766014804704660ac40ec42b38ac23272158c48b21ee0714130c5850142122c88584a9045a08a410283011ce508ce014804703b202847428029008e076430b8025158a41dc050848b031a0404966907f111a0a3c41192d5067235a46f341d98052011c245857d04c2076415890f7081e185c14781cb038a15f424582330ac248aa158c0470afa00a4245840f008e15f41588fd121e10ac60ec8617004a0984023857d0052122c147883b05660ac42b08233012e3aa45d2919902c2048a119cedb04650ac671d82b112f10ace15982ca856337ac16282eb1c7e132c71b8f5706760ac41ac92d483b3011c2be8029091623cc0ec840f8bc218ca1c0c35b217d08ce2be90930ae208cc90142eb8afa12fc7879160858b122c1ad86511e322de43f641d98052072c0e281bd004a011c0ec8ac50c3e1df439d8a311456415c51441d98ca2076400a806a8547063408092cd206e394a130c0470afa00a430b8ea30402098496d81c503960a3c2919161245d098601480470afa3a8c10091491d9e098416381c511e508c630b9190808f00a414c9241046200940238617157a2b12023c7a103f2187c3ba87410a6a142428684f509ee011c11882c50c3e1dd43d081f90e8241c43be873b0ef6198438780250c2e2dcc55e8ac115963f1c56442318f4207e401482eb086e08c486782a30ba2186c3ba853522f64c2a151ce5d0bf618041518a9c84630bac78182eb086e1e8414c82c5005212140e79123040a07ac0f7857f04623a342bb91631e2d08c62bf8591090a073c36a92b72246178c10281eb04624acc2bb84ab23a50bae3d08591237e07e414c80290c3e1dd43a0853502220e0428684f105da103c2448fc1083e15fc9098023047215dc2b983b105d5164601891d0881f1e840fc8617058a009430f87750a6a1d04014828f081e0e0428684f509ee011e0238113023221f443d8ea0881f1e840fc861f0eea1df439d87731c9a1c3c14c8b73070213c420785910f0600aa2c8c88f0afe2b345b48ec3045e164424ed2b31fad103e30f87750e1e2dcc5af9257081e1272012c617004a00a22e9c1cf21ce204478b806922ae4132207cf1d0ee639343ba8741081e222c2bf90c5045e07e4959881b0a1218ec5ac82a50f624ae476d4591845e46bc14f858702ca3a3c5a8449d9672489c5ad40c1818240621acd07f026e09e414e4357a22243e472942c58c2e0b143d0829921a6160c42e42c580520b144408298858b00a414c90d50c2e1e8491e82a5058a0d541ab85870b320b0c7eb85d286af46fc86a8583245a3a341ea82051d763f5c04d80591ff636721aac583229208bc95942c5a37e435424281cf234a448c2f185e1040a209440e80311d1a08b404a859b0dc212ac1b0429984061e8204fc57d22324582019ce4102163fec849402980522b9424e8033218637a4014c033022a00a4473890f0ece027c3a88930813f15f41178543013e02641ac80811ffe40b44038fef22320d542ba4029822a00cc014849d126e239c499822f06b20b142c882a505310b1647385870b121ec44984029822a15f41ab80291fb612746c782bd05761a92014c357058a00a408a8033093a194c2d382a5126e4614249892a8ca700cc49645a7845e0d6414cd03105320a7a24ec033121d00a601982c5022a0d5c014890e858b045401983570906243c117918320a617941624467845e0b121abc03311cd030611a902c806712742a78547022a185c3298e5f08ce00cc3a385a309f2194437240338c2e045424e854f0ca6151c00f8e5f08ce1d1c27c8033018208bc76190891fae0a7c0ab91428183153c48f403389f215f423e80290b4e0d6c1ab8d3500120764116803301823b6c7ab91268e8f152c2a7896888cf15f42418fc308ce18ca372c5a309f22cb2329c49d0a9e23dc24e811507b2151c8608b3a893b1b9432990f3093a04543a3877f00522434300861b0eea1c3c4a5896121c62592014c47d0052175a3bfc5850906207c31985e50bc216323a3c49d1245194e32986e5890e0452329c49d022a194c47d88e50afa23ac47884450c3e251c3ba82ed0e1e1c9437288ef07e234ec929880d069a34e447a46e5856a494423e8be50f323a7c81b8103096a03b42f285df24860342329c8e5022a))))) (q (q (q (ReplayFast.packedGroup 6 0x421c0ef8df10f9e059c3c281a1034a37540828da482cf19b4690400d80f2019c3c68e0b072a034c0ba8167001a1c0c32a83c51a020dac7028dff0b760cdc70841758ad61e3470583951bfe093c1258e031bfa1bdc38387051dfe1be42b68e0905b60d9c09586af069e10bc6ea84571b4a0a5c0ba46f78f1a382c06983c506ce215a32ac071037a02ec37b456b9c2637fc03c80670f1a382c1ca80d30176094477e87030e7a39240d284a79baa41f46d24361894a381c0338e0f0f1a382c0758dff1bc20d84704807f094e384c12885b902cd129e70480e91a021e347058e0f0ad6129c702456b8ede1c1437c8654894f382416d807f01d637840cd8dff00ce1e34705839501a615ac6fe824b1b2e059c77f85bb0612384421284a68ad7015c70480eb1bc237fc0748d010f1a382c2b58f3b0d1f340498b8df08ad70b6c03f80670f1a382c1ca80d30176315433486710dd645cc3858f510612380c1e4850f085e16cc5a68da50c8215ac084436181d637840cd8dff00ce1e34705839501a61a3c9738efd1c22384c2b68dfd1b2e1cac77f83608e5703ac6f080e91a020b5c0a88e05094f0ccc70643618f1a382c6ff8efd1c260e5406983c506c60f242d980eb1bc2066c0748d01017e02ec1848757085e143c6d2856d169a37f431a8d290e56129c22b8ef306c11a3e07580e900ce1e34705839501a61c0c4348730894b383c252868f1c1221a66ff8251049621a4709468f8f1a382c1ca868f0e0e1c1433686751bfe1e34705824f1c0621f46a48fb91c0a348418f8d0090fb03a40758d011bc2052c3ad8f331add1a3e3c68e0b01a60f141b28e0511d637fa252c78d1c16383c1ca84a51a9203a40758d011bfe21f4973868f1c22382418e876f1c0921f668080610f1a382c1ca80d30e061cc672488ef0eb51a3e3c68e0b1dfa4b9c709868f1c2112963c68e0b1c1e0e54069807910fa369403181a50e7a1a243818731078a0d8c1b583671c0a38247348457094a109c447c31b1c1921f63c68e0b1c1e0e54069887d1bc203bc6808061111e3924477d07f1ba923ae973831d1c2123a60a78d6e911f00dc0698ff69117340401b878d1eb2382a43ec0790f1a382c707839510fa003403087511a0121f63c68e0b01a61c0c1e2836b1c0a0c6c706831f02a2340243dc0631b4921a62b68dfc90bb3b8c6d248578ada38223c6c0f101e61dde05d873681ff1d6c0a580ff1add1cde6f08d010def1d6c0a58ee31add16d66038632887f178432842618afe091c7cb809b04c10d7e7fa80151e11035e2bf822f235e202406b91a3169a44720b5c16b06bd002646c89fb13ce110450389fb13ce002439a87370e661c943bb8e4d19fa49e42c38a050afe40241a68e4513e611fc96491891411002650389fb13ce125c302885708c228244e486f719fa49e42c38a0500120d341ad89f307e641242da843e8def28244f389fb0f1a1ddc37b4857940e27ec4f38497106a272422084608a132ad40118ab289db14a413390c8815313b48f28f9909ce121442b88690b320484318887b015209147c982470a12157c19580eb04c63fb47ba81c910b902a6273847923ca13b47cc848510ae21a443d8e690c6202a4090916d1f26157c4a48d89149121ee8b68631246e0d0c8028247130121a68f284e709da12145ca885722da18c47c982470abe260242ec29305c1215e27384850c62479427690d30406142479e81d11d0a243a426c4971eaa33f241fc46f107d20ee1d490a88bfb17f47ce91fc8dbf39fc36f483988ae12e2419c45506851d4e8c68e7d21c116361f9849f0ea507be2bd822f10ca3a1475d91bf0b2201540f782771d2a1b84761858d229920c65628ace9047453c6d64783873e1e0a410c50905a1207e033807f07321a0a40ec67d0e1619dc77f82170e5a143c2d98560902b06440c6810111191fb62af8f828faf020404383888eff1dfc5d58b868fa7051c0a48cfe887f10fc8f743db87b647623e1cf1509851ece82785ef03e9159621c849707de15923ccc0bd01760afa3c2c0d91b2d1e0e06f824d1a291dbe1c883650edd1aae7d386aa8eff2eac5d14751827204ec00c80bb03b91d2e0d681af22f11d1e89c8b4d239a16c2372cce91ab21b94677814d19d91b966ac8ce319c90b9e17391288d9710f422089d68d4b136c3c292168ca735cc68181411b5d18ee4c7813113c9187e5b788551d6117ee4c381311369175624285f511563e3405345d1a3aa35d22d7c3ab0b6114d603c8ef48a1b381c1cf8e0e83db124c0f64509a27a447227dc4931d723ad220fc3bf083d13d623e835b02e512fe1768b40883f125c267906923b1103e04c80f486b304748de40b9a0fe02e41ac43db9e023e521c0cb3d05e62daa1acc47b07f62e4217ec57b1e590b3e29985770762042a130c22d013d071e2918aa082c71d2c3c5884c813b0bf4418402380460f641548023005202842be84a9013a1bca011c02902c6008c25490dd0afa357c050848b1732071c1304023859e008a04ec48b013a471a011d2af004a00a415480231b6a4aea011c029055212a4050816309160d6426d84871cca46fc84e903900450d66050848b089a2e62154c02512dd08ce0b082a082c7009485380250052185c11984a903f2058c001843705521754851416381420a341c0835b206e0d640b143818952) (q (ReplayFast.packedGroup 6 0xb340eb4089811600440058de118aa023c07080ff1a02028c003808b0016378404780e103a6022405580af18aa004407f8fa71bfe346434740e180223dc40058de1035636940458d01234e05046b780db889a0482044c08f011600440058de118aa072407f8d010112028e76280a31ade00640a081371b49022662a8011011603fc68080e10112381c1c9806701b618ca07fd0051ce21972047c0111ee2002c6f08007011607540d58da50022315468081411ade1a647388ec4811700440058de1030235bc047808a81fb068467a8e0e81b708ec6ff88c11bf9023e7b88010811300447b880110772002c6f08c551a0202240478d6f0d323b142c280db01cb014c74840dba34e47c4762805303021a6420a8f80811f002c6f0808b9a02050483a8da4811300440058de118aa02246b7814f111d02261bf869880eb38340a78d6f1f12469a008cd49000e004470283111a0200dc06d90991a410106723862b16cd00460088d011a9201041b58677011d01060b38d00802335241b580430112013c6f880751c2214146ff9063008219dc00887ac80eb0cfc1958e0d233e381a005c0070016340403a8da5027e3d6c6b74089800e077203ac00b1a02001c03a8d6f029a38347ef83351c0a04f4707833b0652382c28680e5099603fc7b88d4880eb002c680800700e9002e03881bd029635bc42c875a800f02ec003800b1a9203a439b400b8112383c0038de10f1a002c7054007811635bc0778d01000e050409a8da48117022c0448e0f0d3637540d080bb017a02fc7f68d4900f203bc68080371bfe1e3470580891c1e0e546908d4f0cd6094412586751c2637f470d88568117115c3c68e0b0112383c00380d3022a352403c80fd1bc203bc6808dff00c200dc09581351b4a05d46ad8dd502b6022c701909f0ce505d601b869d0cf2022a0adc0ef1a02001c14a8177028235ba09ac107026904ae0448e0f034206946ea907f1b49042633a808a81fb04546a4878d1c160224707800b872a001c06980bb037a132c07e8da501fe38143ad8147001503fe1b587451f7103f60838136811303f407f8e050f1a382c0748d4906d637fc0958007011237840ad8fb90ce619f434b870b21de384c0848d2d052a088c6d28fbd1ba904260958007011217bc2f580bb18aa0b2c49481091b4a04c447f412b81fa03fc7028007011237840ad85ef0bd61e3470580d3017631540748dff1a92010c1b58fb90cf219ec33e86a30d8e1c2c8778e130dbe380c12781c304de0ef4084887b0d5103fe07f8d010256002a0adc199032e380c6968da4825702246f080070bde17ac05d8c55028e04246d240ff80e203f63bb8089800e17bc2f580bf017631540778d01011238140848da5234e05047c784db1ade105c22a83331fb1022605d80bd017e3fb46a480ef1a021e34705803f86d60d3a005c3351c19001e0038d01001638348d3814f1ade02ec771400d98aa18ca003c0e91a921e34705800d1c0a0dac0038e07001638340778de1099a37fc0698fb90cfa1c2c1e585bb06563842006c007063e381a003c0e91a9203bc6f0800b1c1a00343c68e0b01a60224702800706c60d9c70482e31a8a20fc22b8dd5032a00fc0ad80f701fa04f46d2403f899a1a5c35081c2800f1e34705839301de37840748d490016383405d8fcf0e0e1c1477f8675007e35bc07f8007061210ac42e40ff81d204ac6a4408981de37840748d490f1a382c069836b00863c947e7400b8f1a382c06980891c0e04546a4800b1bfe03fc702836b00860cfc70885bb0e5a1c1433a812a81ff0cd4005c1151a921e3470580891c0e0e4c6808dff00160d8407f822503f237fc3c68e0b07260d842a3803701a60b5c04786770cfa3bfc374870b1a4a085c17c90ef078e182428f8749103503fe6ff8df10d1e3cc4831400b822a34046a48167001a04546a4878d1c160dac70280bf01fe37846ff848d0e0e002c1df8f8f15ce0ccc7ec89eb1092284a005c363022a35243c68e0b001a0d9c7048f5f0112381c1c980d3017a315497383c91dfa38442d98e130ad215b429085630be618fc00540ff837a03fa095c0d30119045600680e901d603fe6f080ff1a0102263c68e0b063638141938e11011235240748d011bfe40342dd866f05061d3c70488850a1e15442aa8505004604546f88095040502266ff800d063638143c68e0b06d6022462a80bf064e38442dd83291a0203d41b084db1cf20a0c1cb8e091c262214235852c801b1e3470580bf017602f47078395001a132c2638de11c1a03bc7f68d011a9237fc0958e0702ea0c9c1b0c78d1c16034c7088d210b763d220bac00d0256381c05d80bd017e1e347058e0f099637847f68d49098e38341b5831b1c0904ae05d80bd017e1e347058e0f099637847f68d4901de340401b8dff025638241b083bf02ea384c128884a86c302ec05e80bf0f1a382c2658de11fda35240778d01069f0d54047422586663812095c78d1c16132c6f080bb017a02fc7f68d4901de34041ca82db06ce386c33b86731dfe1b8c095848f069d003670784a51c0e0d846a4800d1bc203bc112888b1c1108960778d010ad61e34705839501a605d41e287050cea023a0bacdff01de340403c80670f1a382c1ca80d301760dac2b68e051bfa092c0ba8efb0d7a3ce489881a1094d05d61258067044a) (ReplayFast.packedGroup 6 0xa566798da9063e14546e3420d9b66050468341d993d226343f7820c838711048a841a99a9a039c06c8cde826f138409b418f8232234208dc3f3093e38ac8ec878b0e821c9422e8f9481b71c542ee408b91ba281c0458a13004a26f2045c99512fe17d4045923113b9022e0ec808b0222046c4bf8a07135627344ff82f3088e104438b86cf0f8e479a045c1a90bee23743cb89bd135623740d484890bee046c0c78a1301b6183c15a923f0c92022c0e1903f02ba062a06dc9eb132a06a446e8131023627fc4d5848907fa09d42fb8a15092e1bc4152808b13ea12e438e8d6304fa055c06d8da2831f063c4de41d983b206a64de81a9132a0a5450a811b13ba27fc92e89ea852b26f44ee88dd1356183c2fa811b13fe0ad491f808b091a27d408c84470f760d34404897e851b1804935420184020bf2067c0cd019d09be0838138844b021480842238c0a1ef20e6d2f91ce5070e0e787dc83672b8c5b040cf819e456a0b8c4f305e63b7a08dc171137903fe40886d519ea3bb424281cf067a1b9408d81b30be20fec0e182e5031a3c5c07680ff09f9070e40886d50752073c78a9157098506ce24281cf177a10620b8c8dd090a05c40d4ca13031f00945034171a59225fa07ec3f121ea4bc206dc6ab031d035e11785e520a6119a047c17f1d0902362d380d68117378c32181650acd01be7ca87410ebe1cfc7268589216e0abc8ec87fb0b7d01a603484ad00bd01a6037808d08a601a2037c06f051a023497e808b00d211e419d808f0d19022e046806901b6022c2ef806f08f241744b7408b811a4bf4874808b01fa196c72a40fd811a4bf404584ad0c9643a407e81b31ca903f62f186d9095a11e423a85632569023687484ad08f203f40b881cd02ee18e423a85e901160ac4046417188f212b407e8e4b00de05c436d87930bd21a920b8c479095a05c42f484710c7206a42738795057619342b6889c8353036c07e417181fa1e74090416d81aa426474540fd80de3cbc87484ad01fa192c32685e90c7206a488c80fd095a192c2f4863920fe45e403780ef051a05b20afc9490052250a07ec06f01fa03ac3cc806f1d0a25ba07ec1ad00de43a425680fd021609a41d882bf0f46074a07ec06f0db217a42f3863920f63f144b7806f80de057c07e81cf11c905b62b08d7123c103f607e83e525f903f607e815f20a20b4207ec15f095a01bc23c80cf017e03340b692fd074a0f3c90283ab01fa05c20b6c0cd095a01bc23c81cf06ba05c20afc4ad00de11e40e1815f02da11c41ae8479095a01bc0e1815f02da11c4874905d0bbe192c04586d90f22407c2b692fd01da3dea0afd0e9095a1b340e1815f1e2e0adc72a416d8bd2100c0b6864a838711e431c85e320b9065688c8f9e82eb49ec939416b85e613cc2a48f9510021d040b141698c1e114c85241679a563d742e5413789c6135c05485ca812704dc049415b8c66179414d40938b0211f41ad8ad30df6164c2e18fe30aea05ac0b485ed0b36148c1e8847101261d4a09bc35b0b0211f43198581026e0f648c6413787b204da09ecbc3182a2f7209bc5e3217e406c09b829708fa160469f80eb1b8904de86a85d6826b3b6c3d8412b94e62a24543841f150504560158eb72381042688491c081ff12042fb8633205212c41e9874281fb3d841ab85e90955039622891b881c3026c12140af9a12344a055c57f1ff1028e23f8f62811f41fc67a927f08e502367f3808b895a1b64134864a80eb0ed41d583408097001c3db8dbe808b351c8b986be80831b8c1a84011810e148a006cfff0541002e03f839106ca39b2003c00b1bc201046808075001a35240208d01006e0044705800b1bc2001c19c8321065a384400f80450b660f54025810b1bfe380c044c24f1095012e7028e071c2200346a480411a0200dc06a8e13248a042437640458022382c1968e050642381c16b83391c22002c6f084e5001a35240208d011a4200346a480411a0200dc06a80111c16001c334866b0dd619d4841808d1c260d8c1d583ea80830044705833b0022382c0058de1008213747078e0d0662381419e83251c22381c26486ed0dce3ca47b78d6f008a37c2020c00b1bc201047948d6e808338340088e0b066238140058de1000e04440a184091b4a06ac73b88a508420104245847f02f637540258e09010e3bdc19e90ab2171012e706800d1a920da45938b2908b22b847078e830c510106088800b1bc238340a18da51cee003483f818e801b0044705804106fa002c6f08089030a0032020c0111c16002c6f08089030235bc0208d01029e38341908e07065a381416b83391c2205046d28cf50a1a05e46ea80fd035600e403d80fb010237fc06f908d0dae404c1248f111c5d0106045800b1bc202240bc81811ade06140088e0b000e0cc4025833b067a10847068e110286369444a8dff100a0fac02083ab0b6e384a045c00b1bc202240c08d6f0022382c2728e0d029e022a044c0111c16002c6f080071ee2340404481d509ca38348d3814f01ca35ba044cf711a0201840088e0b19f638140058de1032606a40d781ad035637547078e031b4a01ec0a08d6f0d3237fc1b1837301be093c70482d907361a04357401180220224045cf711a010226044808b0022002c6f08007011e075427084831c1a1a2c474408f8116002c6f081ad01c2))) (q (q (ReplayFast.packedGroup 6 0x5446cf40a780de000424484410fb626444c781cf10221b547b5848d0772022c07f8e2b23022662021c06f00023b342448441026205240a3863b0fb626444c981cf0daa3dac1f282bb011603fc7ad854919fd006683f826f05390016304860d1325000641a80050002214c83f826f053a2672000c0a7106a001403780fb000217d46cd89710032022c91882750fc21f9430689c307de046442786910da61c6c3af81551d660a1c219843501ba066412c839f1db21a0c68a92df0b7d006641a80fb000a25c400c80431102048c98989c2808720d40028559003203ec00e80e3138604646b0888d00b6157c7cd40058bea00148458043000a006441a80fb000200748fc85590abe049c0bc888d03d905e63728f710622350c8a38dc306d22e2c6e440e38bea422a021c005003247e400085f52116048c372855f0085006641a855900023d3c0168019005e403c7bc855f1f36010e09381dc800b47e407d80011b36061c6d980e3030600146d082271ee205e411d820c800b03ec0008d9b1b66038c00287631df236a46798179049a08f40c040059b6602f404a8d43044e36848e18da9049a1e241358005008600dc3618dc319e63c1c19b8211052a3742113cd431b6607e47a9902f047d060e07d8db30116080c0c18da1044e03b46a18f451ea6092c6d488a31b5d089e07d808b03060ee40c382a500023d3c41a806f044e42e41f5897910760eac15f92111305089e07d82031b4200046cd8db301c61214408839d03763fd4106c2271b5d061e00082d083071b546e583bf12f105e600086e501f620d42fa82e91f62378c8f1805b030e370c6a183690d8a3722053c00105a220d44b58989014e22ac4c740fb80de03ec45582fc81f720d403781311312000431d82d1014f01bc15280a701163ab42af860f13320afc1dc852f12d5029e152806f077e22f44cc82b51309000605c883500de17d41649075038a072c0e780a701f604c4097863b000202b40c281791f6208ec14f8984800326243ec80630bea3dbc83c820d068233846a9814101be093c0008ed903060e3c1dd916b07d6355a106cf6f041a35dc71081771d4a405c6ed8e0103d61ab470c434186820924126824f238638521a0c0d90f123b6401a8037071e0eec37983eb1a2d03ee6e08db3049e03ec6d08f6f19e641e40c0cd6b1a8503ee1278f451a863dc40c08f69047633cc6998652814f41d410182fd1b4237046d98979049e3d146a18f71030205e40538cf30682365401a80df00f603ec5d786d700e60e3c24a86691b9e1a5c7d484ba8683358417ec13112d501be037883511a503f68ce821e80df279c4e282fd13a60bcc08c898d04ea17d403789eb0ab215ec4f4860b09e603f44f18de311a501be4e282fd13a62634037916713d101be17981190a9213cc5ab806f097a111c4f791fb00d2279217ec8d309124b244ba42e5853a232a10ecb97048d082e11088290ec107b68f1805b1f3501d603a87688317494487241379ee23be4123412787ce3e0a08dc485039e1b540c5833d20fe1b92088d1bf213902e605c9225011502e6172811105da02e408d85b31cde23644bd8eed0011046e7ca873f1c9a046a05cc2e51cde049c50584f313de09d42fa88e102623bb44c18a0325761104158821d1b7202e44fc41279cde2662088c1110c52179c2f58fa11cde1f6c4b581371309046e95e90b68013002450541118c5618a42f4811b05ca04442a385f91cde049c1059117070e23840f688ce84172384469907311a1049e7d0862902220b942f4811b0bf217ac7379233000e01941059141024e282c4f3907313b1049e2fa879704ea049c10ec9ef13a2230c4f0412789e61fc40fe81270ef20f6c71591d905ae0efc3c589c50fca1dac83983f6824f131424b92cf043a268208dc2e50c5217ac2f48e6f0bea049c50189e513f6235c4bc89a5257608744e3811b13e1049e2f48eed024e238446c88d111a605ac46785cd118d0b963148fa11cde25f43ff85e70bd626a409bd2c903de3b0c8198fad206104ae2fa91830b0604dc169411182220b947d087df106a04441728fa102560464595412b82220b947d087df1dda0bf43158e6f0abe04645b28b6313ae0efc24b84411c66431c71c41118c56157c08886290bd20b947d08e6f089e41541c28fb7252e0bf40958963127a25744b483bf07e6070a17ec2e50c5204442f48fa102322d1494b895085cb0b9408c89d30c56157c172812b0c5204442a385f90bd24a5c2278fb720aa107417682fd12a601bc5bb81ed16650b961a082e5023218a408885e91cde2344227905511ae12e496784411c710b9608c8629022217a4776929713ae125c5d8844105c90d0608c8629022217a473782fd252e278217ece6f11c101be3f587ef00dd0b9684b8e388257046409582e5120504ae172922505fa3e842fa8eed02322a0c4eb844102564aec4b542e5822218a42f48fa1252e242431485e9022241547db844f083a4a5c202922505fa17e4315890705da39bc088890b0a8e07b453a82e507b629ea0f6c589077e07b43ae42fd9cde24347378629022217a494b811915150b9624b848f1516415454b42bf888222f215dc489031641fc7a3844d0daa0cc437242b18e3a05d422d871e855f0ac42a782af15490ac61588a9f02622e02158c54b0a9a2a7c157c1311711) (ReplayFast.packedGroup 6 0x387c0ea824d0faa139471b418382f20b4c2fa818520b905e688181792466354468880d5006e001c70f824d02ff09ac361866d201505e6006800105a60cd4713915f1b7a018c88192331ede3ca47b8833b000e37dc6c190b11aa20ca471b81e101f238b47dc82d71e95058e86986c881af0ea490c407f856a3a14117889d235e025414f81b5223101ee11785a4801b003403d80250ff101ee40b886f001a20dc30080d710e201ec03f80290a9e186c3ba872510a2028c435846307e6219a06bc163102e035c575887881af18d40b187af090a417406b885082c70034001886e80ef10e4907400d80ee00343d74079901e047a03bc00d10ea00340bc881710a23a14428807902c6025404d807700fb413c1178279053e0af40ca4079814201f42c18881108221e442f886f00f601fc03c817f114e275c81082f320b105fe435807b00fe01e482287290e020dbc179886080fb02840c3887100fa21b403f807902fe1bf40c1407d82c6025404d886d00ee01ec03e904f0afe1ecc11785ef04f21f242998dd7053e0b3c7ea8dd3099637620c5c1bb0f69061e0518850830740ac42f417f90d61c8c03d807f208a2ada0b1c17f2591003600681630303114c0004179880e41920b1c7cb001a01dc0b1882d256e178442d81759d8605be2bf822f0939058e006885b105a4adc2f29030801b058c006816f115e101c0bc889105d21f2a0b7c16f02f2000403f8451110605d441e417980fe01ec81087270e22438a0b7c89702de221c3e0840705d105be00084370bea01fc03c811923821c4c38b87010d2a210c3e081311d561e5c0a9836d10fd058e00688b5114e226c000843700f626940b188450c1e48fc246845e82c722e4422889b000210dc03d849f08bd003600681630bea05bc2038de30f8a1f443df925d0f5105be2fa816f080e3a720b7c4071bc61ee20b1c7cb00ee216c2008165105a08bc862904f149a01547ff400d801a058c42d82b508da1f2c0b290bf0c2a0a7c2b6864882c7101c2fa8de31d3a1ea43dc87ab0c1e48fc2468eab0f7d003645a87c50bea101c6f14003804a003400181810046492c3ba817902c628cc0b78a3482c71c940118029004a060c55580a302c62bc20c1c725005200940b78aad0146058c57e4179801a0604011802515e605bc4eb400d8302110c012924b0ee61b443ba8725030200a40068a3b14d604c414682a5134a20243f9822f069a2c3c0bc83f3247100363b98719005206040128183001a061c50d92731471061e0148025001a1dd439287730302058c0c38a6882c74a0c0b18e44830f00a430b8025052212241fe822f0da206049248179026236ac13a828d050e0a9412a8253101246bc35d82ff0b0e1b746dd909b09320aaa0c1c029004a49045114181804a00a451b81811606028c5574181804a008c57784570302000c57d8f27230e492a0c0c025160a299c51b8e670ee63934557818124162c320c0c0250052008c51b8b0515de17dc244844b14ce399c3be873b24922abc0c081bf03821dec33082750ee6218c43387671fba2c2458584f30a96226476a84610a72196417a82ef03f612442c583f91dcd06060159183161505e614f82a1054a09cc759400da49e00320b7c5ff04b610ec764416382ae0d343d9409f88fe0984891809e801b0d642008165044a0032093cc0517fe16e460440c59aea36c40a08d048187021404380c3018a3f4a08ec0ff0409046e7a08246822f0e441e44113926a00a449740ff806215fc27f822d01c503ee2c1882081e3081412240e38ae634dc2bb40b99a361f4c07140b7817602f405b90cb15cd029e0e282d0813b3004319406f830a0b4a021d27f04de17ca00cc8a30481004e2fa860f05cd00160908f711e522052000c06f000a004c220800111ae3f0c46340138002231c000801311961d64862401381720004464827500de001482a88d50032045c089801311ae45a4240844f1e8617c41ff80510dca0b240e4816f05c9004e098860d0f3e1e6c93982b102ea1c8416f86651d660a1c12c81e700263b7410884f311b1006682a88d5119204c46b08cf522d2364c24788d6800b01bc000800511a2063c09091c10e1a1b4446488cb026209d47598d61054a0062002c00100de10f4468400180de000421e80050d961fa424281cf10221b541ce8f6b07ca459424683b90116276c021809d031a06d439c89d91c564c044f0409d80a61752021c48507fa073c8038f710dc9001603780010882122476680050086106c21083ed05da104c2a3811b13f6263c4fe84f3221d010e03780011d9a0014244844100863ca47ad912101e227ec4c789fd0fda09d40458163134a455c5014043823a010c03780011d9a110405387ff132627f404e82751022123407f8625230217ac508865f12fa0a944d4822b0535029e05c806f023a000422080a70592073c0bb818b013a00c47fe89a4814f029c021806f09120ff4174811d00023b3400284411e9e48d404e803101f6049c1f683f3084627c40c088851fd24b12093c9fb024e022c2c18978824f152413a84f3023a05e40938ede830336640a88cf082f309d41f68e6303f225e40fb89a482c7152427981630e821dac3fb83ed024f0bb48a040fb9e9e029c021848907fa00044088f6b091a022c07f918101c6152450582750cbe0a9416840e399ee)) (q (ReplayFast.packedGroup 6 0x27c05080ab015e153c00b8a372266008c51940af802e2902055c0171479027e02f91f700d2165c2bd83dd0c8e46cc25983e906bd01ae0148017125d017e02f85df1cae02ac00b806b00be01a430985f90c6a02bc21d808d13d20fc404f8a3d0a96299c577827502e1027e055806b015e10ec02f85df013e4adc0148ad4815f02ac00b805f0bbe02bc04f92b700522aca057c0ab002e28f402f80ab015e177c7d28028815f02ac00b806b00be01a430985f9015e005c51e861d0eea1c3c062854f0a0a2dc2062cd55128e291450e8503252102be88f8a3d101a28fa055c0ab15d6017a055c05f00d218d404680ab0c1e2d4c3098a0f00d617e42ef8119238210f43868e57015e2a8c5548b5714fd02be38c86d104ea45fc09882870a2e10d2055c60f13d9028600b8a3480d7183c4ef80171365017e03580171366017c0358003014202ac00b8b11125e185455940ab87e2005c2fc861d0eea1c3c392840b01562bd4583848f1f963912055c0171635028603580170afa0284001805f0bf202ac30e87750efa1c3c392873b23ea102c17680af160e45f449740af80d6000c00b8b10815701ac00b8003163502862f385e90ca218fc81c409f8bce17ac8188641206501ae3078a09013e183c4ef89ed04ea017c035860f0c26283c27985f921f9027e307899680d7273c30785df0f2e237a02fc60f07e900ce5948ae08027004c30985a30c920b242ae80130c26168c32482c9056a005c01981cb124100ce30985a30c920ad489d805f062a40f2009c01300660b3415a8017135900ce14780138c1e1d2c00982b524a21924298911900fe072c4634013806616ac3a585a91fda000487291191e2203bc0e5806b0c46004c05688c6802716ac3a585a91fda080c2c891bf0afe046c072827b00260d12035c74b0066439488c81cb01de034c2d58f110c1e21542d48fed0b2e00047ec87a506663c142288121031e0eb40628d5d19ce35ec6bc8007072609348cd82d7026604bc0ec4033800210dc0de8eb12422439430f82b70592123426d8fe11fb22b9c3d2833f19ea114401984b5011635045d8863b23f6134439a89a90e1e02bc0a0840c8067000475890e524220adc7f08ae7059211443a580d103960484045818f0ba1005e1558017038a0ae41184017802e0aac30b806b09163e3486b828f006501ae14c8017855601ac04f857f1d9e0adc00b85df0bce095c32092bb0ae21ae477b801d012a2e5c6bf40179d9e0ad404f82ab019e005c24582a303960ac200bc2ab0afe027c76782b5019e01ac30b80ff10ee005c078409f9d9e027c01282ab0c2e23cc0e582c90afe4374174902922322b8c1c780a120ea11540c2817b1c3a36e46ef8f0b1c7a352c031819d04a2089a050c0bf20ba44642ef85e10c8e0ebc055409f855601ac30b90e7039e027c08180a10d9a12c48ab904705a1028630b82ab013e040c2e981cf21ce01ac26c915703ce028432580cf1b4d0286155809f0ba6185c081806b039e455c88d809b014212142ef820d0f41040e15c904a813f0aac873806b0532027c08182b7056a0f7c8f486cd012e44aa081c61720960aaa04fc2b9014d01ae012828d123611fc03584b7096a040c04f82b18afe436412b91192052192204fc06b013e0a62081c06b013e040c2bf8298820701ac0e5809f05a2191423f80691bc617842b882ff1f220a6204fc47f096e12d403481031f1a16ac10d8d23206901ae14682ab056202ec03582ab05620a640e5857f012a046c04f42b1856244148148da70c9a17a48d8911885630d7488a878e8557009448d828d856a3b3a11bc237005a13d2022c0451eda0a320c3c5c5030d0a6e15290308457039c1ca822a852b183409886d10e323acc93b84328387123c0e1428da03a1722022c59f0b8e3faa006c00d008909ce006856e84df00348b94027801a009a099c00d026509860068fb2821f0034087425b801a452a12cc00d0d61095600686d684a700348ca4129801a04a2122c00d217508fe006864e847b003434440b5801a02d211dc00d1e7108b6006873c845700343434207801a081a113c00d1de108960068ed884370edc322820e841b137c7d3908e83ef1ff47ea85d8820710fc08141f3843608840f991aa83db3cd450741d584ca0b2a0b4cb2115f22c0208fc493093e2a3a046c08d13ea06fc046811f1c2e27da08fc169023e00944ad802516da198c5a7888114a105a608f8add115a01fc529411f9562047c01189f2823f28e408f8b14811b06fc0ea808d02d22c4455890c503f23b543b38b1283cf02f405f900282d305a40128ada82d316cc15a925100fd02360ea81bf02d2079c45885b315be01fe15a807f0ece02320f3c1bf02d22c5a0eaca39037e05a452a802514a105a60ea8453000205a20eac60f136e268c91f903f056a06bc16841bf83aa2e9c0df800d152e09d40ea8ba7086e114c2288b7517362d54837860d02620fbc08c8eab109e1c5424c84950d221b4c38d85dd02a605541438eb3086a037412c85170cad07565d08025163106fe0008b18830f15b417d4183835637b20bcce9908ca28340d940eb81d6000421b91031fb22014166808b054a06040bc8549001105e64c98a1113d227f409886f1092e176c74040eb801a0004881915f1b7a018c1699233000e05e407581831efe38fc16681a5035a) (ReplayFast.packedGroup 6 0x395410d8c7881ef310c62082d71a1e13241858c4518960e840438fe102f6313a05cc6eb00c2078c05c8c8118fe0b5c8db823f085603dc7868c0c8173037c125817e810b322c62680df00760212052c01d00ea009c04e83230632322c626804901be021603986690cd63ba433a90ff18ca0a441328c4d191602140768f2117e902160428fe51ff602e200ec075004e0274317862d0a1e057c1918319212a322c02480df00e619ac3738885062e331c00e82d502c216d420482f706c60da45fa80ed014a416c8218ff5048105862fb91e282bf057c1a3850f004e18bc2ef814107ae1a1494c8163030a3eb47dd8ee082bf143c0af40758bea2f8403a850f0ac104be2f0862d01430e941d5857080eb2f841918bd7065e2f5404e8bcb17ba2f3c01385e10bbe17d403a8bcd231609a489b91b71a1e13245008bd917be0f940dd8ef680eb02742fa862d00ea0f5c5e888a304820584145407582822f72013c02700ea0ce45f04075804e01d428785e10bbe0284190832d0672150465f92211966322c13382d701be3e14334866f0dd61b1c1858d0f073e331c66c80871fc2079c61a4105990243fc62d40a1804e027419c8c4c804f0274097819517c20cbc5ea807501422f5c5e7820d0a1e02741dc85e10bbe17dc04580270a8a2f340ce90ff0d661bd42648d0f236e2f7c5ec842b085228040438bc507ae0f9426e81b905a216b43ae8168804f2f5c1978bd505ae019c5e9850f0bbe14a43248be307420c2c77f802717be18dc21289ee804f2f3c0828027179213740a04105875218bc2fb862d0332068c0cf8bc9178a2f1c0798e6b09ba041423783eb027a46a41c54195814201d4287803b032a320465f8ca301be093c03986690cde3ba436390ff18b614a46608d33046231bc65e808504be3f847728c2c832b00ec03a80a10a1e17842ef8257065e322c65485412442037c127819504ce01cc14680f30cd23364375842d1a1e331a12bc03b00c201d4050820d0a1e0d1c12b8ca118fe093c06f80730cd21bac774828d196243fc62c8529196a0e84187826f14021374615428d834e0a3212bc2d704ae00ec28780210cd21bac774830b03b20e84629852919190086039815101aa30940a7802117fd095e16b803b0a1e0ee42ef85f50bee037c04580730cd21bac77484c91a1e0c2c18683a1085610a450083e50eba076412b85290c922afc50b42578bc2177c2a28c5d18c6302c04384dd037216b416889c0841b143c66a8bdd190e32ec197803b01be32bc03982d70cd21bac774830b0742335c2948c6103b3078489f40a1813a0c8c5f08cd5212a0504626803b1916037c039866b0cea18bc31683d7014207640a785b483b3076426e8f8919b2109c60f40a18c5e18b47f885b501421a640ecc151186902866268c8b0bee18b41238bf520c6293c5254075813a08340af8be1189a00ec654807509ca076461a4075814202742ef864b02be336465481a717c2313401d8c8b049e037c1468cbf0632095c03a82919a6631da146c39f04a909ee06f80d519021a642128ff117fd08362ef80a10c96027410690b90b5e17d42b0825797c2322c6268ca919b2336c06f803b049e08c60d383a304a908362f085df0142192c1e6862d0ee21f241b1809d02be2f846458c4d17ea07361aa9062833b2f545eb8bcb1b0e2f3206ac0df01aa2fa2050c5e10c5a02841d4848d013a0674024815f19662f846458c4d1952037c12781cd01e613741f5836300e619a4335866d0dd61b8c33a86e720c62fd43e48cc705b20bdc1068437064232fc40f91751a1e349c0d1819f0c124872106c62f0c5a335420480210b6907360af8c8b17c2027406f8ca9033a01240e68c3483cf322c7728ca883b3322c06f81cd80e619bc3638ee482bf17d42b0404982be2f540248bca833b0c64197809d17c2322c6268ca9197e037c01d81951fc2137485c807306c60dec3358bf50cea418a0cacbe10076322c1278c35033206541cc8cc706ee3a9c5fa419597c2322c06f8254830b209c8e7417b8c5e09a40dd91ed043505c62878d7082df3aec101409d8bea0a3c04e411b8bee0b8c1b88304813b0274648805d0bee18b41018591040a0c141bd811a813b17842ef85f521a6080c63d8bd1007a05bc64e856106460ce42878c9319320274003854520161e9c33483991dd23254377856d18d50276317862d1d4a053c04e416f98f6022c2db8c9f07c217d46b885f702de0f5c0b88a0913be0bcc4e741718bea35c42f285f700460f0c4cd416f8bca17d42fb89bf0046000c1e189a682c30a644c0415f807a00ec62041418bea17dc1fa41338bee048431785f50c5a04cc147809c826717dc2fa815e825f17d41478c3c815f17d41498c271016052c0578ee31ad904ae2a08d7081e317d407841038bca17d464d8f15019d03c633f80030efd039637a823c81b307343d040af815e303a067cab500062aca062c5f5130102be75e8bd0815717d46b840a1810a021c2bb409f8bea0a3a035c0010bea01aa04dc3f1092612fc795408182de13e4761407d81b209aa035c12b0c46441a011c06b004601e400b896e80f33a140408095013601f40b0815d0329008e0118003002e2aca02fc0a300f1008e02f806b013e008c050848520ba005c79f861705220aca050c48520ba005c79f861705223c141578c0e8047)))) (q (q (q (ReplayFast.packedGroup 6 0x331c03e8c4d1a323e1203ecf3d17ea34847988e1a804f17d46b8856122ba31dc0f286b71915006600e85f50c5a082400c85611ae208846458ccf004e09044c0897f12fa25ec2dc85fc804f18b40f4816e80330284013801d013a006403e8be117b614a45f185b912fd01f6013809d0032028400e80a512de080c28785f700fa161c2948ccf197e0314626839300461e8401d898306c6428484d912480fb17d4101850f0bc2177c29d833300fa022c2dc8c4f19ae00ec4c09159198210ec850407d99a232e462382510076402c334866f0dd61b1c687807d19860ddc5f840a5813a006410180a1003a0d1429480ab0092143c05c8cc101b232d204ec0a1004e00742958537199e02e466d40198142009c287801d0bc218b400c8be10a522f8c0528159013a091a052cbdb0b7209445eb80e717aa0d2c10b40198142009c00e8019197232fc29480b91981006605080270a1e007431680190a52333c1a28159048e31341bb803b2016029466340198142143c00e80190156035465a803d01b3085c37a86712015035605080b98b72022a055c5f5051e325a00cc62d02b20062052cf651ea1028604f8c7a813b0ddc2b84027813e31ec2a3850f003a009c04585b70b76334429b8cb9068a05648ae85f50c5a311c01d901519860ddc1238bbb1301009e00e8bdb004316ec045401d813a00740508021004e2f740528040804f028400e8021013a009c6438c3b18fe01d628280418bea17dc45d4027803a008404e80490bea17dc06f80730cd23ba402080271ae2143c1fa83d700ea28244ef89cf05e6310487f8c5880eb17d43d0828b02bd009e020809d0042012406f801d00e619bc3a780a10bee009c28787e3011616dc6278cb50a0a2d0c2a94041813a008402480df003a01cc337874f0d8e19a477480a1189232bc2828041198a01d405580b90b6e335c2b68d3318e502e6136822118e502ae28787e30aa216dc66b4075813a0284624801d0bea31846b8850f21fd010604e80a1189200740108caf0a0a012406f80730cd61b9c2a38347074e007c2f0862d069a200c16c8bf305f203b41b183eb1932010406586fe8083007c31780d1008213a40e48fa2808317947f0883b1e2a0b4455940218142007404e8319004201d402080b90156331205cc62d06ee0dc406c80b8815702840208bdd190e0274624803b063232ec67c850f004d010600e8319004201d400f8041015603cc06a80f701ba30947f0827b19110356316809d01aa3e2c120801d0a8e0c64050902701da17dc0798f79015601040108075003e17842ef85f5023600ec082812f02b620ac0a88c2d1eea060c1e9853b02f1056e1d480d70fce0faa097c5f72599046e18c85f718862fec08240d58156010404e801d0632035407b811b18862f9c01b8104823700ec805866b0cea04147908bec820b17d40b88cf881ef027400e85f5190230ec01d8171202903ce0558041013a007418c802100ea028400f85470bea17dc1b183d706f60d2406a819301e6320461d803b202a3a642a481b281e703540798c4317ce0e6401b825519f21a9c128824f0a1e10946278c3f1f76312a079c03b201619a433586e30cea418c5f6839905b60d42055c041013a02ac1b1837106f6311464181cd17dd02ae020809d003a0c6401080750142007c2a385f7015603b4813837700ae32dc6228c83060a00ec80582d50cd21bac8418cc907560fac7f38151185d02ae020809d003a0c6401080750bea18b412380ab01aa03646228c8317de3e147988f2081b318bc2fb82e30236016c0794041813a007418c802100ea18bc2fb804117b20b8c1bb83710236016c06c80f39ece1e540c840758a8e17842ef826700e90106020801d179e028418c812f003e151c31780f301da409c1f580d1098a3f9c5e484e90a4a06ec5e940f386322f5c04e8bcb179e00742fa8bc11e4219dc77f81711a1d036631680b9848e17d4055d16d11f1010618c8bd705b60e6404e8bcb179e0d8c1bd8bc120c6010433940a1813a18b4190802100320282052cbcb0a0a2f52050c3210042228c0508587086e029400e862f0c5a031405c8e5101560a940ad40b994b2153c52d40ab9446009451640a58bea17dc011898081430c8400e8547010b17842ef80758bea14ec6b8402781560072010c01d0a8e17842ef85f50255007600e833917c2027419680491916402c33486eb004e17d42fb802109b21152010c321067232fc1968cb305ae18bc2fa85f70c5a33641cf830b0612143c2178c1f036e3b8c2da802107563eb413480230f9a395422a4021836e143c2ef85e5030a191c132907f044246aa00ec5e10c5a028404e85f5003a33546248323041a158200ec075004e027400e80a5010a0cbc02480b901e6036407b86692016008207bc6eb1dd203dc0b090ff1a66314207bcc370dde30e2079c0f30cd21bac77481051876310c61b80f701be3f241348c4e820b04140b0cc8118a631fc16b81d8820b43fc0828c5905ae343c264830b18ba318c1d0808702f6319a0afc007187a43fc63d40b9813a009c03a801d014a02141978049017207c477540f382a2402c61240d981e63fea05cc265065e18b412080b90cd2054431785f50c5a402c61281ad1fda260406c896e8173099419786eb01ee02e46368c6f09920b5c6878c75061631c40dd83a1010e) (ReplayFast.packedGroup 6 0x6400e831907c617d42fb808907ea32ba044c019003a01f404483d907c617d42fb80a1181a321c21381b300660bcc0018b488143017400c85b3014102262fb83e30bea0fd4669407d803218b400e83230b920c641f3805d0b66022403e8c891962329c050c0df049e42b2044d0cd0d6901f600c85b3003a01741f383e30c5a0c8c2e480a106320f542ef864b00fa328463e8c291952037c80681ab1cea007c33781db206a1b1c124827080fb00642d9801d00ba01f41f383e30c5a0c8c2e480a1015200f40528089190d029600c862d003a0c8c2e483e307ce01f42f285f50bee02ac0528c348157017400c862d003a0c8c2e483d907c60f9c03e85e50bea17dc05580a5184902ae01e81a70b66037c127900d04aa19bc3a785950bea17dc411846509362d742ab40a9863217942fa85f7195e30ac052c1ab0306076c897883081430c8c18c80a102a232ba050c151190e335400f900d0d6a19bc6758ca480fb007400c803f003200742fa85f70f02326202ec01d003217d42fb805d0f022f7202ec019007f17d42fb83e307e9007600e85f524b201748ae8061003200fc2d9862f0bea17dc22a84c509d641d46078c0d18323074149839505920f246088703049e043a02ec019216a00fc00e85b30bea17dc5e78bdb17be2f145ee8027072a0c9c5eb806708aa41fc2628bc710a60f240d08bd30e06093c1164041803216cc6428bcf0506320a01fc01d003218b42e590b5007e07e486982030b2213b404e804100ba01f40528597014102962fa8954814318b42e585990bc233742ef85e50bea178c81d867f254642f4291856d256501f62c385e50bee008c03e8b871ca20a6c56a407d9daa16544f4405d8bea007400c90b50a8e16cc2fb8ccd17be322465e8c63049a0e4c4b6869313ce27b44e9851b1aa9010600c90b50c5a172c01f8591013a13b400e85870a8e16cc2fa85f700fa33345ef8c89197a318c126839312da1a4c02080a10a2e017440089de814317dc01185ff0c321dd43a091c513c21d54505407d80c60694217807c813b0ed47da407d803216cc65c8c8118b6009c1ca824d044d00fe00e8019007e42d42a385f50bee010402e807d13be283c2798801139e2b9c2fa90b50c5a172c3178a17013a334c19989811f0215b4120409d8bea127c4fb8093135901f685a85470c5a172c2c3804100ba17dc011925b0c321dec3a6807d13b627842798667085e147203ed0b50a8e17dc011804124b618b42e5805d0c5e465c03e916d0fae02742758121031e07446b6409da16a151c2fb802324b618643ba870f0c5a172c2c3862f0bea37bc74b824105da15b47c0407d8bee008c31685cb0b0e17d403e8def0952271c84d89d080fb18b42e590b50c5e17d405484eb039e0c9c149882e80bb17d42fb8a0913b2454c30c884f0ee901062ad90b4807f006485a855b0bea007400c90b50a8e17dc4f389ed13a6008c92d8d5511a627142548974804f45740738bce803b18bc21b84e70281006600c801d004e143c01f8041179e31a4629915d0dde3ba433485f71f0a01cc61d8035007246fc0918bfe808300fc013850f00320074316807d04063aec0ef804122ba017462f824d21a23c1c361826a80bb457431682031d76077c00d91bf0116143c31785f70b760174039803902462ff42da812712da149c601405d8cd219bc77486c721a209ac1258c50808300fc316807d04063aec0ef82430116009c2878019003a2f6c5e685bb0b7243445f08be30d66149c37a80a4807f010479e801d03d6081402e8059006a009c00c85f5011600fc0d4809d17b62f045ea85bb0b723ee41b58be117c620742938bd6813b02740b68bf0813b143c2dd85b9013a32cc62c8cb512da149c655409d8a1e0434334866b0dd619d410b8fb917ea2fdc2938bec807f32145e78be9007e31fa020c0270a1e006400e85e10bbe17d42fb862d011601f46428bcf1876314c01d81e1013a15040208c8b048e4c5c0ff83130cd2153c2828ee913be27b463f821100ae0c6c0598305190e0d8c21c9124813b01f461d801918a607845e7803b003a457464285f50116009c28785f70a8e3e1410981ff0cd21bac7748211228a44046fc82750a4e277c64090a1042e1d5c30683ef05ba3b7a03ec0190116009c287801d0c5a02740508bdb179a16ec2dc90ff17c22f8c359807d0a4e1bd412380a597ae343c10b92068143009c00c808b013a143c00e862d22ba028462f85bb0b723194633807d0a4e091c62d8f850cd21bac7a8821718ba0ddc62c40a1804e022c04e803b0a1e3efc87f409d8a1e006400e8bcb186e311c4b685bb0b72310c6268527189d01f6013850f0bea01f42a38019003a022c04e8bcf1876314c8ae82131f0a2604300866910323ba48a2409d8a8e143c2dc809d179630dc627896d0a4e310a04ec0e70bea17dc4c0802313060b0c8e2824f072a069c1298bcd0076096a03ec019003a2f6c62f809d19090106013850f003200742f085df0a7a1504045807d008216ec5ed8c5f013b311c8ae821521fd01062fa808b12de18bc31689810532153c2b6838300820c6c643407d8bc2177c00c80270a7a161c287801d0bee2f846458ccf18ca3134062915d21fe008c7838983058647141ca8244804f006400e85f50ac235c45f08c8b199e31948ae824d011616e466d80270ada)) (q (ReplayFast.packedGroup 6 0x4464e8015067642d40108c96802b050464c4011801617d42fb833f07ea3262006c011192e002c0068c9d06560cfc19b8c93193232448cf8f7117d5003663d8011192e16ec006808a8023003400585e10bbe17d419e8325193a04ac005833d193a0cc4648833b1932227c03a8c3c801b0f8c00590b5067e42d4005862f09de3bbc27380ef002a31ac008800d19250046195800a801b31ec64b80e70b6613141c983c90e121b1c136400b8032177c00685310066002a006c01d0032002c1f383a90bc206ec7fa82008017009c00e80190c5e18b42f185cb002211dc0058645037634aa005c00b002200642fa82d10b6646b4405829300c2325c63d8c8f184e0e44006400b8c5e178c013801108ee007400c862d0b960edc0058e791efa136c2d08343036200ea008c01d003218b42e583b7004e007c00585f50bee021c01b80110b42191425b806901a2034c01c8fed07ea11546658bdd18c2321c65d8ca517e630841268393033e14d201cc019002218b42e5801d010e0edc01b84b70b420344034800b0bea17dc07a83771065004600c862d0b96009c00e85e50ada004413481bb23550046008801d003218b42e583b7091a17d4963921f05a20a2c0814011803218b42e58037010e00741db84af002202f401c803b9fce04ca01cc2d1015d004600e8037095e006431680110b9500de043801d003218b42e583b7004e17842f285f7006e4a7c25c8f7d1a561f0c2b680cb0072038c09991e30fcd00e600c85f503ee0b44284403795ce0062013c01d003218b40da802708de0bfc5758166804f007c01f8037004e012401c915d00e619c438580408073006401c803b0bc218b42e28570804f006401c803b006e00740da85df004e0ea41f383e30b8a2df432492e0804f46fc1018f3d0016007400c862f0bc218b42f185cb0686005407a84db15ce07d487081730396009a01bc03900760cbc31785f70c5a00f401b403b8106007400c862d0b9e17241f3826301ad00de00c803f003e002c2d980371902316c02b8c42806f00641978ae7003a06d401c862d0b96005413183b7007e4574199862f0bc2178c01b8fed008a13bc175840f012e024c11b4037803a017401b82db00c900de01b803b17cd01961cc80730cd21b8c94f845706a5017600f80190b66320c62e8c4500af093401d884a808b00641978ae7003a06d401c862d0b960054199862f00ae2e3c27790de807f00740da8083001600642d9862f0bc217dc3168bd717b20e6416d85710a46034c1f390b517b6464c1b1836706ca2f045ea8057171e0ccc18284ef027a05f4092403d8b223cf41c491b8807317843168576803f00642f0862d003e167411080c6803f007c019c01907c600741d485e509824b1c10782d1004f17d4067401f803218b485a855b1125002e00e848d003217d42fb862d0066151c2ad83230b96161c00584ed044209044c0802300f9002e00f803d00160b44405400b803e00cc1938bdd06462f6c01e8bc9099a18bc2778bcf179a09340328027003218b42e5803f17aa00742f2864504d206ec01c91b5178a3a7c0cb800b17b244b42b691aa807b00f400f880b05922f4201cc0190c5a00e201ec01f0bea48f44054033803e00741d980190c5e17d42fb862d0b9e17247c983e7064200cc0508bdd178a2f4c01e8bcd0502363201fc01906320c7485a401f807e011419083190646022402e803f008a0c8418c83230112007c0a48c0c807b0064316809c803f00f4317801d0766006402283e707c618b419185c90142037c00f807281431914134818a803f19bc0228323003e00643168323013b47fc2e4401f8d8e006431685c907ce00742d980a118ca315c00f8d47013a308a050c6c701be00642d9824d04e102760d785228113006431685c907ce00742d98caf190e335480680df003e19bc7ea86c70eda329203ed1c51305010600c85b3008231fc8aa8c588083457400c85b30082455462e884718bd01760a48c12808b006485a831d064e156c8ae862d0b9600fc2fa85f7013a47fc4428591009201cc338870b008a0fd48ae804900e619c43858045003216cc262805d00fa045c656407da2ba01cc338870b003216cc020884722aa317a02ec149182d011600c85b3195e332c4238cc4807f007400c862d037200e601990b50b963bcc04e4033803a06e400c862f0bbe18b42f183e707c60c8c022921e803b007400c85f50bee1e0400c801d007e01f4019801d00320f6402e80610b6617dc6698c87194a32ec06f824f034e0e7c1168669011217141a38cd51ef21e0c0398261001a318401c842f18624b347bb8bf88113334c0198cbb073e01f465281a7190e093c02e80df003a006431685c90a8e022401e825480fb177c019801d00320f8c02e806100fa0bb41a385c50c8e05046698c871976335c1d180df04a2028460d842f034a03947e640a18c5e178c83f847301e101f62fb8019003a0f8c2fa807d07ea0226657832f19a901f600e801907aa0f9c02e862d0a8e007c2e486b50216028400c803f003900ce02e801d00320c6403e80890066304c0a48cae80670a9431683230b92161c1ec83e30bea17dc0528cd519b2307c0d98033084e0bcc5a480230586453a052c62d064617241ea83e7003e042c01f80a1983605146184089803a00641f185f50bee02241fa8ca48113) (ReplayFast.packedGroup 6 0x11dc006408182ca003203ec47f001901ee23d800c80d7463c040406580d6005202fc26503e501568c781348073385c03d80650072017c02a40398072239c03dc05515d604b201cc0c90abe00e2034c121031e35e202ace17011200540414045808a00548488112808b08bc43280451fba01541178045054a00540308e4f011a000c27981f9002a180c03489b305e6142c089873f0146393403d863c80df09e41194055806e00e2022c583006600e6089801580fa00e400a8d1f051e01ba00ac015008a08a4048823900aa016403e800f014d024686a81c680fb0114117807c80ab011411c8824808b005401c90d50b063dec7cb805501224474022811c812301541bc91bf0dc1005605b80150122160c95980fb007243540f78ed2812302f405d80b7045e0b1c91e40158b060f9c2e59023211202640c383011049000e0018014803b000c00e408d8006283a044c0031569021600183808107000c517407f80062c8a03ec003124101ee00192ca80eb000c462407380062c72034c00315ed019e00188de80cb000c521406180062c9202ec003177d015e0018b3c80a3000c5d94029800626b2011c0031301005e7d5800c8007015c00180231416005c4dd402380520174028800300463afc3be873b00c2003423f816500ca1e1c26882a5037a26ec14f818d1e7a1e82032c49713cd01860148ebf0efa1cec3b98e4d0eea1c943878003004627243fa805109263a6c74790570f0e11841dd83c10332097404580b50d3a3e1c84889d88053112c028402380a2000c030802314163afc3ba877d0e1e1c9439d88d90afa0194006809b0051019600188d9058a0172030c05100061114014405d8006269a02bc00311b1014600189fb11b200644bd4029890e2762001c029055200640014023890e008a01dc03b0019012672082cc802b2ba452b8b85154609d402480150032259a00ac00d0afe08bc00a8bb90c0a2ea402185870aea0d3481984f10b19010e1f98cfd1e361e2c0ab872512b21eca00acb1f14ae010c00a88bf00fd005652b8043056a00548208d8e8093259c52b80a315d1005615a801500260b42022c5830075010e559801715d10106000890e807f24a451b803f0afe2abc11780a301fe3aec51b403f946e00dc494402588c214e469e83a304a20092002c005008500f6002905c807700146f14039800a418201bc005257500ce00292b48063001489a402b800a1e5a013cb35026229f2012c4610056002c0cd822480430fbc06d91c0801b00340108453000226da010c005001a00940008451086e023446a802115222a3454284970aca41bc08c85870e1e419c50f8735054a1e5c26784d314ee0efc54a4021801a00940008451004202344f1860704ea00340008437004e128c2508b3f0262470408c83ef109e1c3434886d30cb2054c0aa8eb3050e13dc27980dd054e081a013c607001a000421b802713ae04c40844027a4ba2752012c08d0c6a12e400688d516062c3c5348497088204c475589b3091211441fe8dce804302340068b1116da0004229845117262d3c92e8a928033001495b400d8042003400280190afe235495a8002801b00344b740219622003600c802514a22b6c45488d50afe08bc959807b001a3aea00fc00503de460a006c4ff000a00c400d8019002e06fc46a8025046a03045ce82a5001a2e7c2bd8d6701c5006656f8a55003215fc11780ff1d7500762c3858903d90066002879711a900560028e58801b1534409400b81ce070426a40058c5a002c7b8862f003217dc002801d071a00342e580150bea43b422483f501de049c09b896f0532073c4a4401d803a0054006800b0c5e17d4316833d064a17249108d71197e307c8dd85b4803b1d440054019802a10dc006800b0c5e17d42fb862d066e0c7c19885c9244235c466d8c8b199e16e40288e98802b003431680150b9234bc0054015802a002c2fa833f24b1005600a800d003a002c316801f11660064101401f80160cd419d800d0042007c66d4021801a002c1948084803f002c6458ccf0b721b046598ccf0c5e18b41c6824717ea0dac5234015801a002c3168d31001a005466b8c870016007c19e80b91995007e00a800d003b335c6438cd50b6e022a00ac015001a002c2fa862d003a007c2e492210676008426284db1ae2003466d8c1f1916333c65f8c3500c6065c1288efd01ce0e4c385823c804317d42fb8454803f0cfc005401d8652002a00ac00b002a0cec00e800b002a306c669832519aa003466b8cbb2442007a00ec00b067a00560058015003a0cfc006862d0b96002c2fa8329197e48846b8401d802a003431685cb0bbe191c31785e10bca178c66b8c871836139c6698ccb197609441d18063034a08ac2dc872f06ea42f4442850f0b1d00560068307003a488400a8cd71836334c66a801f885e14444f440158bea17dc22a800b060e0cd4006801d244218b42e5862f0bea17dc27580ef003e3ca46b88015026e4aac2da401f801a327c6078c9b192e32746488c7b04a206940738272803b002c19f854700ce003431685cb0bbe191c005862f0bea17dc66b8c871836139c6698ccb04a20e8c0d2842f0b72039c11d8b83171a4ab45a38b7b0cea355461980911ee62fca00cc1eb116d005600585f51ee2401c149400d813e0032008c11913ad00360058c7b001a))) (q (q (ReplayFast.packedGroup 6 0x7c4654001800a022c2bd8009007200ec00589791306000c0008437001a002408c8eb50e1e0014045862300ee25d2005c003001a04640008437000a022c2bd8623007600e486a852f003e0ee44d284fb135d0026028897300a2001404587e9003e267a002c051000a262c01489d713a6234401589c3077e002400e8014801301444b98005823200440168005003200dc0049201000600dc000843724521c5c367870d23ce002c1df89c524ba004c4e8400b83f2006486289a48013000c0088005003200dc0008437005a48a4387873500121c4c330870d0b6600343118621004216f4005858706760c8485c803123f23b5c29f802f20be27f401289ca805f000c000843713262d5c4c440218006000421b8011005a48a43878735001a18840108985131a263c11184cf24ce2662010c003000210dc91487170d9e00bc3878735001a188413a91e70a0243ec01086071342279493489ee805f141417991e71311002e001800d0002188c21b80511b2216f42e0885923c604441288dcd00b637ec031863b1c8607f40fd802510e6002c1788129131100260018037003216cc000800d0c4210dc4fd89a713921184246923f001100160028275119100160018001086e004401692290e2e1b3c13f8003001a014409080010c46188446988c911b20084098850109e200146b2402d87de234c1f88014805306040014011800606044bc800300520044000843712ea47043878735005a2884015849708c22872016d25d130500a64ba83ef23821c344b580138006000421b827505290046001800d0002188447288e311e223b492e8eab24ce23ea006c00d00a2063c0018029001a014409080270302004c003801101d6360c46d85150a2635ec6c290eb005e04e417e8d5c8023000c0c08013000e00a400680510242009c00880010abe0ce419f8327066635f46738d7b00d20e4c01682d7021a19a4375830b0a3236142d880cd1d0e04ec058402d819600b409d8d81085e3572009c027001a03f40094029801a234a013c55d0005004e0ea821e802300440288f23001a244c02188fc802300347918914801b000c169800d106a004a006c00300960b4c0158051037a000421b800d002200a40138a81022a2a2a014c003009600342ae802b00a2000421b8b4b13d22cdc08c8b57170d009e008800d05a641d4025802b008201440218131210a2cba008c00d05a6073c02889d716fe010c54e400d80061574025805105a6073c0008437001a275c013801100060b4c0e7804b0aba0034013802900a2275c5478a9b02d62a62008c9e900222d5c5bb402980a2010c4eb402785a6073c02889d7005629e40218b30801b000c2ae80270096012416981cf005601040e58001086e00342468028804f180c30289e8801b000c02a804905a641d42ae804b039e00ac02081cb000210dc00680291c6a36ec3018026801b000c2ae804b00920b4c0e7802b037a000421b803d092e047c2c48a7500fa0204006806d0bd245c202ac0030aba012c02482d3039e00ac02081cb000210dc3038029091a124c01d807d010200348e58088805341d40de84d120d61ccc1528e4d23b200a471a8dbb004f0efc0134029805220e403e8081053a17c4041404b80aa022a024c0490b0e012c015805100aa015c5308acd00862b5a02bc05705a6073c4d280511572297c92e8aba80af000c16981cf134a06f40008437077e01b4426854701d6289a025c0030092161c16981cf037a0154000843715da28c44d2803701d62b0c2a3806c809301240288ad114c6010c56c404980060124000855d064e012c919805105a6073c4d48df304fa26944cf90731341012e00182d3039e0154045855d03f2080c00487f11351012600180eb144e000c0758051144a000c07580431431010600182d3039e01540158eaf07560e9400083390c4e01042f38fd900920b3414b85788083000c16981cf00aa010441a8eae8083000c00083390c4e17ac020829d00ad010600183ab00020ce47ec83210aba0b4c0e781c5037a10dc152805f0096010202bc00300020ce47ec804880ab000c2af880512ea20144b58051008625ca029cfaf0125014604880028063000c10f80310bda475a021c0030c1a04c413a8001086e046442786910da6054c8128284808327a44fe906d142100f64f48a9b092e2a9a011c4190eca10748a0804100461a7c318821c8047106403d91410082010c10280230079011600180011199010e0018765228210748b380450d16401405f8042808b420420c4043868611a418b40419cc20c0c20e805900a6420201ec041000500a6016842c8007019c0018028805b032c7604023805a09dc74a81eb100e3472001c003004500761f981c2800701e400c8003002b01f401e4003802a000c11787b3209e0a7c04385ef008a05d403f4003800616cc00a857f045e413c061829f003a17bc0ba8073008600fa00ac08f0079000e00a8003045e0a7c0358060802b00ac001815d010208bc27c857f00aa3b0c2bb80951f5e16442a14003800600540304003800600ac02b857f011a13cc03a805d00a22eb4037875f0e82141c174808480df08bc037857f0b7a161c0708f9e80a301741df80508127024c7184089810201f404440979b6e04fc6f240939c6a11646ee409188a20002006c4730019022623a800c8107) (ReplayFast.packedGroup 4 0x11400980490559004e00c80130bd640c40204045a35e011a019c5eb0025008e7b880ad0066013c0ee8337002617a4011804f01d203bc5cb8b990089012e0d681b7055900c6018801280074894001400180024a2c001404980021d1a023c0011335010e0008bb680830004487403f8002233201ece6f000500ee00092a8806b114c00140338c56000a018c611000500be2288002805b00045324029800200fa012c0011365008600089b0803f0004160401d8002074a00dc00114d9005e0008a6e802b00044dc40138c52000a008c00114e1003e0008a5c801b00044b7400b80160034685400b801e37940058e33028e05346db88a11af9002e001800b1ee2003c19a8451067e3f6400880971afa013444691e30242077408090db017e011c86f8053002d0046001800108a23dc400788a120fe35f40c49176801f000c00080ef1ee23ca47688f6f03ba0c446be8db71bea006c01a8e25028603e471984530652075c97788891c52086400782d7000e388c6c58258801b00440068de4802301c40a590af10b235f2006c00d20ea36da006c0010bf5002e00184531c66002c6be88591b6e051c0a48d0b1e523792005c14d029e050c6f28d0b1da236da004c001138100161448001800a022c2bd8001006601944634001800a022c00088c721aa)) (q (ReplayFast.packedGroup 2 0x1c6439a80070862146467e8011007200ac00b8461005900060098015000600fc00c800900720004045833900160efc00680370041006624b8028802700d4001c00d0026000c83f8139020e0a74023401390a6000e011803d0006010c01d801f00960ab47fa801d05c205dc01982a08007008c0018031007a) (ReplayFast.packedGroup 1 0xa009c01f8013000600bc0008015005200947558003086e006c30491c1001e1c34387820b1c9a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27599 : (runProg 6 (evenMask 217) (s27599,get4 s27599 0) p27599).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [2, 4] 1 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4153 := (m.poolC true [19, 42] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4513 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  intro h12 h20 h26 h28 h30 h64 h76 h84 h88 h90 h91 h100 h107 h114 h117 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u29 := (R u62 (R u30 (R u26 Z1507 26) 30) 62)
  have u32 := (R u62 (R u30 (R u26 Z1513 26) 30) 62)
  have u22 := (R u62 (R u30 (R u26 Z1518 26) 30) 62)
  have u14 := (R u62 (R u30 (R u26 Z1519 26) 30) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s27599 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4177 u20 20) u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5176 u20 20) u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u121 Z2126 121),(R Z6130 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3022 57),(R Z7584 u88 88),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4554 u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1358,(R Z5463 u91 91),Z1358,Z1358⟩,⟨(R u126 Z2386 126),(R Z6506 u88 88),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3384⟩,⟨⟨(R u65 Z418 65),(R (R Z4955 u14 14) u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u100 Z1751 100),(R Z5616 u32 32),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2564,(R Z6808 u28 28),Z2564,Z2564⟩,Z3675⟩,⟨⟨Z689,(R (R (R Z5071 u20 20) u22 22) u84 84),Z689,Z689⟩,⟨Z1969,(R (R Z5802 u107 107) u114 114),Z1969,Z1969⟩,⟨(R u126 Z2812 126),(R Z7134 u28 28),(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4226 u22 22),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z969 u91 91),(R (R Z5221 u22 22) u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2188,Z6278,Z2188,Z2188⟩,⟨Z3107,(R Z7701 u88 88),Z3107,Z3107⟩⟩,⟨⟨Z293,(R Z4610 u107 107),Z293,Z293⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5496 u91 91) u114 114),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2418,Z6570,Z2418,Z2418⟩,Z3469⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z4977 u14 14) u29 29),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u100 Z1849 100),(R (R Z5642 u32 32) u114 114),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2640,Z6885,Z2640,Z2640⟩,Z3724⟩,⟨⟨(R u7 Z720 7),(R (R (R (R Z5106 u20 20) u29 29) u84 84) u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u7 Z1996 7),(R Z5827 u114 114),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2860,Z7211,Z2860,Z2860⟩,(R (R (R Z4052 u14 14) u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4338 u91 91),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1124 u88 88) u94 94),(R (R Z5244 u22 22) u32 32),(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨(R u12 Z2249 12),Z6370,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3255,(R Z7768 u28 28),Z3255,Z3255⟩⟩,⟨⟨(R u71 Z324 71),Z4706,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1601 u91 91),(R Z5539 u29 29),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨(R Z2452 u107 107),Z6650,(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3546⟩,⟨⟨(R u12 Z548 12),(R Z5011 u14 14),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u100 Z1865 100),(R Z5754 u107 107),(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨Z2663,Z6910,Z2663,Z2663⟩,Z3776⟩,⟨⟨(R u12 Z776 12),(R (R (R Z5126 u20 20) u32 32) u84 84),(R u12 Z776 12),(R u12 Z776 12)⟩,⟨Z2045,Z5954,Z2045,Z2045⟩,⟨(R (R Z2904 u54 54) u64 64),Z7261,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩,(R Z4091 u14 14)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4431 u32 32),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1169 71),(R (R Z5428 u29 29) u91 91),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6434,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3335⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4920 u14 14) u20 20) u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u65 Z1689 65),(R Z5569 u29 29),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2493,Z6727,Z2493,Z2493⟩,Z3613⟩,⟨⟨Z631,(R Z5035 u14 14),Z631,Z631⟩,⟨Z1919,(R Z5777 u114 114),Z1919,Z1919⟩,⟨(R (R Z2714 u84 84) u114 114),Z7049,(R (R Z2714 u84 84) u114 114),(R (R Z2714 u84 84) u114 114)⟩,Z3828⟩,⟨⟨(R u1 Z814 1),(R (R Z5156 u20 20) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2072,Z6022,Z2072,Z2072⟩,⟨(R u121 Z2951 121),(R Z7413 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4145 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4182 u20 20) u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z917,(R (R (R Z5181 u20 20) u84 84) u114 114),Z917,Z917⟩,⟨Z2151,Z6166,Z2151,Z2151⟩,⟨(R u57 Z3032 57),(R Z7591 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z247,Z4562,Z247,Z247⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R Z5470 u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R u126 Z2393 126),(R Z6522 u88 88),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3390⟩,⟨⟨(R u65 Z428 65),(R (R Z4961 u14 14) u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1787 u36 36),(R (R Z5620 u32 32) u107 107),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6841 u28 28),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3694⟩,⟨⟨(R Z699 u94 94),(R (R (R Z5091 u20 20) u84 84) u91 91),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1974,(R Z5808 u107 107),Z1974,Z1974⟩,⟨Z2830,Z7146,Z2830,Z2830⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4243 u22 22),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1053 117),(R (R Z5227 u22 22) u29 29),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2197,Z6314,Z2197,Z2197⟩,⟨(R Z3120 u128 128),(R Z7749 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z297,(R Z4628 u114 114),Z297,Z297⟩,⟨(R (R Z1574 u29 29) u32 32),(R Z5506 u91 91),(R (R Z1574 u29 29) u32 32),(R (R Z1574 u29 29) u32 32)⟩,⟨Z2426,Z6594,Z2426,Z2426⟩,Z3498⟩,⟨⟨(R u12 Z496 12),(R (R (R Z4982 u14 14) u32 32) u107 107),(R u12 Z496 12),(R u12 Z496 12)⟩,⟨(R u100 Z1853 100),Z5710,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2646,Z6889,Z2646,Z2646⟩,Z3738⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5110 u20 20) u29 29) u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u71 Z2012 71),(R Z5841 u114 114),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u117 Z2865 117),Z7223,(R u117 Z2865 117),(R u117 Z2865 117)⟩,(R (R Z4063 u14 14) u91 91)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4358 u91 91),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1129,(R Z5266 u22 22),Z1129,Z1129⟩,⟨(R u12 Z2258 12),Z6386,(R u12 Z2258 12),(R u12 Z2258 12)⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u71 Z329 71),(R (R (R (R Z4906 u14 14) u20 20) u84 84) u91 91),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1638,(R Z5544 u29 29),Z1638,Z1638⟩,⟨Z2461,Z6670,Z2461,Z2461⟩,Z3551⟩,⟨⟨(R u12 Z555 12),(R Z5019 u14 14),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u100 Z1869 100),(R Z5759 u107 107),(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨Z2667,(R Z6961 u28 28),Z2667,Z2667⟩,Z3784⟩,⟨⟨Z794,(R (R (R Z5142 u20 20) u84 84) u114 114),Z794,Z794⟩,⟨(R Z2055 u36 36),Z5970,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R (R Z2926 u88 88) u128 128),Z7279,(R (R Z2926 u88 88) u128 128),(R (R Z2926 u88 88) u128 128)⟩,(R Z4114 u14 14)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4438 u32 32),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1175 71),(R (R Z5435 u32 32) u91 91),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2330,(R Z6450 u88 88),Z2330,Z2330⟩,Z3351⟩,⟨⟨(R u71 Z361 71),(R (R Z4926 u14 14) u22 22),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u65 Z1701 65),(R (R Z5575 u29 29) u114 114),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2503 u128 128),Z6744,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3635⟩,⟨⟨Z641,(R Z5048 u14 14),Z641,Z641⟩,⟨Z1931,Z5787,Z1931,Z1931⟩,⟨(R u117 Z2757 117),Z7078,(R u117 Z2757 117),(R u117 Z2757 117)⟩,Z3833⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5160 u20 20) u84 84) u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2076,(R Z6058 u88 88),Z2076,Z2076⟩,⟨(R u121 Z2956 121),(R Z7450 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4152 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4195 u22 22) u91 91),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z940 u20 20),(R (R Z5186 u20 20) u84 84),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6198,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z3046 121),(R Z7595 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R Z271 u14 14) u22 22),Z4583,(R (R Z271 u14 14) u22 22),(R (R Z271 u14 14) u22 22)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R Z5481 u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨Z2403,(R Z6538 u28 28),Z2403,Z2403⟩,Z3433⟩,⟨⟨Z440,(R (R Z4968 u14 14) u29 29),Z440,Z440⟩,⟨Z1791,(R (R Z5626 u32 32) u114 114),Z1791,Z1791⟩,⟨Z2619,(R Z6846 u28 28),Z2619,Z2619⟩,Z3710⟩,⟨⟨(R Z704 u94 94),(R (R (R (R Z5096 u20 20) u84 84) u91 91) u114 114),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u7 Z1981 7),(R Z5816 u107 107),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2849 u53 53),Z7165,(R Z2849 u53 53),(R Z2849 u53 53)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4251 u22 22),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1062 117),(R (R Z5234 u22 22) u29 29),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2210,Z6334,Z2210,Z2210⟩,⟨(R u126 Z3207 126),(R Z7754 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z315 7),Z4644,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1581,(R (R Z5513 u29 29) u32 32),Z1581,Z1581⟩,⟨Z2435,Z6618,Z2435,Z2435⟩,Z3505⟩,⟨⟨(R u12 Z503 12),(R (R Z4986 u14 14) u32 32),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u100 Z1857 100),(R Z5718 u107 107),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2655,Z6893,Z2655,Z2655⟩,Z3757⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5116 u20 20) u32 32) u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u71 Z2019 71),Z5851,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2876,(R (R Z7238 u28 28) u88 88),Z2876,Z2876⟩,(R Z4078 u14 14)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4371 u29 29) u32 32),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1139 7),(R (R Z5286 u22 22) u114 114),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u100 Z2282 100),Z6402,(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3318⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4911 u14 14) u20 20) u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R (R Z1656 u88 88) u94 94) u128 128),(R Z5550 u29 29),(R (R (R Z1656 u88 88) u94 94) u128 128),(R (R (R Z1656 u88 88) u94 94) u128 128)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6686,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3572⟩,⟨⟨(R u12 Z564 12),(R (R Z5024 u14 14) u107 107),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R Z1894 u53 53),Z5765,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R (R Z2689 u20 20) u36 36),(R Z6999 u28 28),(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩,Z3800⟩,⟨⟨Z804,(R (R Z5147 u20 20) u84 84),Z804,Z804⟩,⟨Z2059,(R Z5990 u28 28),Z2059,Z2059⟩,⟨(R u57 Z2939 57),Z7288,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4119 u14 14)⟩⟩,⟨⟨⟨Z141,(R Z4459 u32 32),Z141,Z141⟩,⟨(R (R Z1207 u20 20) u32 32),(R (R Z5442 u32 32) u91 91),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨(R Z2342 u125 125),Z6470,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3359⟩,⟨⟨(R u71 Z367 71),(R (R Z4930 u14 14) u22 22),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1720,(R Z5600 u32 32),Z1720,Z1720⟩,⟨Z2507,Z6757,Z2507,Z2507⟩,Z3647⟩,⟨⟨Z649,(R (R (R Z5062 u20 20) u22 22) u84 84),Z649,Z649⟩,⟨Z1951,(R Z5793 u107 107),Z1951,Z1951⟩,⟨(R (R u117 Z2766 117) u125 125),Z7103,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩,Z3854⟩,⟨⟨(R u65 Z849 65),(R (R Z5165 u20 20) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u57 Z2089 57),Z6082,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2963 121),(R Z7491 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4158 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4211 u22 22),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R (R (R Z5208 u22 22) u29 29) u91 91),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z2183,Z6214,Z2183,Z2183⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z7639 u88 88),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z289,(R Z4594 u107 107),Z289,Z289⟩,⟨Z1490,(R (R Z5488 u91 91) u114 114),Z1490,Z1490⟩,⟨Z2408,(R Z6554 u28 28),Z2408,Z2408⟩,Z3443⟩,⟨⟨(R u26 (R u12 Z456 12) 26),(R (R Z4972 u14 14) u29 29),(R u26 (R u12 Z456 12) 26),(R u26 (R u12 Z456 12) 26)⟩,⟨(R u100 Z1845 100),(R Z5631 u32 32),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2632,Z6878,Z2632,Z2632⟩,Z3716⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5101 u20 20) u84 84) u91 91),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u7 Z1990 7),Z5821,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u117 Z2854 117),Z7195,(R u117 Z2854 117),(R u117 Z2854 117)⟩,Z3943⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4326 u91 91),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1108,(R (R Z5239 u22 22) u32 32),Z1108,Z1108⟩,⟨Z2243,Z6354,Z2243,Z2243⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7763 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),Z4671,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1589,(R Z5532 u29 29),Z1589,Z1589⟩,⟨(R Z2448 u107 107),Z6634,(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3521⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R Z5002 u14 14),(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R u100 Z1861 100),Z5735,(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨Z2659,Z6897,Z2659,Z2659⟩,Z3761⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5120 u20 20) u32 32) u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z2030,(R Z5862 u114 114),Z2030,Z2030⟩,⟨Z2888,(R Z7253 u28 28),Z2888,Z2888⟩,(R Z4083 u14 14)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4402 u29 29),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1146 7),(R (R Z5302 u22 22) u114 114),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2310,Z6418,Z2310,Z2310⟩,Z3325⟩,⟨⟨(R u7 Z337 7),(R (R (R (R Z4915 u14 14) u20 20) u84 84) u114 114),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u1 Z1666 1),(R (R Z5558 u29 29) u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2485,Z6702,Z2485,Z2485⟩,Z3579⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R Z5029 u14 14),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨(R u117 Z1903 117),Z5769,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2697,Z7038,Z2697,Z2697⟩,Z3824⟩,⟨⟨Z808,(R (R (R Z5151 u20 20) u84 84) u114 114),Z808,Z808⟩,⟨(R u100 Z2068 100),Z6006,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u57 Z2946 57),Z7340,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R (R Z4131 u20 20) u84 84) u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4467 u32 32),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u121 Z1280 121),(R Z5457 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u126 Z2377 126),Z6490,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3376⟩,⟨⟨(R u1 Z389 1),(R (R Z4935 u14 14) u22 22),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1735 u36 36),(R Z5607 u32 32),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6783 u28 28),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3663⟩,⟨⟨Z680,(R (R (R Z5066 u20 20) u22 22) u84 84),Z680,Z680⟩,⟨Z1959,(R Z5797 u107 107),Z1959,Z1959⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7129 u28 28),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,Z3861⟩,⟨⟨Z864,(R (R Z5171 u20 20) u84 84),Z864,Z864⟩,⟨(R u57 Z2102 57),Z6102,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3018,(R Z7530 u28 28),Z3018,Z3018⟩,(R (R (R Z4167 u20 20) u84 84) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4178 u20 20) u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R (R Z5177 u20 20) u84 84),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R u121 Z2128 121),Z6142,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3029 57),(R Z7588 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4555 u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1363 u28 28),(R (R Z5464 u91 91) u107 107),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u126 Z2388 126),(R Z6510 u88 88),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3385⟩,⟨⟨(R u65 Z422 65),(R (R Z4956 u14 14) u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u100 Z1753 100),(R (R Z5617 u32 32) u107 107),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2570,Z6825,Z2570,Z2570⟩,Z3689⟩,⟨⟨Z691,(R (R (R Z5072 u20 20) u22 22) u84 84),Z691,Z691⟩,⟨Z1971,(R (R Z5804 u107 107) u114 114),Z1971,Z1971⟩,⟨(R u126 Z2813 126),(R Z7135 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4227 u22 22),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1023,(R (R (R Z5222 u22 22) u29 29) u32 32),Z1023,Z1023⟩,⟨Z2191,Z6298,Z2191,Z2191⟩,⟨Z3117,(R Z7736 u28 28),Z3117,Z3117⟩⟩,⟨⟨Z294,(R Z4614 u107 107),Z294,Z294⟩,⟨(R Z1499 u125 125),(R (R Z5497 u91 91) u114 114),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2420,Z6574,Z2420,Z2420⟩,Z3472⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4978 u14 14) u29 29),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u100 Z1850 100),(R Z5650 u32 32),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2643,Z6886,Z2643,Z2643⟩,Z3733⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5107 u20 20) u29 29) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u7 Z1997 7),Z5831,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u117 Z2862 117),Z7212,(R u117 Z2862 117),(R u117 Z2862 117)⟩,(R (R Z4055 u14 14) u22 22)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4339 u91 91),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1126 u88 88) u94 94),(R (R Z5245 u22 22) u32 32),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨(R u12 Z2252 12),Z6374,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3256,Z7810,Z3256,Z3256⟩⟩,⟨⟨(R u71 Z325 71),Z4730,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1602 u91 91),(R Z5541 u29 29),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨(R Z2453 u107 107),Z6654,(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3547⟩,⟨⟨(R u12 Z550 12),(R (R Z5015 u14 14) u114 114),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R u100 Z1866 100),(R (R Z5755 u107 107) u114 114),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2664,Z6913,Z2664,Z2664⟩,Z3778⟩,⟨⟨(R (R Z782 u14 14) u32 32),(R (R Z5138 u20 20) u84 84),(R (R Z782 u14 14) u32 32),(R (R Z782 u14 14) u32 32)⟩,⟨Z2050,Z5958,Z2050,Z2050⟩,⟨Z2905,Z7268,Z2905,Z2905⟩,(R Z4092 u14 14)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4433 u32 32) u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1171 71),(R (R Z5430 u29 29) u91 91),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6438,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3337⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4922 u14 14) u22 22) u91 91),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u65 Z1692 65),(R Z5570 u29 29),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2495,Z6731,Z2495,Z2495⟩,Z3620⟩,⟨⟨Z632,(R Z5037 u14 14),Z632,Z632⟩,⟨Z1924,Z5780,Z1924,Z1924⟩,⟨(R u117 Z2748 117),Z7050,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3829⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5157 u20 20) u84 84) u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z2073 100),Z6026,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u121 Z2952 121),(R Z7446 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R Z4146 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4184 u20 20) u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z932,(R (R (R Z5182 u20 20) u84 84) u114 114),Z932,Z932⟩,⟨(R (R Z2157 u46 46) u58 58),Z6182,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u57 Z3033 57),(R Z7592 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),Z4564,(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5472 u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u126 Z2394 126),(R Z6526 u88 88),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3425⟩,⟨⟨(R u65 Z430 65),(R (R Z4963 u14 14) u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1788 u36 36),(R (R Z5622 u32 32) u107 107),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6843 u28 28),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3696⟩,⟨⟨(R Z701 u94 94),(R (R (R Z5092 u20 20) u84 84) u91 91),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1975,(R Z5810 u107 107),Z1975,Z1975⟩,⟨Z2832,Z7147,Z2832,Z2832⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4244 u22 22),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1054,(R (R Z5228 u22 22) u29 29),Z1054,Z1054⟩,⟨Z2198,Z6318,Z2198,Z2198⟩,⟨(R Z3123 u128 128),(R Z7751 u28 28),(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨(R u7 Z304 7),Z4630,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1577 u29 29) u32 32),(R (R Z5510 u29 29) u32 32),(R (R Z1577 u29 29) u32 32),(R (R Z1577 u29 29) u32 32)⟩,⟨Z2429,Z6602,Z2429,Z2429⟩,Z3500⟩,⟨⟨(R u12 Z497 12),(R (R Z4983 u14 14) u32 32),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨(R u100 Z1854 100),Z5712,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2649,(R Z6890 u88 88),Z2649,Z2649⟩,Z3754⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5112 u20 20) u29 29) u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u71 Z2013 71),(R Z5842 u114 114),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u117 Z2866 117),(R Z7228 u28 28),(R u117 Z2866 117),(R u117 Z2866 117)⟩,(R (R Z4067 u14 14) u29 29)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4362 u91 91),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1132 7),(R (R Z5268 u22 22) u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u12 Z2261 12),Z6390,(R u12 Z2261 12),(R u12 Z2261 12)⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u71 Z330 71),(R (R (R (R Z4907 u14 14) u20 20) u29 29) u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1653 u88 88) u94 94),(R Z5546 u29 29),(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨Z2463,Z6674,Z2463,Z2463⟩,Z3564⟩,⟨⟨(R u12 Z557 12),(R Z5020 u14 14),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u100 Z1870 100),(R Z5760 u107 107),(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨Z2668,(R (R Z6982 u28 28) u88 88),Z2668,Z2668⟩,Z3786⟩,⟨⟨Z798,(R (R Z5143 u20 20) u84 84),Z798,Z798⟩,⟨(R Z2056 u36 36),Z5974,(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R (R Z2928 u88 88) u128 128),Z7283,(R (R Z2928 u88 88) u128 128),(R (R Z2928 u88 88) u128 128)⟩,(R Z4115 u14 14)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4439 u32 32),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R (R Z1203 u20 20) u22 22) u32 32),(R (R Z5436 u32 32) u91 91),(R (R (R Z1203 u20 20) u22 22) u32 32),(R (R (R Z1203 u20 20) u22 22) u32 32)⟩,⟨Z2332,(R Z6454 u28 28),Z2332,Z2332⟩,Z3352⟩,⟨⟨(R u71 Z362 71),(R (R Z4927 u14 14) u22 22),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u65 Z1703 65),(R (R Z5576 u29 29) u114 114),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2504 u128 128),Z6745,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3642⟩,⟨⟨Z644,(R (R (R (R Z5058 u20 20) u22 22) u84 84) u91 91),Z644,Z644⟩,⟨Z1937,Z5788,Z1937,Z1937⟩,⟨(R u117 Z2758 117),Z7079,(R u117 Z2758 117),(R u117 Z2758 117)⟩,Z3835⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5162 u20 20) u84 84) u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2080,(R Z6062 u28 28),Z2080,Z2080⟩,⟨(R u121 Z2957 121),(R Z7451 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R (R Z4153 u20 20) u84 84) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4199 u22 22) u29 29),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z941 u20 20),(R (R Z5190 u20 20) u84 84),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2164,Z6202,Z2164,Z2164⟩,⟨(R u121 Z3055 121),(R Z7596 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z286,Z4586,Z286,Z286⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5482 u91 91) u114 114),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2404,(R Z6542 u28 28),Z2404,Z2404⟩,Z3437⟩,⟨⟨(R u26 (R u12 Z443 12) 26),(R (R Z4969 u14 14) u29 29),(R u26 (R u12 Z443 12) 26),(R u26 (R u12 Z443 12) 26)⟩,⟨(R u100 Z1794 100),(R Z5627 u32 32),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2620,(R Z6847 u28 28),Z2620,Z2620⟩,Z3712⟩,⟨⟨Z705,(R (R (R Z5097 u20 20) u84 84) u91 91),Z705,Z705⟩,⟨(R u7 Z1984 7),(R Z5817 u114 114),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2850,Z7167,Z2850,Z2850⟩,(R (R Z3903 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4314 u29 29) u91 91),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1064 117),(R (R Z5236 u22 22) u32 32),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2212,Z6338,Z2212,Z2212⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R Z7759 u28 28),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u7 Z316 7),Z4646,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1582,(R (R (R Z5515 u29 29) u32 32) u114 114),Z1582,Z1582⟩,⟨Z2437,Z6622,Z2437,Z2437⟩,Z3506⟩,⟨⟨Z519,(R (R Z4988 u14 14) u32 32),Z519,Z519⟩,⟨(R u100 Z1858 100),(R (R Z5719 u107 107) u114 114),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2656,Z6894,Z2656,Z2656⟩,Z3758⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5117 u20 20) u32 32) u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u71 Z2021 71),Z5852,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2878,(R Z7244 u88 88),Z2878,Z2878⟩,(R Z4079 u14 14)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4382 u29 29),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1141 7),(R Z5289 u22 22),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u100 Z2285 100),(R Z6406 u88 88),(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3319⟩,⟨⟨Z334,(R (R (R (R Z4912 u14 14) u20 20) u84 84) u107 107),Z334,Z334⟩,⟨(R (R (R Z1658 u88 88) u94 94) u128 128),(R (R Z5552 u29 29) u107 107),(R (R (R Z1658 u88 88) u94 94) u128 128),(R (R (R Z1658 u88 88) u94 94) u128 128)⟩,⟨(R Z2479 u64 64),Z6690,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3574⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R (R Z5026 u14 14) u107 107),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨(R Z1897 u53 53),Z5766,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R (R Z2690 u20 20) u36 36),Z7005,(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩,Z3818⟩,⟨⟨(R Z805 u76 76),(R (R (R Z5148 u20 20) u84 84) u107 107),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u100 Z2061 100),Z5994,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u57 Z2940 57),Z7295,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R (R Z4122 u20 20) u22 22) u84 84)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4462 u32 32),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1235,(R Z5454 u91 91),Z1235,Z1235⟩,⟨(R Z2344 u125 125),Z6478,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3372⟩,⟨⟨(R u71 Z369 71),(R (R (R Z4931 u14 14) u22 22) u114 114),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1729,(R Z5601 u32 32),Z1729,Z1729⟩,⟨(R u57 Z2509 57),Z6760,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3649⟩,⟨⟨Z650,(R (R (R Z5063 u20 20) u22 22) u84 84),Z650,Z650⟩,⟨Z1954,(R Z5794 u107 107),Z1954,Z1954⟩,⟨(R (R u117 Z2767 117) u125 125),Z7114,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩,Z3858⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5166 u20 20) u84 84) u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u57 Z2095 57),Z6086,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7524 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,(R (R Z4162 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4215 u22 22),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z966 u84 84),(R (R (R Z5209 u22 22) u32 32) u91 91),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2185,Z6218,Z2185,Z2185⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z7692 u28 28) u88 88),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z290,(R Z4595 u107 107),Z290,Z290⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5489 u91 91),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2409,(R Z6558 u28 28),Z2409,Z2409⟩,Z3445⟩,⟨⟨Z473,(R (R (R Z4973 u14 14) u29 29) u114 114),Z473,Z473⟩,⟨(R u100 Z1846 100),(R (R Z5632 u32 32) u114 114),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2633,Z6879,Z2633,Z2633⟩,Z3718⟩,⟨⟨(R u7 Z714 7),(R (R (R (R Z5102 u20 20) u29 29) u32 32) u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u7 Z1992 7),Z5822,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u117 Z2855 117),Z7198,(R u117 Z2855 117),(R u117 Z2855 117)⟩,(R (R (R Z4049 u14 14) u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4330 u91 91),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1112,(R (R Z5240 u22 22) u32 32),Z1112,Z1112⟩,⟨Z2245,(R Z6358 u88 88),Z2245,Z2245⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7764 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4684 u114 114),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1594,(R (R Z5533 u29 29) u107 107),Z1594,Z1594⟩,⟨(R Z2449 u107 107),Z6638,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3522⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R Z5005 u14 14),(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R u100 Z1862 100),Z5736,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z2660,Z6898,Z2660,Z2660⟩,Z3762⟩,⟨⟨(R u71 Z751 71),(R (R (R (R Z5121 u20 20) u32 32) u84 84) u114 114),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z2032,Z5867,Z2032,Z2032⟩,⟨Z2897,(R Z7254 u28 28),Z2897,Z2897⟩,(R Z4084 u14 14)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4415 u29 29),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1148 7),(R Z5311 u22 22),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2313,Z6422,Z2313,Z2313⟩,Z3326⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4916 u14 14) u20 20) u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u1 Z1672 1),(R (R Z5560 u29 29) u114 114),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2487,Z6710,Z2487,Z2487⟩,Z3609⟩,⟨⟨(R Z625 u29 29),(R (R Z5030 u14 14) u114 114),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u117 Z1905 117),Z5771,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u100 Z2698 100),Z7040,(R u100 Z2698 100),(R u100 Z2698 100)⟩,Z3825⟩,⟨⟨(R Z809 u76 76),(R (R Z5152 u20 20) u84 84),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u100 Z2069 100),Z6010,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u57 Z2947 57),(R Z7349 u88 88),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R (R Z4132 u20 20) u84 84) u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4513,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z5458 u91 91) u114 114),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R u126 Z2380 126),(R (R Z6494 u28 28) u88 88),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3378⟩,⟨⟨(R u1 Z392 1),(R (R Z4936 u14 14) u22 22),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1736 u36 36),(R (R Z5608 u32 32) u107 107),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u121 Z2548 121),Z6789,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3670⟩,⟨⟨Z682,(R (R (R (R Z5067 u20 20) u22 22) u84 84) u114 114),Z682,Z682⟩,⟨Z1963,(R Z5799 u107 107),Z1963,Z1963⟩,⟨(R u126 (R u117 Z2800 117) 126),(R Z7130 u28 28),(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩,Z3862⟩,⟨⟨(R u26 Z873 26),(R (R (R Z5172 u20 20) u84 84) u114 114),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u121 Z2115 121),Z6114,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3019 57),Z7559,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R Z4170 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4179 u20 20) u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z5178 u20 20) u84 84) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z2136,Z6150,Z2136,Z2136⟩,⟨(R u57 Z3030 57),(R Z7589 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4558,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1364 u28 28),(R Z5465 u91 91),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u126 Z2390 126),(R Z6514 u88 88),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3386⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4957 u14 14) u91 91) u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1763 u114 114),(R (R Z5618 u32 32) u107 107),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2576,(R (R Z6829 u28 28) u88 88),Z2576,Z2576⟩,Z3690⟩,⟨⟨Z693,(R (R (R (R Z5088 u20 20) u29 29) u84 84) u91 91),Z693,Z693⟩,⟨Z1972,(R (R Z5805 u107 107) u114 114),Z1972,Z1972⟩,⟨(R u126 Z2818 126),(R Z7136 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4231 u22 22) u114 114),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1044 u22 22) u29 29),(R (R Z5225 u22 22) u29 29),(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,⟨Z2194,(R Z6306 u88 88),Z2194,Z2194⟩,⟨(R Z3118 u128 128),(R Z7743 u28 28),(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨Z295,(R Z4618 u107 107),Z295,Z295⟩,⟨Z1553,(R Z5500 u91 91),Z1553,Z1553⟩,⟨Z2423,Z6586,Z2423,Z2423⟩,Z3491⟩,⟨⟨(R Z491 u90 90),(R (R Z4980 u14 14) u32 32),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u100 Z1851 100),(R Z5652 u32 32),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2644,Z6887,Z2644,Z2644⟩,Z3735⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5108 u20 20) u29 29) u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u71 Z2007 71),Z5836,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u117 Z2863 117),(R Z7217 u28 28),(R u117 Z2863 117),(R u117 Z2863 117)⟩,(R (R Z4056 u14 14) u22 22)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4343 u91 91),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1127 u94 94),(R (R Z5259 u22 22) u107 107),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2254,Z6378,Z2254,Z2254⟩,Z3257⟩,⟨⟨(R u71 Z326 71),Z4732,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1604 u91 91),(R (R Z5542 u29 29) u107 107),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨Z2454,Z6658,Z2454,Z2454⟩,Z3548⟩,⟨⟨(R u12 Z551 12),(R Z5016 u14 14),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u100 Z1867 100),(R Z5756 u107 107),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2665,Z6920,Z2665,Z2665⟩,Z3780⟩,⟨⟨Z787,(R (R (R Z5139 u20 20) u84 84) u107 107),Z787,Z787⟩,⟨(R Z2052 u36 36),Z5962,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2910,Z7273,Z2910,Z2910⟩,(R Z4095 u14 14)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4434 u32 32) u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1172 71),(R (R Z5432 u32 32) u91 91),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2323,Z6442,Z2323,Z2323⟩,Z3339⟩,⟨⟨(R u7 Z343 7),(R (R (R Z4923 u14 14) u22 22) u29 29),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u65 Z1698 65),(R Z5571 u29 29),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2498,Z6733,Z2498,Z2498⟩,Z3632⟩,⟨⟨Z635,(R Z5041 u14 14),Z635,Z635⟩,⟨Z1925,Z5782,Z1925,Z1925⟩,⟨(R u117 Z2749 117),Z7051,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3830⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5158 u20 20) u84 84) u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z2074 100),Z6030,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u121 Z2953 121),(R Z7448 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z4147 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4186 u20 20) u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z935,(R (R Z5184 u20 20) u84 84),Z935,Z935⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6190 u88 88),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u57 Z3034 57),(R Z7593 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z269 u14 14),Z4570,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R Z5473 u91 91) u107 107),(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨Z2401,(R Z6530 u88 88),Z2401,Z2401⟩,Z3427⟩,⟨⟨(R u65 Z431 65),(R (R Z4965 u14 14) u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1789 u36 36),(R (R Z5624 u32 32) u107 107),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6844 u28 28),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3707⟩,⟨⟨(R Z702 u94 94),(R (R (R (R Z5093 u20 20) u84 84) u91 91) u107 107),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1976,(R Z5814 u107 107),Z1976,Z1976⟩,⟨Z2833,Z7155,Z2833,Z2833⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4247 u22 22),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1056 117),(R (R (R Z5229 u22 22) u29 29) u114 114),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2200,Z6322,Z2200,Z2200⟩,⟨(R u126 Z3204 126),(R Z7752 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z306 7),Z4640,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1578 u32 32),(R (R Z5511 u29 29) u32 32),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2430,Z6610,Z2430,Z2430⟩,Z3501⟩,⟨⟨(R u12 Z499 12),(R (R Z4984 u14 14) u32 32),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R u100 Z1855 100),Z5715,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2651,(R Z6891 u28 28),Z2651,Z2651⟩,Z3755⟩,⟨⟨(R u71 Z739 71),(R (R (R Z5113 u20 20) u29 29) u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u71 Z2016 71),Z5846,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2868,Z7231,Z2868,Z2868⟩,(R (R Z4070 u14 14) u32 32)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4366 u91 91),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1135 7),(R Z5270 u22 22),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u100 Z2279 100),Z6394,(R u100 Z2279 100),(R u100 Z2279 100)⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u71 Z331 71),(R (R (R (R Z4908 u14 14) u20 20) u32 32) u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R Z1654 u88 88) u94 94) u128 128),(R Z5548 u29 29),(R (R (R Z1654 u88 88) u94 94) u128 128),(R (R (R Z1654 u88 88) u94 94) u128 128)⟩,⟨Z2472,Z6678,Z2472,Z2472⟩,Z3568⟩,⟨⟨(R u12 Z559 12),(R (R Z5021 u14 14) u107 107),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1871,Z5761,Z1871,Z1871⟩,⟨Z2671,(R Z6987 u88 88),Z2671,Z2671⟩,Z3789⟩,⟨⟨Z799,(R (R Z5145 u20 20) u84 84),Z799,Z799⟩,⟨(R u100 Z2057 100),Z5978,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R (R Z2929 u88 88) u128 128),Z7285,(R (R Z2929 u88 88) u128 128),(R (R Z2929 u88 88) u128 128)⟩,(R Z4116 u14 14)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4443 u32 32),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1205 u20 20) u22 22),(R (R Z5438 u32 32) u91 91),(R (R Z1205 u20 20) u22 22),(R (R Z1205 u20 20) u22 22)⟩,⟨Z2334,Z6462,Z2334,Z2334⟩,Z3353⟩,⟨⟨(R u71 Z364 71),(R (R (R Z4928 u14 14) u22 22) u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1712,(R Z5585 u29 29),Z1712,Z1712⟩,⟨(R Z2505 u128 128),Z6749,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3644⟩,⟨⟨Z646,(R (R (R (R Z5059 u20 20) u22 22) u29 29) u84 84),Z646,Z646⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z5790 u107 107) u114 114),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u117 Z2761 117),Z7089,(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z3837⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5163 u20 20) u84 84) u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2083,Z6074,Z2083,Z2083⟩,⟨(R u121 Z2961 121),Z7483,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R (R Z4154 u20 20) u84 84) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4200 u22 22) u29 29),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z942 u20 20),(R (R Z5191 u20 20) u84 84),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z2175,Z6206,Z2175,Z2175⟩,⟨(R (R Z3069 u91 91) u107 107),Z7601,(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩⟩,⟨⟨Z287,(R Z4590 u107 107),Z287,Z287⟩,⟨Z1485,(R Z5485 u91 91),Z1485,Z1485⟩,⟨Z2406,(R Z6546 u28 28),Z2406,Z2406⟩,Z3439⟩,⟨⟨(R u26 Z450 26),(R (R (R Z4970 u14 14) u29 29) u107 107),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R u100 Z1797 100),(R Z5629 u32 32),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2623,Z6866,Z2623,Z2623⟩,Z3713⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5099 u20 20) u84 84) u91 91),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u7 Z1986 7),Z5818,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u117 Z2852 117),Z7184,(R u117 Z2852 117),(R u117 Z2852 117)⟩,Z3935⟩⟩,⟨⟨⟨Z35,(R (R Z4318 u32 32) u91 91),Z35,Z35⟩,⟨(R u117 Z1067 117),(R (R Z5237 u22 22) u32 32),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2213,Z6342,Z2213,Z2213⟩,⟨Z3211,(R Z7760 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R u7 Z317 7),Z4667,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1583,(R (R Z5519 u29 29) u32 32),Z1583,Z1583⟩,⟨Z2441,Z6626,Z2441,Z2441⟩,Z3517⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R (R Z4989 u14 14) u32 32),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R u100 Z1859 100),(R Z5720 u107 107),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2657,Z6895,Z2657,Z2657⟩,Z3759⟩,⟨⟨(R u71 Z746 71),(R (R (R (R Z5118 u20 20) u32 32) u84 84) u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u71 Z2022 71),(R Z5856 u114 114),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2884,(R Z7250 u28 28),Z2884,Z2884⟩,(R Z4080 u14 14)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4386 u29 29) u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1143 7),(R Z5290 u22 22),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2291 u76 76) u107 107),(R Z6410 u28 28),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,Z3321⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4913 u14 14) u20 20) u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1659,(R (R (R Z5553 u29 29) u107 107) u114 114),Z1659,Z1659⟩,⟨(R (R Z2480 u46 46) u64 64),Z6694,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3575⟩,⟨⟨(R (R u12 Z570 12) u28 28),(R (R Z5027 u14 14) u107 107),(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨(R u117 Z1900 117),Z5767,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R (R Z2691 u20 20) u36 36),Z7024,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩,Z3821⟩,⟨⟨(R Z806 u76 76),(R (R Z5149 u20 20) u84 84),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u100 Z2062 100),Z5998,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u57 Z2941 57),(R Z7322 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R (R Z4124 u20 20) u22 22) u84 84)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4463 u32 32),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R Z5455 u91 91) u107 107),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R Z2345 u125 125),Z6482,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3373⟩,⟨⟨(R Z386 u88 88),(R (R Z4932 u14 14) u22 22),(R Z386 u88 88),(R Z386 u88 88)⟩,⟨Z1731,(R (R Z5602 u32 32) u114 114),Z1731,Z1731⟩,⟨(R u57 Z2515 57),Z6761,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3651⟩,⟨⟨Z651,(R (R (R (R Z5064 u20 20) u22 22) u84 84) u107 107),Z651,Z651⟩,⟨Z1955,(R Z5795 u107 107),Z1955,Z1955⟩,⟨(R (R u117 Z2769 117) u125 125),(R (R Z7118 u28 28) u88 88),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩,Z3859⟩,⟨⟨(R u65 Z853 65),(R (R Z5169 u20 20) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u57 Z2097 57),Z6094,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7526 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R (R Z4165 u20 20) u84 84) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4218 u22 22) u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z967 u84 84) u91 91),(R (R Z5211 u22 22) u91 91),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z2186,Z6222,Z2186,Z2186⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z7693 u28 28) u88 88),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z291,(R (R Z4599 u107 107) u114 114),Z291,Z291⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5493 u91 91),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2411,(R Z6562 u28 28),Z2411,Z2411⟩,Z3446⟩,⟨⟨Z484,(R (R Z4974 u14 14) u29 29),Z484,Z484⟩,⟨(R u100 Z1847 100),(R Z5636 u32 32),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2634,Z6882,Z2634,Z2634⟩,Z3719⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5104 u20 20) u29 29) u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u7 Z1993 7),(R Z5823 u114 114),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2856,Z7199,Z2856,Z2856⟩,(R (R (R Z4050 u14 14) u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4331 u91 91),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1121,(R (R (R Z5241 u22 22) u32 32) u114 114),Z1121,Z1121⟩,⟨(R u12 Z2246 12),(R Z6362 u28 28),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7765 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4687 u114 114),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1595,(R Z5534 u29 29),Z1595,Z1595⟩,⟨(R Z2450 u107 107),Z6642,(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3524⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R Z5007 u14 14),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨(R u100 Z1863 100),Z5752,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2661,Z6899,Z2661,Z2661⟩,Z3763⟩,⟨⟨Z758,(R (R (R Z5124 u20 20) u32 32) u84 84),Z758,Z758⟩,⟨Z2038,Z5868,Z2038,Z2038⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z7255 u28 28),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,(R (R Z4086 u14 14) u107 107)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4418 u29 29),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1149 7),(R (R (R Z5418 u29 29) u32 32) u91 91),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6426,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3328⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4918 u14 14) u20 20) u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u1 Z1675 1),(R Z5563 u29 29),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2489,Z6713,Z2489,Z2489⟩,Z3610⟩,⟨⟨Z628,(R Z5031 u14 14),Z628,Z628⟩,⟨(R u117 Z1911 117),Z5772,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u100 Z2700 100),(R Z7043 u28 28),(R u100 Z2700 100),(R u100 Z2700 100)⟩,Z3826⟩,⟨⟨(R Z810 u76 76),(R (R Z5154 u20 20) u84 84),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z2070,Z6014,Z2070,Z2070⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7357 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R (R (R Z4138 u20 20) u32 32) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4515,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u30 (R u26 Z1305 26) 30),(R Z5459 u91 91),(R u30 (R u26 Z1305 26) 30),(R u30 (R u26 Z1305 26) 30)⟩,⟨(R u126 Z2382 126),(R Z6498 u88 88),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3380⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4952 u14 14) u29 29) u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u100 Z1740 100),(R Z5609 u32 32),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6790,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3671⟩,⟨⟨Z683,(R (R (R Z5068 u20 20) u22 22) u84 84),Z683,Z683⟩,⟨Z1966,(R Z5800 u107 107),Z1966,Z1966⟩,⟨(R u126 (R u117 Z2806 117) 126),(R Z7132 u28 28),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩,Z3863⟩,⟨⟨(R u26 Z884 26),(R (R Z5173 u20 20) u84 84),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R u121 Z2117 121),Z6118,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3020 57),(R Z7568 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4171 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4180 u20 20) u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z5180 u20 20) u84 84) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z2145,Z6162,Z2145,Z2145⟩,⟨(R u57 Z3031 57),(R Z7590 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4559,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1365 u28 28),(R Z5468 u91 91),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u126 Z2391 126),(R Z6518 u88 88),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3388⟩,⟨⟨(R u65 Z427 65),(R (R Z4959 u14 14) u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1765,(R (R (R Z5619 u32 32) u107 107) u114 114),Z1765,Z1765⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6835 u88 88),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3691⟩,⟨⟨Z696,(R (R (R (R Z5089 u20 20) u32 32) u84 84) u91 91),Z696,Z696⟩,⟨Z1973,(R (R Z5806 u107 107) u114 114),Z1973,Z1973⟩,⟨Z2825,Z7141,Z2825,Z2825⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4232 u22 22) u114 114),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1046 u22 22) u53 53),(R (R (R Z5226 u22 22) u29 29) u107 107),(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨Z2196,(R Z6310 u28 28),Z2196,Z2196⟩,⟨(R Z3119 u128 128),(R Z7746 u28 28),(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨Z296,Z4623,Z296,Z296⟩,⟨Z1571,(R Z5502 u91 91),Z1571,Z1571⟩,⟨Z2425,Z6590,Z2425,Z2425⟩,Z3495⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z4981 u14 14) u32 32),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u100 Z1852 100),Z5709,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2645,Z6888,Z2645,Z2645⟩,Z3737⟩,⟨⟨(R u7 Z725 7),(R (R (R (R Z5109 u20 20) u29 29) u84 84) u114 114),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u71 Z2010 71),Z5837,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u117 Z2864 117),Z7220,(R u117 Z2864 117),(R u117 Z2864 117)⟩,(R (R Z4062 u14 14) u91 91)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4350 u91 91),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1128 u88 88) u94 94),(R Z5265 u22 22),(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨(R u12 Z2255 12),Z6382,(R u12 Z2255 12),(R u12 Z2255 12)⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R u71 Z327 71),(R (R (R (R Z4904 u14 14) u20 20) u22 22) u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1605 u91 91),(R Z5543 u29 29),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2459,Z6666,Z2459,Z2459⟩,Z3550⟩,⟨⟨(R u12 Z553 12),(R Z5018 u14 14),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u100 Z1868 100),(R Z5758 u107 107),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2666,Z6926,Z2666,Z2666⟩,Z3782⟩,⟨⟨Z788,(R (R Z5141 u20 20) u84 84),Z788,Z788⟩,⟨(R Z2053 u36 36),Z5966,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R Z2925 u128 128),Z7274,(R Z2925 u128 128),(R Z2925 u128 128)⟩,(R (R Z4100 u14 14) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4435 u32 32) u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1174 71),(R (R (R Z5434 u32 32) u91 91) u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2325,Z6446,Z2325,Z2325⟩,Z3341⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4924 u14 14) u22 22) u32 32),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u65 Z1700 65),(R (R Z5574 u29 29) u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2501 u128 128),(R Z6738 u28 28),(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3633⟩,⟨⟨Z638,(R (R Z5045 u14 14) u114 114),Z638,Z638⟩,⟨Z1928,Z5786,Z1928,Z1928⟩,⟨(R u117 Z2755 117),(R Z7072 u28 28),(R u117 Z2755 117),(R u117 Z2755 117)⟩,Z3831⟩,⟨⟨(R u1 Z827 1),(R (R (R (R Z5159 u20 20) u84 84) u107 107) u114 114),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u100 Z2075 100),Z6046,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u121 Z2955 121),(R Z7449 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4150 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4194 u22 22) u91 91),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z938 u20 20),(R (R Z5185 u20 20) u84 84),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6194 u28 28),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z3045 121),(R Z7594 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R Z270 u22 22),Z4580,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R Z5474 u91 91) u107 107),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2402,(R Z6534 u28 28),Z2402,Z2402⟩,Z3428⟩,⟨⟨Z436,(R (R (R Z4966 u14 14) u29 29) u32 32),Z436,Z436⟩,⟨(R Z1790 u36 36),(R Z5625 u32 32),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2613,(R Z6845 u28 28),Z2613,Z2613⟩,Z3708⟩,⟨⟨(R Z703 u94 94),(R (R (R Z5095 u20 20) u84 84) u91 91),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1977,(R Z5815 u107 107),Z1977,Z1977⟩,⟨(R Z2848 u53 53),Z7158,(R Z2848 u53 53),(R Z2848 u53 53)⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4248 u22 22),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1058 117),(R (R Z5233 u22 22) u29 29),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2207,Z6326,Z2207,Z2207⟩,⟨(R u126 Z3205 126),(R Z7753 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z314 7),Z4643,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1579 u29 29),(R (R (R Z5512 u29 29) u32 32) u107 107),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2431,Z6614,Z2431,Z2431⟩,Z3503⟩,⟨⟨(R u12 Z500 12),(R (R (R Z4985 u14 14) u32 32) u114 114),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R u100 Z1856 100),Z5716,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2652,Z6892,Z2652,Z2652⟩,Z3756⟩,⟨⟨(R u71 Z740 71),(R (R (R Z5114 u20 20) u29 29) u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u71 Z2018 71),Z5850,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2869,Z7234,Z2869,Z2869⟩,(R (R Z4071 u14 14) u32 32)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4370 u29 29) u32 32),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1137 7),(R (R (R Z5279 u22 22) u107 107) u114 114),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2280,Z6398,Z2280,Z2280⟩,Z3317⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4910 u14 14) u20 20) u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5549 u29 29),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6682,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3570⟩,⟨⟨(R u12 Z561 12),(R (R Z5022 u14 14) u107 107),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1893,(R Z5762 u114 114),Z1893,Z1893⟩,⟨Z2677,(R Z6996 u28 28),Z2677,Z2677⟩,Z3799⟩,⟨⟨Z800,(R (R Z5146 u20 20) u84 84),Z800,Z800⟩,⟨Z2058,(R Z5986 u88 88),Z2058,Z2058⟩,⟨(R (R Z2930 u88 88) u128 128),Z7287,(R (R Z2930 u88 88) u128 128),(R (R Z2930 u88 88) u128 128)⟩,(R Z4118 u14 14)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4447 u32 32) u114 114),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1206 u22 22) u32 32),(R (R Z5440 u32 32) u91 91),(R (R Z1206 u22 22) u32 32),(R (R Z1206 u22 22) u32 32)⟩,⟨Z2336,Z6466,Z2336,Z2336⟩,Z3357⟩,⟨⟨(R u71 Z365 71),(R (R Z4929 u14 14) u22 22),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1718,(R (R Z5599 u32 32) u107 107),Z1718,Z1718⟩,⟨(R Z2506 u128 128),(R Z6754 u28 28),(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3645⟩,⟨⟨Z647,(R (R (R (R Z5060 u20 20) u22 22) u32 32) u84 84),Z647,Z647⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5791 u107 107),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u117 Z2764 117),(R Z7097 u28 28),(R u117 Z2764 117),(R u117 Z2764 117)⟩,Z3840⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5164 u20 20) u84 84) u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u57 Z2086 57),Z6078,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2962 121),Z7484,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R (R Z4155 u20 20) u84 84) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4203 u22 22) u32 32),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z943,(R (R Z5192 u20 20) u84 84),Z943,Z943⟩,⟨Z2177,Z6210,Z2177,Z2177⟩,⟨Z3071,Z7627,Z3071,Z3071⟩⟩,⟨⟨Z288,(R Z4591 u107 107),Z288,Z288⟩,⟨Z1487,(R Z5487 u91 91),Z1487,Z1487⟩,⟨Z2407,(R Z6550 u28 28),Z2407,Z2407⟩,Z3441⟩,⟨⟨(R u26 (R u12 Z454 12) 26),(R (R Z4971 u14 14) u29 29),(R u26 (R u12 Z454 12) 26),(R u26 (R u12 Z454 12) 26)⟩,⟨(R Z1817 u107 107),(R Z5630 u32 32),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2629,Z6874,Z2629,Z2629⟩,Z3715⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5100 u20 20) u84 84) u91 91),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u7 Z1987 7),Z5820,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u117 Z2853 117),(R Z7192 u28 28),(R u117 Z2853 117),(R u117 Z2853 117)⟩,(R Z3939 u107 107)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4319 u32 32) u91 91),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1070,(R (R (R Z5238 u22 22) u32 32) u107 107),Z1070,Z1070⟩,⟨Z2242,Z6350,Z2242,Z2242⟩,⟨Z3231,(R Z7761 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u71 Z318 71),Z4670,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1588,(R (R Z5520 u29 29) u32 32),Z1588,Z1588⟩,⟨Z2443,Z6630,Z2443,Z2443⟩,Z3519⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4990 u14 14) u32 32),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u100 Z1860 100),(R Z5724 u107 107),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2658,Z6896,Z2658,Z2658⟩,Z3760⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5119 u20 20) u32 32) u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u71 Z2023 71),(R Z5861 u114 114),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2885,(R Z7252 u28 28),Z2885,Z2885⟩,(R Z4082 u14 14)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4394 u29 29),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1145 7),(R (R Z5301 u22 22) u114 114),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2295,Z6414,Z2295,Z2295⟩,Z3322⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4914 u14 14) u20 20) u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u1 Z1663 1),(R (R Z5556 u29 29) u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2484,Z6698,Z2484,Z2484⟩,Z3578⟩,⟨⟨Z599,(R (R Z5028 u14 14) u107 107),Z599,Z599⟩,⟨Z1902,(R Z5768 u114 114),Z1902,Z1902⟩,⟨(R (R Z2692 u20 20) u36 36),Z7027,(R (R Z2692 u20 20) u36 36),(R (R Z2692 u20 20) u36 36)⟩,Z3823⟩,⟨⟨(R Z807 u76 76),(R (R Z5150 u20 20) u84 84),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u100 Z2067 100),Z6002,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u57 Z2945 57),Z7338,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R (R Z4130 u20 20) u84 84) u91 91)⟩⟩,⟨⟨⟨Z194,(R Z4466 u32 32),Z194,Z194⟩,⟨(R u121 Z1279 121),(R Z5456 u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2346 u125 125),Z6486,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3375⟩,⟨⟨Z387,(R (R Z4934 u14 14) u22 22),Z387,Z387⟩,⟨(R Z1734 u36 36),(R Z5606 u32 32),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u57 Z2516 57),Z6762,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3661⟩,⟨⟨Z679,(R (R (R Z5065 u20 20) u22 22) u84 84),Z679,Z679⟩,⟨Z1957,(R (R Z5796 u107 107) u114 114),Z1957,Z1957⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z7124 u88 88),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩,Z3860⟩,⟨⟨Z859,(R (R Z5170 u20 20) u84 84),Z859,Z859⟩,⟨(R u57 Z2099 57),Z6098,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7529 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R (R Z4166 u20 20) u84 84) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4223 u22 22),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z968 u84 84) u91 91),(R (R Z5214 u22 22) u91 91),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z2187,Z6226,Z2187,Z2187⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R Z7695 u28 28) u88 88),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z292,(R Z4602 u107 107),Z292,Z292⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5494 u91 91) u114 114),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2413,(R Z6566 u28 28),Z2413,Z2413⟩,Z3447⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4976 u14 14) u29 29),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u100 Z1848 100),(R (R Z5641 u32 32) u114 114),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2635,Z6884,Z2635,Z2635⟩,Z3722⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5105 u20 20) u29 29) u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u7 Z1995 7),(R Z5825 u114 114),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2859,Z7200,Z2859,Z2859⟩,(R (R (R Z4051 u14 14) u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4334 u91 91) u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1123 u88 88) u94 94),(R (R Z5242 u22 22) u32 32),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨Z2248,Z6366,Z2248,Z2248⟩,⟨Z3254,(R Z7766 u28 28),Z3254,Z3254⟩⟩,⟨⟨(R u71 Z322 71),(R Z4688 u114 114),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1600 u91 91),(R Z5535 u29 29),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2451,Z6646,Z2451,Z2451⟩,Z3545⟩,⟨⟨(R u12 Z547 12),(R Z5009 u14 14),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u100 Z1864 100),(R Z5753 u107 107),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2662,Z6900,Z2662,Z2662⟩,Z3775⟩,⟨⟨(R u12 Z765 12),(R (R (R Z5125 u20 20) u32 32) u84 84),(R u12 Z765 12),(R u12 Z765 12)⟩,⟨Z2044,Z5872,Z2044,Z2044⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z7256 u28 28),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,(R (R Z4087 u14 14) u107 107)⟩⟩,⟨⟨⟨Z88,(R Z4427 u32 32),Z88,Z88⟩,⟨(R u71 Z1167 71),(R (R Z5420 u29 29) u91 91),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6430,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3333⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4919 u14 14) u20 20) u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u1 Z1678 1),(R Z5564 u29 29),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2491,Z6726,Z2491,Z2491⟩,Z3611⟩,⟨⟨Z629,(R Z5033 u14 14),Z629,Z629⟩,⟨(R u117 Z1914 117),Z5773,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u100 Z2709 100),Z7046,(R u100 Z2709 100),(R u100 Z2709 100)⟩,Z3827⟩,⟨⟨Z811,(R (R Z5155 u20 20) u84 84),Z811,Z811⟩,⟨Z2071,Z6018,Z2071,Z2071⟩,⟨(R u121 Z2949 121),(R Z7358 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R (R Z4140 u20 20) u32 32) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4523,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z5462 u91 91),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R u126 Z2384 126),(R Z6502 u88 88),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3382⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4953 u14 14) u32 32) u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u100 Z1749 100),(R Z5610 u32 32),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6791,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3674⟩,⟨⟨Z687,(R (R (R Z5070 u20 20) u22 22) u84 84),Z687,Z687⟩,⟨Z1968,(R Z5801 u107 107),Z1968,Z1968⟩,⟨(R u126 (R u117 Z2807 117) 126),(R Z7133 u28 28),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩,Z3864⟩,⟨⟨(R (R Z887 u20 20) u22 22),(R (R Z5175 u20 20) u84 84),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R u121 Z2119 121),(R Z6126 u88 88),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3021 57),(R (R Z7578 u28 28) u88 88),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R Z4172 u20 20) u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27599 ok27599)
